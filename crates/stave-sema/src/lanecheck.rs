//! The lane check: whether a loop body stays inside the lane subset, and if not, what keeps it out
//! (contracts/cli.md `stave loops`). One walk of the typed body, no fixpoint: the head, then the
//! body statements in order, keeping where each statement stands relative to the exit blocks (a
//! block whose last statement is `break;`), the fold of each outer local (its first fold
//! statement), and the writes of outer locals that are no fold.
//!
//! A `range` loop `for i in a..b` is read as a lane loop by one rule: every element use `s[i]` of
//! a place the loop report finds as a source ([`crate::loops::IndexedAccess`]) stands for that
//! source's binding (`&mut` where written), and `i` is the binding of a range source. Its verdict
//! is [`LaneClass::Ready`] when the body then passes, [`LaneClass::Blocked`] with the first
//! construct outside the subset, or [`LaneClass::Sequential`] when the loop is not lane-shaped at
//! all. A sequential reason wins over a blocked one; within a class the first in token order wins.

use std::ops::Range;

use rustc_hash::FxHashSet;
use stave_syntax::{NodeKind, Term};

use crate::decls::DeclKind;
use crate::ids::{BindingRef, DeclId};
use crate::itemcx::ItemCx;
use crate::loops::{IndexedAccess, RawStep, Root, chain_steps, root_of};
use crate::prim::{Prim, Scalar};
use crate::resolve::{Res, TypeHead, Use};
use crate::traits::MethodRef;
use crate::typeck::{Target, Typeck, TypedBody};
use crate::types::{FloatBits, Interner, TypeId, TypeKind};

/// The class of a verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneClass {
    /// The body passes the lane check.
    Ready,
    /// The loop would be a lane loop but for its reason.
    Blocked,
    /// The loop is not lane-shaped.
    Sequential,
}

/// Why a loop is no lane loop: the case of the diagnostic a lane loop with this body would get
/// (E0610 `source`; E0611; E0612), or a reason only the report gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The range is no `a..b`: `a..=b`, or a range value.
    Source,
    /// A call of a fn, method, closure, or fn value.
    Call,
    Match,
    /// A nested `while`, `loop`, or `for`.
    Loop,
    /// `return` or `?`.
    Return,
    /// `&e` or `&mut e`.
    Borrow,
    /// A value of a type that is no lane element type (a closure value included).
    Type,
    /// `unsafe`, `strict`, `emulate`, `scope`, or `spawn`.
    Block,
    /// A store through an index that is no source element.
    IndexWrite,
    /// A write of an outer local in no fold form, or of one whose type is no lane element type.
    NotFold,
    /// A second fold statement, or another write, on a fold's local.
    Twice,
    /// A fold's local read elsewhere in the body.
    Read,
    /// A write of the loop variable or of a uniform place.
    Binding,
    /// An indexed read `s[i + c]`.
    Neighbor,
    /// A `vec.Vec` push.
    Push,
    /// A value other than a fold flows from one iteration to the next.
    Carried,
    /// No slice or array is read or written at the loop variable.
    NotIndexed,
    /// A source's element type is no lane element type.
    ElementType,
}

impl Reason {
    pub fn name(self) -> &'static str {
        match self {
            Reason::Source => "source",
            Reason::Call => "call",
            Reason::Match => "match",
            Reason::Loop => "loop",
            Reason::Return => "return",
            Reason::Borrow => "borrow",
            Reason::Type => "type",
            Reason::Block => "block",
            Reason::IndexWrite => "index-write",
            Reason::NotFold => "not-fold",
            Reason::Twice => "twice",
            Reason::Read => "read",
            Reason::Binding => "binding",
            Reason::Neighbor => "neighbor",
            Reason::Push => "push",
            Reason::Carried => "carried",
            Reason::NotIndexed => "not-indexed",
            Reason::ElementType => "element-type",
        }
    }

    pub fn class(self) -> LaneClass {
        match self {
            Reason::Carried | Reason::NotIndexed | Reason::ElementType => LaneClass::Sequential,
            _ => LaneClass::Blocked,
        }
    }
}

/// The operation of a fold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldOp {
    /// `+` (ints: the sequential sum; floats: the logical-lane sum).
    Add,
    /// `+%`.
    AddWrap,
    And,
    Or,
    Xor,
    Min,
    Max,
}

/// A fold: the first fold statement of an outer local.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneFold {
    pub local: BindingRef,
    pub name: String,
    pub op: FoldOp,
    /// A float `a - e`: the term is `-e`.
    pub negate: bool,
    /// The statement (`ExprStmt` node).
    pub stmt: u32,
}

/// The lane check's result for one loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LaneVerdict {
    pub class: LaneClass,
    /// `None` exactly when the class is [`LaneClass::Ready`].
    pub reason: Option<Reason>,
    /// The token the reason was found at (`ready`: the loop's `for`).
    pub at: u32,
    /// For [`Reason::Call`]: the callee's checked-IR path (a built-in method or fn: its name).
    pub detail: String,
    /// The folds, in source order.
    pub folds: Vec<LaneFold>,
}

/// The built-in scalar methods a lane body may call.
const SCALAR_METHODS: &[&str] = &["popcount", "clz", "ctz", "mul_hi", "select"];

/// The verdict on range loop `f` (a `ForStmt` the type checker recorded with form
/// [`crate::loops::LoopForm::Range`]), given its element uses `access`. `push` is `vec.Vec.push`.
pub(crate) fn range_verdict(
    icx: &ItemCx<'_>,
    tc: &Typeck,
    body: &TypedBody,
    f: u32,
    access: &IndexedAccess,
    push: Option<DeclId>,
) -> LaneVerdict {
    let at = icx.a(f);
    let not_indexed = || LaneVerdict {
        class: LaneClass::Sequential,
        reason: Some(Reason::NotIndexed),
        at,
        detail: String::new(),
        folds: Vec::new(),
    };
    if !access.indexed {
        return not_indexed();
    }
    let kids = icx.kids_vec(f);
    let var = kids.first().and_then(|&p| icx.res.binding(BindingRef { node: p })).map(|b| b.at);
    let iter = kids.iter().copied().find(|&c| icx.is_expr(c));
    let (Some(var), Some(iter), Some(block)) = (var, iter, icx.child(f, NodeKind::Block)) else {
        return not_indexed();
    };
    let nodes = icx.ast.descendants(block).start..block + 1;
    let all = &icx.res.uses[..];
    let uses = &all[all.partition_point(|u| u.node < nodes.start)..];
    let uses = &uses[..uses.partition_point(|u| u.node < nodes.end)];
    let mut ck = Ck {
        icx,
        tc,
        body,
        var,
        nodes,
        uses,
        sources: access.sources.iter().flat_map(|s| s.opens.iter().copied()).collect(),
        push,
        heads: FxHashSet::default(),
        flags: 0,
        seq: None,
        blocked: None,
        folds: Vec::new(),
        writes: Vec::new(),
        own: FxHashSet::default(),
        conds: Vec::new(),
    };
    ck.head(iter);
    ck.walk(block);
    ck.finish();
    let folds = std::mem::take(&mut ck.folds);
    match (ck.seq.take(), ck.blocked.take()) {
        (Some((t, r, detail)), _) | (None, Some((t, r, detail))) => {
            LaneVerdict { class: r.class(), reason: Some(r), at: t, detail, folds }
        }
        (None, None) => {
            LaneVerdict { class: LaneClass::Ready, reason: None, at, detail: String::new(), folds }
        }
    }
}

/// No enclosing `if` condition.
const NO_COND: u32 = u32::MAX;

/// The condition of an enclosing `if` (or of an earlier arm of its `else if` chain).
struct Cond {
    nodes: Range<u32>,
    parent: u32,
}

/// A write of an outer local in no fold form, outside every exit block.
struct OuterWrite {
    local: BindingRef,
    /// The `ExprStmt`.
    stmt: u32,
    /// The innermost enclosing condition ([`Cond`]).
    cond: u32,
    /// The target's token.
    at: u32,
}

/// Where a statement stands relative to the exit blocks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pos {
    /// In no exit block, at any depth: a write of an outer local is a fold.
    Body,
    /// A statement of an exit block: a write of an outer local is `g = e;`.
    Exit,
    /// In a block inside an exit block that does not end in `break;` itself: no write of an
    /// outer local.
    InExit,
}

/// An assignment statement: `lhs op rhs;`.
#[derive(Clone, Copy)]
struct Assign {
    stmt: u32,
    lhs: u32,
    op: u8,
    rhs: u32,
    pos: Pos,
    cond: u32,
}

/// What a postfix chain holds after a step.
#[derive(Clone, Copy, PartialEq, Eq)]
enum St {
    /// The element of a source at the loop variable (the binding).
    Elem,
    /// A value of a lane element type.
    Value,
    /// A place outside the body (a uniform): an aggregate, or reached through fields and indices.
    Place,
    /// A module or type path, no value yet.
    Path,
    /// Any other value (one that is no lane element type).
    Other,
}

/// Pending statements: (statement, where it stands, innermost condition).
type Work = Vec<(u32, Pos, u32)>;

struct Ck<'a, 'p> {
    icx: &'a ItemCx<'p>,
    tc: &'a Typeck,
    body: &'a TypedBody,
    /// The loop variable.
    var: BindingRef,
    /// The nodes of the body block.
    nodes: Range<u32>,
    /// The name uses inside the body.
    uses: &'p [Use],
    /// The `[` tokens of the source element uses.
    sources: FxHashSet<u32>,
    push: Option<DeclId>,
    /// Chain heads, checked with their chain.
    heads: FxHashSet<u32>,
    /// How many reasons were found.
    flags: u32,
    /// The first sequential reason by token, then the first blocked one, each with its detail.
    seq: Option<(u32, Reason, String)>,
    blocked: Option<(u32, Reason, String)>,
    folds: Vec<LaneFold>,
    writes: Vec<OuterWrite>,
    /// Use tokens of outer locals that are no reads: the target of a write, the `a` of a fold.
    own: FxHashSet<u32>,
    conds: Vec<Cond>,
}

impl Ck<'_, '_> {
    fn flag(&mut self, r: Reason, at: u32, detail: String) {
        self.flags += 1;
        let slot = if r.class() == LaneClass::Sequential { &mut self.seq } else { &mut self.blocked };
        if slot.as_ref().is_none_or(|(t, _, _)| at < *t) {
            *slot = Some((at, r, detail));
        }
    }

    fn lane(&self, t: TypeId) -> bool {
        !t.is_none()
            && matches!(
                self.tc.types.kind(t),
                TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Float(FloatBits::F32 | FloatBits::F64)
            )
    }

    fn inside(&self, b: BindingRef) -> bool {
        self.nodes.contains(&b.node)
    }

    /// What the name at `Primary` `p` resolves to.
    fn name_res(&self, p: u32) -> Option<Res> {
        let t = self.icx.a(p);
        self.icx.uses(p).iter().find(|u| u.token == t && !u.in_fmt).map(|u| u.res)
    }

    /// Whether `p` is a bare name of local `b`.
    fn names(&self, p: u32, b: BindingRef) -> bool {
        self.icx.kind(p) == Some(NodeKind::Primary)
            && self.icx.is_path_head(p)
            && matches!(self.name_res(p), Some(Res::Local(x)) if x == b)
    }

    // ---------- head ----------

    /// The range must be written `a..b`.
    fn head(&mut self, iter: u32) {
        let icx = self.icx;
        let r = peel(icx, iter);
        let half_open = icx.kind(r) == Some(NodeKind::RangeExpr)
            && icx.kids_vec(r).get(1).is_some_and(|&hi| icx.is(icx.a(hi).saturating_sub(1), Term::DotDot));
        if !half_open {
            self.flag(Reason::Source, icx.a(iter), String::new());
        }
    }

    // ---------- statements ----------

    fn walk(&mut self, block: u32) {
        let mut work = Work::new();
        self.push_block(&mut work, block, Pos::Body, NO_COND);
        while let Some((s, pos, cond)) = work.pop() {
            self.stmt(s, pos, cond, &mut work);
        }
    }

    /// Queues the statements of block `b`, first on top; `around` is where `b` itself stands.
    fn push_block(&self, work: &mut Work, b: u32, around: Pos, cond: u32) {
        let icx = self.icx;
        let stmts = icx.kids_vec(b);
        let pos = if stmts.last().is_some_and(|&s| icx.is(icx.a(s), Term::KwBreak)) {
            Pos::Exit
        } else if around == Pos::Body {
            Pos::Body
        } else {
            Pos::InExit
        };
        work.extend(stmts.iter().rev().map(|&s| (s, pos, cond)));
    }

    fn stmt(&mut self, s: u32, pos: Pos, cond: u32, work: &mut Work) {
        let icx = self.icx;
        let a = icx.a(s);
        let t = icx.tk(a);
        let kids = icx.kids_vec(s);
        let is = |k: Term| t == k as u8;
        if is(Term::KwLet) {
            self.let_stmt(&kids);
        } else if is(Term::KwIf) {
            if let Some(&i) = kids.first() {
                self.if_chain(i, pos, cond, work);
            }
        } else if is(Term::KwWhile) || is(Term::KwLoop) || is(Term::KwFor) {
            self.flag(Reason::Loop, a, String::new());
        } else if is(Term::KwMatch) {
            self.flag(Reason::Match, a, String::new());
        } else if is(Term::KwReturn) {
            self.flag(Reason::Return, a, String::new());
        } else if is(Term::KwBreak) || is(Term::KwContinue) {
        } else if is(Term::KwUnsafe)
            || is(Term::KwStrict)
            || is(Term::KwEmulate)
            || is(Term::KwScope)
            || is(Term::KwSpawn)
        {
            self.flag(Reason::Block, a, String::new());
        } else if is(Term::LBrace) {
            if let Some(&b) = kids.first() {
                self.push_block(work, b, pos, cond);
            }
        } else {
            match kids.first() {
                Some(&e) if icx.kind(e) == Some(NodeKind::ExprStmt) => self.expr_stmt(e, pos, cond),
                _ => self.flag(Reason::Block, a, String::new()),
            }
        }
    }

    /// `let x = e;`, `let x: T = e;`, `let mut x = e;`, `T` a lane element type.
    fn let_stmt(&mut self, kids: &[u32]) {
        let icx = self.icx;
        let Some(&pat) = kids.first() else { return };
        let before = self.flags;
        if let Some(e) = kids.iter().copied().find(|&c| icx.is_expr(c)) {
            self.expr(e);
        }
        let b = BindingRef { node: pat };
        let lane = icx.res.binding(b).is_some() && self.body.local(b).is_some_and(|t| self.lane(t));
        if self.flags == before && !lane {
            self.flag(Reason::Type, icx.a(pat), String::new());
        }
    }

    /// An `if` statement and its `else if` chain: each condition is checked; a block's
    /// statements see the conditions on the path to it.
    fn if_chain(&mut self, first: u32, pos: Pos, mut cond: u32, work: &mut Work) {
        let icx = self.icx;
        let mut blocks: Vec<(u32, u32)> = Vec::new();
        let mut n = first;
        loop {
            let kids = icx.kids_vec(n);
            let Some(&c) = kids.first() else { break };
            self.expr(c);
            self.conds.push(Cond { nodes: icx.ast.descendants(c).start..c + 1, parent: cond });
            cond = (self.conds.len() - 1) as u32;
            if let Some(&b) = kids.get(1) {
                blocks.push((b, cond));
            }
            match kids.get(2).copied() {
                Some(e) if icx.kind(e) == Some(NodeKind::IfStmt) => n = e,
                Some(b) => {
                    blocks.push((b, cond));
                    break;
                }
                None => break,
            }
        }
        for &(b, c) in blocks.iter().rev() {
            self.push_block(work, b, pos, c);
        }
    }

    fn expr_stmt(&mut self, es: u32, pos: Pos, cond: u32) {
        let icx = self.icx;
        let kids = icx.kids_vec(es);
        match *kids.as_slice() {
            [lhs, op, rhs, ..] => {
                self.assign(Assign { stmt: es, lhs, op: icx.tk(icx.a(op)), rhs, pos, cond });
            }
            [e, ..] => self.expr(e),
            [] => {}
        }
    }

    fn assign(&mut self, a: Assign) {
        let icx = self.icx;
        let l = peel(icx, a.lhs);
        match icx.kind(l) {
            Some(NodeKind::Primary) if icx.is_path_head(l) => match self.name_res(l) {
                Some(Res::Local(b)) if b == self.var => self.flag(Reason::Binding, icx.a(l), String::new()),
                Some(Res::Local(b)) if self.inside(b) => {}
                Some(Res::Local(b)) => {
                    self.outer_write(Assign { lhs: l, ..a }, b);
                    return;
                }
                _ => self.flag(Reason::Binding, icx.a(l), String::new()),
            },
            Some(NodeKind::Postfix) => {
                self.chain(l, true);
                self.scan(l, true);
            }
            _ => self.flag(Reason::Binding, icx.a(l), String::new()),
        }
        self.expr(a.rhs);
    }

    /// A write of outer local `b`: `b = e;` in an exit block, a fold outside every exit block,
    /// else neither.
    fn outer_write(&mut self, a: Assign, b: BindingRef) {
        let icx = self.icx;
        let at = icx.a(a.lhs);
        self.own.insert(at);
        let ty = self.body.local(b).unwrap_or_else(|| self.body.ty(a.lhs));
        if a.pos != Pos::Body {
            if a.pos != Pos::Exit || a.op != Term::Eq as u8 || !self.lane(ty) {
                self.flag(Reason::NotFold, at, String::new());
            }
            self.expr(a.rhs);
            return;
        }
        match self.fold_form(b, ty, a.op, a.rhs) {
            Some((op, negate, e, head)) => {
                self.own.extend(head);
                if self.folds.iter().any(|f| f.local == b) {
                    self.flag(Reason::Twice, at, String::new());
                } else {
                    let name =
                        icx.res.binding(b).map_or_else(String::new, |x| icx.tok_str(x.token).to_string());
                    self.folds.push(LaneFold { local: b, name, op, negate, stmt: a.stmt });
                }
                self.expr(e);
            }
            None => {
                self.writes.push(OuterWrite { local: b, stmt: a.stmt, cond: a.cond, at });
                self.expr(a.rhs);
            }
        }
    }

    /// The fold `b op rhs` stands for, if it is one: (operation, negated, the operand `e`, the
    /// token of the `a` read in `a = a + e` / `a = a.min(e)`).
    fn fold_form(
        &self,
        b: BindingRef,
        ty: TypeId,
        op: u8,
        rhs: u32,
    ) -> Option<(FoldOp, bool, u32, Option<u32>)> {
        let icx = self.icx;
        if ty.is_none() {
            return None;
        }
        let (int, boolean, float) = match self.tc.types.kind(ty) {
            TypeKind::Int { .. } => (true, false, false),
            TypeKind::Bool => (false, true, false),
            TypeKind::Float(FloatBits::F32 | FloatBits::F64) => (false, false, true),
            _ => return None,
        };
        let by_op = |o: u8| -> Option<(FoldOp, bool)> {
            let is = |k: Term| o == k as u8;
            if (is(Term::Plus) || is(Term::PlusEq)) && (int || float) {
                Some((FoldOp::Add, false))
            } else if (is(Term::Minus) || is(Term::MinusEq)) && float {
                Some((FoldOp::Add, true))
            } else if (is(Term::PlusPercent) || is(Term::PlusPercentEq)) && int {
                Some((FoldOp::AddWrap, false))
            } else if (is(Term::Amp) || is(Term::AmpEq)) && (int || boolean) {
                Some((FoldOp::And, false))
            } else if (is(Term::Pipe) || is(Term::PipeEq)) && (int || boolean) {
                Some((FoldOp::Or, false))
            } else if (is(Term::Caret) || is(Term::CaretEq)) && (int || boolean) {
                Some((FoldOp::Xor, false))
            } else {
                None
            }
        };
        if op != Term::Eq as u8 {
            let (o, neg) = by_op(op)?;
            return Some((o, neg, rhs, None));
        }
        let r = peel(icx, rhs);
        match icx.kind(r)? {
            NodeKind::Add | NodeKind::BitAnd | NodeKind::BitOr | NodeKind::BitXor => {
                let kids = icx.kids_vec(r);
                let [x, y] = *kids.as_slice() else { return None };
                let xp = peel(icx, x);
                if !self.names(xp, b) {
                    return None;
                }
                let (o, neg) = by_op(icx.tk(icx.end_tok(x) + 1))?;
                Some((o, neg, y, Some(icx.a(xp))))
            }
            // `a = a.min(e);`, `a = a.max(e);`
            NodeKind::Postfix if !boolean => {
                let prim = icx.first_child(r)?;
                if !self.names(prim, b) {
                    return None;
                }
                let steps = chain_steps(icx, icx.primary_end(prim) + 1, icx.postfix_end(r));
                let [RawStep::Method(_, open)] = *steps.as_slice() else { return None };
                let o = match self.body.call_target(open) {
                    Some(Target::Builtin { name: "min", .. }) => FoldOp::Min,
                    Some(Target::Builtin { name: "max", .. }) => FoldOp::Max,
                    _ => return None,
                };
                let args = icx.kids_vec(icx.child(r, NodeKind::Args)?);
                let [e] = *args.as_slice() else { return None };
                Some((o, false, e, Some(icx.a(prim))))
            }
            _ => None,
        }
    }

    /// The fold and write rules that need the whole body: a fold's local is read nowhere else;
    /// a write in no fold form is `carried` when another statement reads the local (a read in its
    /// own statement or in a condition on the path to it is a reduction written another way:
    /// `not-fold`).
    fn finish(&mut self) {
        let folds: Vec<BindingRef> = self.folds.iter().map(|f| f.local).collect();
        for b in folds {
            if let Some(t) = self.read_elsewhere(b, None) {
                self.flag(Reason::Read, t, String::new());
            }
        }
        let writes = std::mem::take(&mut self.writes);
        for w in &writes {
            if self.folds.iter().any(|f| f.local == w.local) {
                self.flag(Reason::Twice, w.at, String::new());
            } else if let Some(t) = self.read_elsewhere(w.local, Some(w)) {
                self.flag(Reason::Carried, t, String::new());
            } else {
                self.flag(Reason::NotFold, w.at, String::new());
            }
        }
    }

    /// The token of a read of `b` in the body outside `w`'s statement and the conditions on its
    /// path (`None`: outside the fold forms' own reads only).
    fn read_elsewhere(&self, b: BindingRef, w: Option<&OuterWrite>) -> Option<u32> {
        let icx = self.icx;
        self.uses
            .iter()
            .filter(|u| matches!(u.res, Res::Local(x) if x == b) && !self.own.contains(&u.token))
            .find(|u| match w {
                None => true,
                Some(w) => {
                    let own_stmt = icx.ast.descendants(w.stmt).start <= u.node && u.node <= w.stmt;
                    !own_stmt && !self.in_conds(w.cond, u.node)
                }
            })
            .map(|u| u.token)
    }

    fn in_conds(&self, mut c: u32, node: u32) -> bool {
        while let Some(x) = self.conds.get(c as usize) {
            if x.nodes.contains(&node) {
                return true;
            }
            c = x.parent;
        }
        false
    }

    // ---------- expressions ----------

    fn expr(&mut self, e: u32) {
        self.scan(e, false);
    }

    /// Checks every node of expression `e` (`skip_root`: all but `e` itself), parents before
    /// children, without recursion.
    fn scan(&mut self, e: u32, skip_root: bool) {
        let icx = self.icx;
        let lo = icx.ast.descendants(e).start;
        let mut next = e + 1;
        while next > lo {
            let n = next - 1;
            let descend = (skip_root && n == e) || self.node(n);
            next = if descend { n } else { icx.ast.descendants(n).start };
        }
    }

    /// One expression node: whether to check its children.
    fn node(&mut self, n: u32) -> bool {
        let icx = self.icx;
        let a = icx.a(n);
        let Some(k) = icx.kind(n) else { return false };
        match k {
            NodeKind::MatchExpr => {
                self.flag(Reason::Match, a, String::new());
                false
            }
            // a closure: a value of a fn type
            NodeKind::Primary if icx.is(a, Term::KwFn) => {
                self.flag(Reason::Type, a, String::new());
                false
            }
            NodeKind::Primary => {
                if !self.heads.contains(&n) {
                    match self.name_res(n) {
                        Some(Res::Decl(d)) if !self.is_const(d) => {
                            self.flag(Reason::Type, a, String::new());
                        }
                        _ => self.value(n),
                    }
                }
                true
            }
            NodeKind::Postfix => {
                self.chain(n, false);
                true
            }
            NodeKind::Unary if icx.is(a, Term::Amp) || icx.is(a, Term::AmpAmp) => {
                self.flag(Reason::Borrow, a, String::new());
                true
            }
            NodeKind::Unary if icx.is(a, Term::KwUnsafe) => {
                self.flag(Reason::Block, a, String::new());
                true
            }
            NodeKind::Args | NodeKind::StructLit => true,
            _ if icx.is_expr(n) => {
                self.value(n);
                true
            }
            _ => false,
        }
    }

    /// Whether declaration `d` is a const: the one global a body reads as a uniform. A `static`
    /// is none.
    fn is_const(&self, d: DeclId) -> bool {
        self.icx.prog.decl(d).is_some_and(|x| x.kind == DeclKind::Const)
    }

    fn value(&mut self, n: u32) {
        if !self.lane(self.body.ty(n)) {
            self.flag(Reason::Type, self.icx.a(n), String::new());
        }
    }

    /// Postfix chain `n`, read or (`write`) assigned. The index expressions and arguments are
    /// nodes of their own.
    fn chain(&mut self, n: u32, write: bool) {
        let icx = self.icx;
        let Some(prim) = icx.first_child(n) else { return };
        self.heads.insert(prim);
        let head = icx
            .uses(prim)
            .iter()
            .rev()
            .filter(|u| !u.in_fmt)
            .find_map(|u| Some((u.token, root_of(icx.prog, u.res)?)));
        let start = head.map_or_else(|| icx.primary_end(prim), |(t, _)| t) + 1;
        let steps = chain_steps(icx, start, icx.postfix_end(n));
        let before = self.flags;
        let src = steps.iter().position(|s| matches!(s, RawStep::Index(o) if self.sources.contains(o)));
        let head_ty = self.body.ty(prim);
        let mut st = match (src, head) {
            (Some(_), _) => St::Elem,
            (None, Some((_, Root::Local(b)))) => {
                let t = self.body.local(b).unwrap_or(head_ty);
                if self.lane(t) {
                    St::Value
                } else if b == self.var || self.inside(b) {
                    St::Other
                } else {
                    St::Place
                }
            }
            (None, Some((t, Root::Global(d)))) if !write && !self.is_const(d) => {
                self.flag(Reason::Type, t, String::new());
                return;
            }
            (None, Some((_, Root::Global(_)))) if self.lane(head_ty) => St::Value,
            (None, Some((_, Root::Global(_)))) => St::Place,
            (None, None) if self.lane(head_ty) => St::Value,
            (None, None) if head_ty.is_none() && icx.is_path_head(prim) => St::Path,
            (None, None) => St::Other,
        };
        // a field step on the uniform place; an indexed read of it
        let (mut field, mut gathered) = (false, false);
        for &step in steps.iter().skip(src.map_or(0, |k| k + 1)) {
            let next = match (st, step) {
                (St::Elem, RawStep::Method(t, open)) => self.elem_method(t, open),
                (St::Elem, s) => {
                    self.flag(Reason::ElementType, step_tok(s), String::new());
                    None
                }
                (St::Value, RawStep::Method(t, open)) => self.scalar_method(t, open),
                (St::Value | St::Other, s) => {
                    self.flag(Reason::Type, step_tok(s), String::new());
                    None
                }
                (St::Place, RawStep::Field(t)) if gathered => {
                    self.flag(Reason::Type, t, String::new());
                    None
                }
                (St::Place, RawStep::Field(_)) => {
                    field = true;
                    Some(St::Place)
                }
                (St::Place, RawStep::Method(t, open)) => self.place_method(t, open),
                (St::Place, RawStep::Index(open)) => {
                    gathered = true;
                    self.gather(n, open, write)
                }
                (St::Path, RawStep::Field(_)) => Some(St::Path),
                (St::Path, RawStep::Method(t, open)) => {
                    self.call_step(t, open);
                    None
                }
                (St::Place | St::Path, RawStep::Other(t)) => {
                    self.other_step(t);
                    None
                }
                (St::Path, RawStep::Index(open)) => {
                    self.flag(Reason::Type, open, String::new());
                    None
                }
            };
            match next {
                Some(s) => st = s,
                None => return,
            }
        }
        if self.flags != before {
            return;
        }
        let at = icx.a(n);
        let lane = self.lane(self.body.ty(n));
        match st {
            St::Elem if !lane => self.flag(Reason::ElementType, at, String::new()),
            St::Elem => {}
            // a write of a uniform place or value
            _ if write => self.flag(Reason::Binding, at, String::new()),
            // a field of a uniform aggregate is no outer local
            St::Place if field && !gathered => self.flag(Reason::Type, at, String::new()),
            _ if !lane => self.flag(Reason::Type, at, String::new()),
            _ => {}
        }
    }

    /// A method of a source element: name token `t`, call `(` at `open`.
    fn elem_method(&mut self, t: u32, open: u32) -> Option<St> {
        match self.body.call_target(open) {
            Some(Target::Builtin { name, recv, .. }) => {
                if !self.lane(*recv) {
                    self.flag(Reason::ElementType, t, String::new());
                } else if SCALAR_METHODS.contains(name) {
                    return Some(St::Value);
                } else {
                    self.flag(Reason::Call, t, name.to_string());
                }
            }
            target => {
                let on_scalar = match target {
                    Some(Target::Method { method: MethodRef::Impl { impl_decl, .. }, .. }) => {
                        matches!(
                            self.tc.sigs.impl_def(*impl_decl).and_then(|i| i.head.as_ref()),
                            Some(TypeHead::Prim(Prim::Scalar(s)))
                                if !matches!(s, Scalar::F16 | Scalar::Bf16 | Scalar::Char | Scalar::Str)
                        )
                    }
                    Some(
                        Target::Method { method: MethodRef::Bound { self_ty, .. }, .. }
                        | Target::TraitMethod { self_ty, .. },
                    ) => self.lane(*self_ty),
                    _ => false,
                };
                if on_scalar {
                    let d = self.callee(open);
                    self.flag(Reason::Call, t, d);
                } else {
                    self.flag(Reason::ElementType, t, String::new());
                }
            }
        }
        None
    }

    /// A method of a lane value.
    fn scalar_method(&mut self, t: u32, open: u32) -> Option<St> {
        if matches!(self.body.call_target(open), Some(Target::Builtin { name, .. }) if SCALAR_METHODS.contains(name))
        {
            return Some(St::Value);
        }
        let d = self.callee(open);
        self.flag(Reason::Call, t, d);
        None
    }

    /// A method of a uniform place: `len` of a slice or array; else a call.
    fn place_method(&mut self, t: u32, open: u32) -> Option<St> {
        match self.body.call_target(open) {
            Some(Target::Builtin { name: "len", recv, .. })
                if !recv.is_none()
                    && matches!(
                        self.tc.types.kind(*recv),
                        TypeKind::Slice { .. } | TypeKind::Array { .. }
                    ) =>
            {
                return Some(St::Value);
            }
            Some(Target::Method { method: MethodRef::Impl { method, .. }, .. })
                if Some(*method) == self.push =>
            {
                self.flag(Reason::Push, t, String::new());
            }
            _ => {
                let d = self.callee(open);
                self.flag(Reason::Call, t, d);
            }
        }
        None
    }

    /// An index step `[` at `open` on a uniform place, in chain `n`: an indexed read.
    fn gather(&mut self, n: u32, open: u32, write: bool) -> Option<St> {
        match self.body.target(open) {
            Some(Target::Index { .. }) => {}
            Some(Target::Slice { .. }) => {
                self.flag(Reason::Type, open, String::new());
                return None;
            }
            t => {
                let d = self.target_name(t).unwrap_or_else(|| self.icx.tok_str(open).to_string());
                self.flag(Reason::Call, open, d);
                return None;
            }
        }
        if write {
            self.flag(Reason::IndexWrite, open, String::new());
            return None;
        }
        let icx = self.icx;
        let index = icx.kids_vec(n).iter().copied().find(|&c| icx.a(c) == open + 1 && icx.is_expr(c));
        if index.is_some_and(|e| self.neighbor(e)) {
            self.flag(Reason::Neighbor, open, String::new());
            return None;
        }
        Some(St::Place)
    }

    /// Whether index `e` is `i + c`, `i - c`, or `c + i`: `i` the loop variable, `c` a literal or
    /// a uniform name.
    fn neighbor(&self, e: u32) -> bool {
        let icx = self.icx;
        let e = peel(icx, e);
        if icx.kind(e) != Some(NodeKind::Add) {
            return false;
        }
        let kids = icx.kids_vec(e);
        let [x, y] = *kids.as_slice() else { return false };
        let op = icx.tk(icx.end_tok(x) + 1);
        let plus = op == Term::Plus as u8 || op == Term::PlusPercent as u8;
        let minus = op == Term::Minus as u8 || op == Term::MinusPercent as u8;
        let is_var = |c: u32| self.names(peel(icx, c), self.var);
        let uniform = |c: u32| {
            let c = peel(icx, c);
            icx.kind(c) == Some(NodeKind::Primary)
                && (icx.is(icx.a(c), Term::IntLit)
                    || (icx.is_path_head(c)
                        && match self.name_res(c) {
                            Some(Res::Local(b)) => b != self.var && !self.inside(b),
                            Some(Res::Decl(_)) => true,
                            _ => false,
                        }))
        };
        ((plus || minus) && is_var(x) && uniform(y)) || (plus && uniform(x) && is_var(y))
    }

    /// A call step of a module or type path: flagged at `t`, its `(` at `open`.
    fn call_step(&mut self, t: u32, open: u32) {
        if matches!(self.body.call_target(open), Some(Target::Variant { .. })) {
            self.flag(Reason::Type, t, String::new());
        } else {
            let d = self.callee(open);
            self.flag(Reason::Call, t, d);
        }
    }

    /// A call, `?`, struct literal, or turbofish step at `t`.
    fn other_step(&mut self, t: u32) {
        let icx = self.icx;
        if icx.is(t, Term::Question) {
            self.flag(Reason::Return, t, String::new());
        } else if icx.is(t, Term::LParen) {
            self.call_step(t, t);
        } else {
            self.flag(Reason::Type, t, String::new());
        }
    }

    /// The callee of the call whose `(` is `open`: its target's name, else the callee token's
    /// text, else nothing (still a call).
    fn callee(&self, open: u32) -> String {
        self.target_name(self.body.call_target(open))
            .or_else(|| Some(self.icx.tok_str(self.body.callee(open)?).to_string()))
            .unwrap_or_default()
    }

    /// The name of target `t` when it is a fn, method, or built-in: a fn's or method's
    /// checked-IR path, a built-in's name.
    fn target_name(&self, t: Option<&Target>) -> Option<String> {
        let (prog, sigs) = (self.icx.prog, &self.tc.sigs);
        Some(match t? {
            Target::Fn { decl, .. }
            | Target::Intrinsic { decl }
            | Target::TraitMethod { method: decl, .. }
            | Target::Method {
                method: MethodRef::Impl { method: decl, .. } | MethodRef::Bound { method: decl, .. },
                ..
            } => crate::lower::fn_path(prog, sigs, *decl),
            Target::Method { method: MethodRef::Builtin(b), .. } => b.name.to_string(),
            Target::Builtin { name, .. } => name.to_string(),
            Target::TypeQuery { op, .. } | Target::SoaRow { op, .. } => op.name().to_string(),
            Target::FenceStream => "fence_stream".to_string(),
            _ => return None,
        })
    }
}

/// The token of a chain step.
fn step_tok(s: RawStep) -> u32 {
    match s {
        RawStep::Field(t) | RawStep::Method(t, _) | RawStep::Index(t) | RawStep::Other(t) => t,
    }
}

/// `n` without the parentheses around it.
fn peel(icx: &ItemCx<'_>, mut n: u32) -> u32 {
    while icx.kind(n) == Some(NodeKind::Primary) && icx.is(icx.a(n), Term::LParen) {
        let Some(c) = icx.only_child(n) else { break };
        if icx.close(icx.a(n)) != icx.end_tok(c) + 1 {
            break;
        }
        n = c;
    }
    n
}

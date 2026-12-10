//! The drop schedule: which value is dropped where, the one answer the checks and the generated
//! code share.
//!
//! **Rows.** A body's schedule ([`Schedule`]) has one [`Row`] per drop the body may run: the
//! point ([`Point`]: where its owner ends, an exit that leaves it, the binding point of a pattern,
//! an assignment) and what is dropped there ([`Owner`]: a local, a temporary of a statement, a
//! part a moving pattern ignores, the value an assignment overwrites). The rows are made once per
//! body by the builder of the borrow CFG (stave-borrow `cfg`), each together with the CFG
//! statement that models the drop, so every check that reads the CFG (loans, moves, lock ranks,
//! joins) reads the schedule. A row is one value: a temporary is named by its statement and
//! the first and last token of the expression whose value it holds ([`Owner::Temp`], [`Made`],
//! [`value_key`]), which both stages compute from the syntax where they make it. The lowering
//! asks the schedule for every drop it emits ([`Schedule::has`]), each row at most once, and
//! for the order of the drops of each end and exit ([`Schedule::in_order`]): a drop without a
//! row, a second drop of one row, or a drop in another order is code no check has seen, an
//! internal error of the build. The other way round, the rows of code that can run are due
//! ([`Schedule::require`]): where the lowering lowers their point it must have decided each
//! one, so a drop it leaves out, or a value the checks keep alive that the code never made,
//! fails the build too. The lowering's side of both directions is a [`Ledger`].
//!
//! **Whether a drop runs.** The CFG's init dataflow decides it once per row ([`Runs`],
//! [`Schedule::runs`]): the drop runs where its owner is must-init, not where it is not
//! may-init, and tests the owner's flag where it is may-init and not must-init. The dataflow
//! is the generic body's; an instance deletes the arms of its constant conditions
//! ([`crate::constcond`]), and a tested drop in such an arm needs no flag, since nothing
//! reaches it. In each instance an owner has a flag exactly when one of the tested drops it
//! keeps is of the owner's value ([`Schedule::instance`], [`Tested`]). The lowering reads both
//! and decides neither.
//!
//! **Exits.** An exit that leaves scopes and statements drops in the order of their normal
//! ends, innermost first ([`exit_order`], which both stages call): the temporaries of a
//! statement after the locals of the scopes inside it.
//!
//! **Parts of a pattern.** A pattern that binds a non-Copy part by value takes its whole value;
//! the parts it does not bind are dropped at its binding point, in the order of
//! [`ignored_parts`], which both stages call ([`pat_shape`] reads the pattern for both).
//!
//! **Glue.** What the drop of a value of a type runs, in order ([`glue`]): the type's `Drop`
//! impl, then the glue of its parts in declaration order. The glue function, the call graph's
//! glue node, and the lock check of a value's own guards ([`crate::ranks`]) are made from it.

use rustc_hash::{FxHashMap, FxHashSet};
use stave_syntax::{NodeKind, Term};

use crate::Program;
use crate::decls::DeclKind;
use crate::ids::DeclId;
use crate::itemcx::ItemCx;
use crate::mono::InstKey;
use crate::resolve::Res;
use crate::sigs::Sigs;
use crate::traits::World;
use crate::types::{ConstArg, Interner, TypeId, TypeKind};

/// Where a drop runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Point {
    /// Where the owner ends: the end of its scope, of its statement, or of its loop.
    End,
    /// On the way out of the fn by the `return` at this token.
    Return(u32),
    /// On the way out of the fn by the `?` at this token.
    Try(u32),
    /// On the way to a loop's head or exit by the `break` or `continue` at this token.
    Jump(u32),
    /// The binding point of the pattern with this node.
    Bind(u32),
    /// The assignment whose destination is the expression with this node, before its write.
    Assign(u32),
}

/// What a drop drops.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Owner {
    /// The local of this binding node (a param: its node).
    Local(u32),
    /// A temporary of the statement with this node ([`crate::temps`]) holding the value named
    /// by [`Made`]. Both stages name a temporary so, each from the syntax where it makes the
    /// temporary: one row is one value.
    Temp(u32, Made),
    /// The part with this index in [`ignored_parts`] of the pattern at the point.
    Part(u32),
    /// The value the assignment at the point overwrites.
    Old,
}

/// The outermost constructor of a dropped value's type: the same in a generic body and in each
/// of its instances, unless the body's type is a type parameter ([`Head::Any`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Head {
    Any,
    Adt(DeclId),
    Tuple(u32),
    Array,
}

/// The value a temporary holds ([`Owner::Temp`]): the first and last token of the source text
/// it is the value of. Two values of one statement never share it: expression nodes with the
/// same first and last token are a node and its only child, one value, and a value no
/// expression stands for is named by a token no expression is made of ([`Made::tok`]). The
/// lowering refuses a second value with one key ([`Ledger::made`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Made {
    pub from: u32,
    pub to: u32,
}

impl Made {
    /// The value named by a single token that is no expression: the operand `select` does not
    /// pick (its method name), the item of a `for` iteration (the `for` keyword).
    pub fn tok(t: u32) -> Made {
        Made { from: t, to: t }
    }

    /// The value of postfix chain `n` up to the step ending at token `end`.
    pub fn step(icx: &ItemCx<'_>, n: u32, end: u32) -> Made {
        Made { from: icx.a(n), to: end }
    }
}

/// The [`Made`] of a temporary that holds the value of expression `n`, looking through
/// parentheses (`(e)` is the value of `e`).
pub fn value_key(icx: &ItemCx<'_>, mut n: u32) -> Made {
    for _ in 0..1_000_000 {
        let a = icx.a(n);
        if icx.kind(n) != Some(NodeKind::Primary)
            || !icx.is(a, Term::LParen)
            || icx.is(icx.close(a) - 1, Term::Comma)
        {
            break;
        }
        match icx.only_child(n) {
            Some(c) => n = c,
            None => break,
        }
    }
    Made { from: icx.a(n), to: icx.end_tok(n) }
}

/// The [`Head`] of type `t`.
pub fn head<I: Interner + ?Sized>(cx: &I, t: TypeId) -> Head {
    if t.is_none() {
        return Head::Any;
    }
    match cx.kind(t) {
        TypeKind::Adt { def, .. } => Head::Adt(*def),
        TypeKind::Tuple(ts) => Head::Tuple(ts.len() as u32),
        TypeKind::Array { .. } => Head::Array,
        _ => Head::Any,
    }
}

/// One scheduled drop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Row {
    pub point: Point,
    pub owner: Owner,
    pub head: Head,
}

/// Whether a scheduled drop runs where its point is reached, by the init dataflow of the
/// borrow CFG (stave-borrow `cfg`): forward may-init and must-init bits of the dropped value's
/// owner, just before the drop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Runs {
    /// Must-init: the drop runs.
    Always,
    /// Not may-init: no drop.
    Never,
    /// May-init and not must-init: the drop tests the owner's flag.
    Flag,
}

impl Runs {
    /// From the bits (may-init, must-init).
    pub fn of(may: bool, must: bool) -> Runs {
        match (may, must) {
            (_, true) => Runs::Always,
            (false, _) => Runs::Never,
            (true, false) => Runs::Flag,
        }
    }

    /// One answer for a row whose drop is reached at more than one place (a statement lowered
    /// at each `return`): the drop is tested unless every place agrees.
    pub fn join(self, other: Runs) -> Runs {
        if self == other { self } else { Runs::Flag }
    }
}

/// The tested drops of one instance of a body ([`Schedule::instance`]): one answer, which the
/// lowering of the instance reads for both its flags and its tested drops.
#[derive(Clone, Debug, Default)]
pub struct Tested {
    /// The tested drops the instance keeps, sorted.
    kept: Vec<(Point, Owner)>,
    /// The owners with a flag, sorted.
    flags: Vec<Owner>,
}

impl Tested {
    /// Whether the drop of `owner` at `point` is a tested drop the instance keeps.
    pub fn kept(&self, point: Point, owner: Owner) -> bool {
        self.kept.binary_search(&(point, owner)).is_ok()
    }

    /// Whether `owner` has a flag in the instance.
    pub fn flagged(&self, owner: Owner) -> bool {
        self.flags.binary_search(&owner).is_ok()
    }
}

/// The token where the drop of `owner` at `point` is lowered, as far as an instance's deleted
/// arms go ([`crate::constcond::DeadSites`]): an exit's token; a pattern's or an assignment's
/// node; at an end, the owner's binding (a local's scope is in an arm exactly when its binding
/// is) or the temporary's statement (a statement in an arm ends in it). `None`: in no deleted
/// arm, so a tested drop there keeps its flag.
pub fn row_tok(icx: &ItemCx<'_>, point: Point, owner: Owner) -> Option<u32> {
    match (point, owner) {
        (Point::Return(t) | Point::Try(t) | Point::Jump(t), _) => Some(t),
        (Point::Bind(n) | Point::Assign(n), _) => Some(icx.a(n)),
        (Point::End, Owner::Local(n)) => Some(icx.a(n)),
        (Point::End, Owner::Temp(s, _)) if s != crate::temps::NONE => Some(icx.a(s)),
        (Point::End, _) => None,
    }
}

/// The drops of one body (its closures and `spawn` bodies included: nodes and tokens are the
/// item's).
#[derive(Clone, Debug, Default)]
pub struct Schedule {
    rows: Vec<Row>,
    /// The drops in the order they were scheduled; once sealed, grouped by point.
    order: Vec<(Point, Owner)>,
    /// The drops the code must decide ([`Schedule::require`]).
    due: Vec<(Point, Owner)>,
    /// Whether each reachable drop runs ([`Schedule::runs`]), with the owner whose value it
    /// drops; a row the CFG's entry does not reach has none. Once sealed, sorted with one entry
    /// per row.
    runs: Vec<(Point, Owner, Runs, Owner)>,
    sorted: bool,
}

impl Schedule {
    /// Adds a row. The rows of one point are added in the order their drops run.
    pub fn add(&mut self, row: Row) {
        self.rows.push(row);
        self.order.push((row.point, row.owner));
        self.sorted = false;
    }

    /// The scheduled drop of `owner` at `point` is in code that can run: where the lowering
    /// lowers that point it must decide the drop (emit it, or leave it out because the owner
    /// holds no value or its type has no drop glue there).
    pub fn require(&mut self, point: Point, owner: Owner) {
        self.due.push((point, owner));
    }

    /// The drops the code must decide.
    pub fn due(&self) -> &[(Point, Owner)] {
        &self.due
    }

    /// The drop of `owner` at `point` is reached with `runs`, joined over every place that
    /// reaches it; `holder`: the owner whose value it drops (an assignment's old value: the
    /// local assigned), whose flag the drop tests.
    pub fn set_runs(&mut self, point: Point, owner: Owner, runs: Runs, holder: Owner) {
        self.runs.push((point, owner, runs, holder));
        self.sorted = false;
    }

    /// Whether the drop of `owner` at `point` runs (`None`: no path from the entry reaches it).
    pub fn runs(&self, point: Point, owner: Owner) -> Option<Runs> {
        if !self.sorted {
            let mut out: Option<Runs> = None;
            for &(p, o, r, _) in &self.runs {
                if p == point && o == owner {
                    out = Some(out.map_or(r, |x| x.join(r)));
                }
            }
            return out;
        }
        let i = self.runs.partition_point(|x| (x.0, x.1) < (point, owner));
        self.runs.get(i).filter(|x| x.0 == point && x.1 == owner).map(|x| x.2)
    }

    /// The owner whose value the drop of `owner` at `point` drops, whose flag a tested drop
    /// tests ([`Schedule::set_runs`]); `None` where no path from the entry reaches it.
    pub fn holder(&self, point: Point, owner: Owner) -> Option<Owner> {
        if !self.sorted {
            return self.runs.iter().find(|x| x.0 == point && x.1 == owner).map(|x| x.3);
        }
        let i = self.runs.partition_point(|x| (x.0, x.1) < (point, owner));
        self.runs.get(i).filter(|x| x.0 == point && x.1 == owner).map(|x| x.3)
    }

    /// The tested drops one instance keeps and the owners with a flag there: every tested drop
    /// ([`Runs::Flag`]) for which `deleted` (the row is in an arm the instance deletes) is
    /// false, and the owners whose values those drops drop.
    pub fn instance(&self, deleted: impl Fn(Point, Owner) -> bool) -> Tested {
        let mut out = Tested::default();
        for &(p, o, _, holder) in &self.runs {
            if self.runs(p, o) == Some(Runs::Flag) && !deleted(p, o) {
                out.kept.push((p, o));
                out.flags.push(holder);
            }
        }
        out.kept.sort_unstable();
        out.kept.dedup();
        out.flags.sort_unstable();
        out.flags.dedup();
        out
    }

    pub fn extend(&mut self, other: &Schedule) {
        self.rows.extend_from_slice(&other.rows);
        self.order.extend_from_slice(&other.order);
        self.due.extend_from_slice(&other.due);
        self.runs.extend_from_slice(&other.runs);
        self.sorted = false;
    }

    /// Sorts the rows for [`Schedule::has`] and [`Schedule::in_order`].
    pub fn seal(&mut self) {
        self.rows.sort_unstable();
        self.rows.dedup();
        // stable: the drops of a point stay in the order they run
        self.order.sort_by_key(|x| x.0);
        self.due.sort_unstable();
        self.due.dedup();
        self.runs.sort_unstable();
        let mut runs: Vec<(Point, Owner, Runs, Owner)> = Vec::with_capacity(self.runs.len());
        for &(p, o, r, h) in &self.runs {
            match runs.last_mut() {
                Some(x) if x.0 == p && x.1 == o => x.2 = x.2.join(r),
                _ => runs.push((p, o, r, h)),
            }
        }
        self.runs = runs;
        self.sorted = true;
    }

    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// Whether drops of `owners`, run one after the other at `point`, are scheduled there in
    /// that order (other scheduled drops may lie between them: a drop of a value that was moved
    /// out on the way does not run).
    pub fn in_order(&self, point: Point, owners: &[Owner]) -> bool {
        let (lo, hi) = if self.sorted {
            let lo = self.order.partition_point(|x| x.0 < point);
            (lo, lo + self.order[lo..].partition_point(|x| x.0 == point))
        } else {
            (0, self.order.len())
        };
        let mut rest = self.order[lo..hi].iter().filter(|x| x.0 == point).map(|x| x.1);
        owners.iter().all(|o| rest.any(|x| x == *o))
    }

    /// Whether a drop of `owner` at `point` is scheduled for a value whose type has head `head`.
    pub fn has(&self, point: Point, owner: Owner, head: Head) -> bool {
        let fits = |r: &Row| {
            r.point == point
                && r.owner == owner
                && (r.head == head || r.head == Head::Any || head == Head::Any)
        };
        if !self.sorted {
            return self.rows.iter().any(fits);
        }
        let lo = self.rows.partition_point(|r| (r.point, r.owner) < (point, owner));
        self.rows[lo..].iter().take_while(|r| r.point == point && r.owner == owner).any(fits)
    }
}

/// One step of an early exit ([`exit_order`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leave {
    /// The open statement with this index (0 the outermost) is left: its temporaries end.
    Stmt(usize),
    /// The scope with this depth index (0 the outermost) is left: its locals end.
    Scope(usize),
    /// The temporaries above the exit's mark that no statement it leaves holds: made after a
    /// loop began and before its body's first statement (a `for` iteration's item), or, at a
    /// frame exit, outside every statement (none: each temporary belongs to the statement
    /// whose end ends it). Always the last step.
    Outside,
}

/// The order in which an exit (`return`, `?`, `break`, `continue`) leaves the open statements
/// `stmts..` and the scopes `scopes..depth`, the order their normal ends have: innermost
/// first, each scope after the statements opened inside it and before the statement it is
/// part of. `opened[i]`: the number of scopes open when statement `i` was opened (it is part
/// of scope `opened[i] - 1`). Both the checker's CFG and the lowering run their exit drops in
/// this order; the schedule's [`Schedule::in_order`] holds the lowering to the checker's rows.
///
/// With each step: whether what it leaves ends there (its storage, after its drops). A jump
/// ends all of it. A frame exit (`frame`: `return`, `?`) ends everything up to the last
/// statement it leaves, so a drop after it cannot read a local or temporary that its normal
/// end would have ended first; the scopes after that statement (the fn body's block, the
/// params) and [`Leave::Outside`] end with the frame.
pub fn exit_order(
    opened: &[usize],
    stmts: usize,
    scopes: usize,
    depth: usize,
    frame: bool,
) -> Vec<(Leave, bool)> {
    let mut out = Vec::with_capacity(opened.len().saturating_sub(stmts) + depth.saturating_sub(scopes));
    let mut i = opened.len();
    for s in (scopes..depth).rev() {
        while i > stmts && opened[i - 1] > s {
            i -= 1;
            out.push((Leave::Stmt(i), true));
        }
        out.push((Leave::Scope(s), true));
    }
    while i > stmts {
        i -= 1;
        out.push((Leave::Stmt(i), true));
    }
    out.push((Leave::Outside, true));
    if frame {
        let last = out.iter().rposition(|x| matches!(x.0, Leave::Stmt(_))).map_or(0, |k| k + 1);
        for x in &mut out[last..] {
            x.1 = false;
        }
    }
    out
}

/// What a lowering of one body did with the rows of its [`Schedule`]: the one record both
/// directions of the comparison read. A statement lowered more than once (an `ensures` clause,
/// at each return) is a copy of its own each time: each copy must emit or decide its rows by
/// itself ([`Ledger::open`]).
#[derive(Clone, Debug, Default)]
pub struct Ledger {
    /// The scheduled drops decided: emitted, or left out because the owner holds no value
    /// there or its type has no drop glue in this instance.
    asked: FxHashSet<(Point, Owner)>,
    /// The scheduled drops emitted, each once.
    consumed: FxHashSet<(Point, Owner)>,
    /// The values of each statement the lowering made, by key: `true` a temporary, `false` a
    /// value whose type has no drop glue in this instance (no temporary, no drop).
    made: FxHashMap<(u32, Made), bool>,
    /// The statements lowered, by node, with their first token.
    opened: FxHashMap<u32, u32>,
}

impl Ledger {
    /// Statement `stmt`, the tokens `span`, is lowered from here. Lowered again, the copy before
    /// it must have decided every due row of those tokens; then the record of those tokens is
    /// cleared, so this copy emits and decides them again. `tok`: the token a row belongs to
    /// ([`Ledger::left_out`]).
    pub fn open(
        &mut self,
        sched: Option<&Schedule>,
        stmt: u32,
        span: (u32, u32),
        tok: impl Fn(Point, Owner) -> u32,
        local_due: impl Fn(u32) -> bool,
    ) -> Result<(), String> {
        if self.opened.insert(stmt, span.0).is_none() {
            return Ok(());
        }
        if let Some(s) = sched
            && let Some((point, owner)) = self.left_out(s, Some(span), &tok, &local_due)
        {
            return Err(format!("a scheduled drop the lowering left out: {owner:?} at {point:?}"));
        }
        let (lo, hi) = span;
        let inside = |p: Point, o: Owner| (lo..=hi).contains(&tok(p, o));
        self.asked.retain(|&(p, o)| !inside(p, o));
        self.consumed.retain(|&(p, o)| !inside(p, o));
        self.made.retain(|&(st, m), _| !inside(Point::End, Owner::Temp(st, m)));
        // the statements inside are opened afresh by this copy
        self.opened.retain(|&n, a| n == stmt || !(lo..=hi).contains(a));
        Ok(())
    }

    /// A value of statement `stmt` named `key` is made: a temporary (`temp`) or, its type
    /// having no drop glue in this instance, none. A key names one value, so a second value
    /// with the key is a compiler bug: a decision for one would be read as one for the other.
    pub fn made(&mut self, stmt: u32, key: Made, temp: bool) -> Result<(), String> {
        match self.made.insert((stmt, key), temp) {
            Some(was) if was || temp => {
                Err(format!("two values of one statement named alike: {key:?} in {stmt}"))
            }
            _ => Ok(()),
        }
    }

    /// The drop of `owner` at `point` is decided where its point is lowered.
    pub fn decide(&mut self, point: Point, owner: Owner) {
        self.asked.insert((point, owner));
    }

    /// A drop of `owner` at `point`, of a value whose type has head `head`, is emitted: the
    /// schedule must have its row, and no drop of this copy may have consumed it.
    pub fn emit(&mut self, sched: &Schedule, point: Point, owner: Owner, head: Head) -> Result<(), String> {
        if !sched.has(point, owner, head) {
            return Err(format!("a drop the schedule does not have: {owner:?} at {point:?}"));
        }
        if !self.consumed.insert((point, owner)) {
            return Err(format!("a scheduled drop emitted twice: {owner:?} at {point:?}"));
        }
        Ok(())
    }

    /// The first due row (of the tokens `span`, else of the body) the lowering did not decide.
    /// A row is not due for a value the lowering found without drop glue in this instance: a
    /// local for which `local_due` is false, a temporary made with `temp` false.
    pub fn left_out(
        &self,
        sched: &Schedule,
        span: Option<(u32, u32)>,
        tok: impl Fn(Point, Owner) -> u32,
        local_due: impl Fn(u32) -> bool,
    ) -> Option<(Point, Owner)> {
        sched.due().iter().copied().find(|&(point, owner)| {
            let due = match owner {
                Owner::Temp(stmt, key) => self.made.get(&(stmt, key)) != Some(&false),
                Owner::Local(n) => local_due(n),
                Owner::Part(_) | Owner::Old => true,
            };
            let mine = span.is_none_or(|(lo, hi)| (lo..=hi).contains(&tok(point, owner)));
            due && mine && !self.asked.contains(&(point, owner))
        })
    }
}

/// The schedules of a program's checked bodies, by fn decl.
pub type Schedules = FxHashMap<DeclId, Schedule>;

// ---------- glue ----------

/// The parts a value's drop glue drops after the type's own `Drop` impl ran.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parts {
    None,
    /// A struct or a tuple: its fields, dropped in declaration order.
    Fields(Vec<TypeId>),
    /// An enum: the fields of each variant; the fields of the value's variant are dropped, in
    /// declaration order.
    Variants(Vec<Vec<TypeId>>),
    /// An array: its elements, dropped in index order.
    Elems(TypeId, u64),
}

impl Parts {
    /// Every part type, in order (an enum: variant by variant).
    pub fn flat(&self) -> Vec<TypeId> {
        match self {
            Parts::None => Vec::new(),
            Parts::Fields(fs) => fs.clone(),
            Parts::Variants(vs) => vs.iter().flatten().copied().collect(),
            Parts::Elems(e, _) => vec![*e],
        }
    }
}

/// What the drop of a value of the concrete type `t` runs: `method` (the instance of its
/// `Drop.drop`, on the whole value) first, then the glue of each of `parts` that has any, in
/// order. A part is alive until its own turn: while `method` runs every part is, while a field
/// is dropped the fields after it are.
#[derive(Clone, Debug)]
pub struct Glue {
    pub method: Option<InstKey>,
    pub parts: Parts,
}

/// The parameter of the drop glue of `t`: `&mut t`. The call graph builds it for every glue
/// node, so a type too tall for it is E0005 at the drop that needs the glue, and lowering builds
/// the same type.
pub fn glue_param<I: Interner + ?Sized>(cx: &mut I, t: TypeId) -> TypeId {
    cx.mk_ref(true, t)
}

/// The [`Glue`] of `t`.
pub fn glue<I: Interner + ?Sized>(w: &World<'_>, cx: &mut I, t: TypeId) -> Glue {
    let method = crate::mono::drop_method(w, cx, t);
    let parts = match cx.kind(t).clone() {
        TypeKind::Adt { def, .. } => {
            let is_enum = w.sigs.adt(def).is_some_and(|a| a.is_enum);
            let vs = crate::mono::adt_fields(w.sigs, cx, t).unwrap_or_default();
            if is_enum {
                Parts::Variants(vs)
            } else {
                Parts::Fields(vs.into_iter().next().unwrap_or_default())
            }
        }
        TypeKind::Tuple(ts) => Parts::Fields(ts.to_vec()),
        TypeKind::Array { elem, len: ConstArg::Value(n) } => Parts::Elems(elem, n),
        TypeKind::Array { elem, .. } => Parts::Elems(elem, 0),
        _ => Parts::None,
    };
    Glue { method, parts }
}

// ---------- patterns ----------

/// How a pattern binds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Move,
    Ref(bool),
}

/// A field's sub-pattern: a pattern, or a field named without one (a binding of that name).
#[derive(Clone, Copy, Debug)]
pub enum Sub {
    Pat(u32),
    Name(u32),
}

/// What a pattern is against a value.
#[derive(Clone, Debug)]
pub enum Shape {
    /// `_`.
    Wild,
    /// One name: the binding node.
    Name(u32),
    /// A literal, a range, a constant: a test that binds nothing.
    Test,
    /// A tuple, struct or variant pattern against (peeled) type `ty`: per field of the tuple,
    /// struct or variant its type and its sub-pattern (a pattern names every field, once).
    /// `mode`: how names inside bind.
    Parts { ty: TypeId, mode: Mode, variant: Option<u32>, fields: Vec<(TypeId, Sub)> },
}

/// One step from a value to a part of it: field `field` (of variant `variant` of an enum), of
/// type `ty`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub variant: Option<u32>,
    pub field: u32,
    pub ty: TypeId,
}

/// The types and answers a stage reads patterns with: the lowering with an instance's types,
/// the borrow checker with the definition's.
pub trait PatCx<'a> {
    fn icx(&self) -> ItemCx<'a>;
    fn prog(&self) -> &'a Program;
    fn sigs(&self) -> &'a Sigs;
    fn kind(&self, t: TypeId) -> TypeKind;
    /// Field types of the variants of ADT type `t` (struct: one variant).
    fn fields(&mut self, t: TypeId) -> Option<Vec<Vec<TypeId>>>;
    /// Whether type `t` has a `Drop` impl of its own.
    fn drop_impl(&mut self, t: TypeId) -> bool;
    /// Whether the binding at node `b`, bound by value, takes a non-Copy value: the answer of the
    /// definition ([`crate::typeck::TypedBody::binds_by_move`]).
    fn by_move(&mut self, b: u32) -> bool;
    /// A pattern the stages before accept cannot have this shape: a compiler bug at node `n`.
    fn bug(&mut self, n: u32, why: &'static str);
}

/// The type a pattern that is not one name sees: references peeled, the binding mode becoming
/// by reference under one.
pub fn peel_ty<'a, C: PatCx<'a> + ?Sized>(cx: &C, mut t: TypeId, mut mode: Mode) -> (TypeId, Mode) {
    for _ in 0..1_000_000 {
        match cx.kind(t) {
            TypeKind::Ref { mutable, inner } => {
                mode = match mode {
                    Mode::Move => Mode::Ref(mutable),
                    Mode::Ref(m) => Mode::Ref(m && mutable),
                };
                t = inner;
            }
            _ => break,
        }
    }
    (t, mode)
}

/// A pattern [`pat_shape`] cannot read. Taking it for a test would leave its value whole while
/// its names took parts of it, so it is a bug.
fn no_shape<'a, C: PatCx<'a> + ?Sized>(cx: &mut C, p: u32) -> Shape {
    cx.bug(p, "a pattern of no known shape");
    Shape::Test
}

/// The shape of pattern `p` against a value of type `t`.
pub fn pat_shape<'a, C: PatCx<'a> + ?Sized>(cx: &mut C, p: u32, t: TypeId, mode: Mode) -> Shape {
    let icx = cx.icx();
    let a = icx.a(p);
    if icx.is(a, Term::Underscore) {
        return Shape::Wild;
    }
    if icx.is(a, Term::KwMut) {
        return Shape::Name(p);
    }
    let kids = icx.kids_vec(p);
    if kids.first().is_some_and(|&l0| icx.kind(l0) == Some(NodeKind::Literal)) {
        return Shape::Test;
    }
    if icx.is(a, Term::LParen) {
        let close = icx.close(a);
        if kids.len() == 1 && !icx.is(close - 1, Term::Comma) {
            return pat_shape(cx, kids[0], t, mode);
        }
        let (dt, pm) = peel_ty(cx, t, mode);
        let ets = match cx.kind(dt) {
            TypeKind::Tuple(ts) => ts.to_vec(),
            _ => return no_shape(cx, p),
        };
        if kids.len() != ets.len() {
            return no_shape(cx, p);
        }
        let fields = ets.iter().zip(&kids).map(|(&et, &k)| (et, Sub::Pat(k))).collect();
        return Shape::Parts { ty: dt, mode: pm, variant: None, fields };
    }
    if !icx.is(a, Term::Ident) {
        return no_shape(cx, p);
    }
    let e = icx.chain_end(a);
    let has_paren = icx.is(e + 1, Term::LParen);
    let has_rec = icx.is(e + 1, Term::DotLBrace);
    if e == a && !has_paren && !has_rec {
        return Shape::Name(p);
    }
    let Some(target) = crate::patterns::pat_target(
        icx,
        cx.sigs(),
        |t| match cx.kind(t) {
            TypeKind::Adt { def, .. } => Some(def),
            _ => None,
        },
        p,
    ) else {
        return no_shape(cx, p);
    };
    let (is_variant, vi) = match target {
        crate::patterns::PatTarget::Variant { index, .. } => (true, index),
        crate::patterns::PatTarget::Struct(_) => (false, 0),
        crate::patterns::PatTarget::Const(_) => return Shape::Test,
    };
    let (dt, pm) = peel_ty(cx, t, mode);
    let Some(fts) = cx.fields(dt).and_then(|v| v.get(vi as usize).cloned()) else {
        return no_shape(cx, p);
    };
    let mut subs: Vec<Option<Sub>> = vec![None; fts.len()];
    if has_rec {
        let names: Vec<crate::ids::Sym> = match cx.kind(dt) {
            TypeKind::Adt { def, .. } => cx
                .sigs()
                .adt(def)
                .and_then(|ad| ad.variants.get(vi as usize))
                .map(|v| v.fields.iter().map(|f| f.name).collect())
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        for fp in kids {
            if icx.kind(fp) != Some(NodeKind::FieldPat) {
                continue;
            }
            let name = icx.sym(icx.a(fp));
            if let Some(fi) = names.iter().position(|&x| x == name)
                && fi < subs.len()
            {
                if subs[fi].is_some() {
                    cx.bug(fp, "a pattern names a field twice");
                }
                subs[fi] = Some(match icx.child(fp, NodeKind::Pattern) {
                    Some(sub) => Sub::Pat(sub),
                    None => Sub::Name(fp),
                });
            }
        }
    } else if has_paren {
        for (fi, &k) in kids.iter().enumerate().take(subs.len()) {
            subs[fi] = Some(Sub::Pat(k));
        }
    }
    // the type checker rejects a pattern that leaves a field out (E0208)
    let Some(subs) = subs.into_iter().collect::<Option<Vec<Sub>>>() else {
        cx.bug(p, "a pattern leaves a field out");
        return Shape::Test;
    };
    let fields = fts.into_iter().zip(subs).collect();
    Shape::Parts { ty: dt, mode: pm, variant: is_variant.then_some(vi), fields }
}

/// Whether sub-pattern `sub` of a field of type `ft` binds a non-Copy part by value.
fn sub_moves<'a, C: PatCx<'a> + ?Sized>(cx: &mut C, sub: Sub, ft: TypeId, mode: Mode) -> bool {
    match sub {
        Sub::Pat(q) => pat_moves(cx, q, ft, mode),
        Sub::Name(b) => mode == Mode::Move && cx.by_move(b),
    }
}

/// Whether pattern `p` against a value of type `t` binds a non-Copy part by value: such a
/// pattern moves its scrutinee, any other only reads it.
pub fn pat_moves<'a, C: PatCx<'a> + ?Sized>(cx: &mut C, p: u32, t: TypeId, mode: Mode) -> bool {
    match pat_shape(cx, p, t, mode) {
        Shape::Wild | Shape::Test => false,
        Shape::Name(b) => mode == Mode::Move && cx.by_move(b),
        Shape::Parts { mode, fields, .. } => {
            let mut any = false;
            for (ft, sub) in fields {
                any |= sub_moves(cx, sub, ft, mode);
            }
            any
        }
    }
}

/// The parts of a value of type `t` that pattern `p`, which moves it, does not bind by value:
/// the path of each from the value, in field order, a nested part in place of its field. Empty
/// when the pattern does not move the value. The pattern alone decides the list (a part whose
/// type has no drop glue is on it and drops nothing), so a part has the same index for the
/// definition and for every instance.
pub fn ignored_parts<'a, C: PatCx<'a> + ?Sized>(cx: &mut C, p: u32, t: TypeId) -> Vec<Vec<Step>> {
    let mut out = Vec::new();
    if pat_moves(cx, p, t, Mode::Move) {
        ignored(cx, p, t, Mode::Move, &mut Vec::new(), &mut out);
    }
    out
}

fn ignored<'a, C: PatCx<'a> + ?Sized>(
    cx: &mut C,
    p: u32,
    t: TypeId,
    mode: Mode,
    path: &mut Vec<Step>,
    out: &mut Vec<Vec<Step>>,
) {
    // a part behind a reference is not the scrutinee's
    if mode != Mode::Move {
        return;
    }
    if !pat_moves(cx, p, t, mode) {
        out.push(path.clone());
        return;
    }
    let Shape::Parts { ty, mode, variant, fields } = pat_shape(cx, p, t, mode) else { return };
    if mode != Mode::Move {
        return;
    }
    if cx.drop_impl(ty) {
        cx.bug(p, "a pattern takes apart a value whose type has a `Drop` impl");
        return;
    }
    for (fi, (ft, sub)) in fields.into_iter().enumerate() {
        path.push(Step { variant, field: fi as u32, ty: ft });
        match sub {
            Sub::Pat(q) => ignored(cx, q, ft, mode, path, out),
            Sub::Name(b) if mode == Mode::Move && cx.by_move(b) => {}
            Sub::Name(_) => out.push(path.clone()),
        }
        path.pop();
    }
}

/// Field types of the variants of ADT type `t` (struct: one variant).
pub fn adt_fields<I: Interner + ?Sized>(sigs: &Sigs, cx: &mut I, t: TypeId) -> Option<Vec<Vec<TypeId>>> {
    crate::mono::adt_fields(sigs, cx, t)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(point: Point, owner: Owner, head: Head) -> Row {
        Row { point, owner, head }
    }

    #[test]
    fn an_exit_leaves_innermost_first() {
        use Leave::{Outside, Scope, Stmt};
        let leaves = |v: Vec<(Leave, bool)>| v.into_iter().map(|x| x.0).collect::<Vec<_>>();
        // fn scope 0, body block 1: `match` statement 0 in the block, arm block 2 with
        // statement 1 (`if`), its block 3 with statement 2 (`return`)
        let opened = [2, 3, 4];
        let ret = exit_order(&opened, 0, 0, 4, true);
        assert_eq!(
            leaves(ret.clone()),
            [Stmt(2), Scope(3), Stmt(1), Scope(2), Stmt(0), Scope(1), Scope(0), Outside]
        );
        // a `return` ends all but the body's block and the params: the frame ends them
        assert_eq!(
            ret.iter().map(|x| x.1).collect::<Vec<_>>(),
            [true, true, true, true, true, false, false, false]
        );
        // a loop body opened at depth 2 inside statement 0: `break` leaves scopes 2.. and the
        // statements opened in them, and ends all of them
        let brk = exit_order(&opened, 1, 2, 4, false);
        assert_eq!(
            brk,
            [(Stmt(2), true), (Scope(3), true), (Stmt(1), true), (Scope(2), true), (Outside, true)]
        );
        // statements opened outside every scope left are left after them
        assert_eq!(leaves(exit_order(&[1, 1], 0, 1, 2, false)), [Scope(1), Stmt(1), Stmt(0), Outside]);
    }

    #[test]
    fn a_row_is_found_by_point_owner_and_head() {
        let mut s = Schedule::default();
        s.add(row(Point::End, Owner::Local(7), Head::Tuple(2)));
        s.add(row(Point::Try(40), Owner::Temp(12, Made::tok(13)), Head::Any));
        s.add(row(Point::Bind(9), Owner::Part(1), Head::Array));
        for sealed in [false, true] {
            if sealed {
                s.seal();
            }
            assert!(s.has(Point::End, Owner::Local(7), Head::Tuple(2)));
            // an instance's type under a definition's type parameter, and the reverse
            assert!(s.has(Point::Try(40), Owner::Temp(12, Made::tok(13)), Head::Array));
            assert!(s.has(Point::End, Owner::Local(7), Head::Any));
            assert!(!s.has(Point::End, Owner::Local(7), Head::Tuple(3)));
            assert!(!s.has(Point::End, Owner::Local(8), Head::Tuple(2)));
            assert!(!s.has(Point::Return(40), Owner::Temp(12, Made::tok(13)), Head::Any));
            assert!(!s.has(Point::Bind(9), Owner::Part(0), Head::Array));
        }
    }

    #[test]
    fn drops_of_one_point_keep_their_order() {
        let mut s = Schedule::default();
        let (a, b, c) = (Owner::Temp(3, Made::tok(4)), Owner::Local(5), Owner::Local(4));
        s.add(row(Point::Jump(20), a, Head::Any));
        s.add(row(Point::End, c, Head::Any));
        s.add(row(Point::Jump(20), a, Head::Any));
        s.add(row(Point::Jump(20), b, Head::Any));
        s.add(row(Point::Jump(20), c, Head::Any));
        s.seal();
        assert!(s.in_order(Point::Jump(20), &[a, a, b, c]));
        // a scheduled drop of a value that was moved out does not run
        assert!(s.in_order(Point::Jump(20), &[a, c]));
        assert!(s.in_order(Point::Jump(20), &[]));
        assert!(!s.in_order(Point::Jump(20), &[b, a]));
        assert!(!s.in_order(Point::Jump(20), &[a, a, a]));
        assert!(!s.in_order(Point::End, &[c, c]));
        assert!(!s.in_order(Point::Return(20), &[a]));
    }

    // The ledger tests below stand for a lowering by the calls it makes; nodes are their first
    // token, so a row belongs to the token `tok` gives.

    fn tok(p: Point, o: Owner) -> u32 {
        match (p, o) {
            (Point::Return(t) | Point::Try(t) | Point::Jump(t), _) => t,
            (Point::Bind(n) | Point::Assign(n), _) | (Point::End, Owner::Local(n)) => n,
            (Point::End, Owner::Temp(_, m)) => m.to,
            (Point::End, Owner::Part(_) | Owner::Old) => u32::MAX,
        }
    }

    fn all(_: u32) -> bool {
        true
    }

    fn sched(due: &[(Point, Owner)]) -> Schedule {
        let mut s = Schedule::default();
        for &(p, o) in due {
            s.add(row(p, o, Head::Any));
            s.require(p, o);
        }
        s.seal();
        s
    }

    fn left_out(l: &Ledger, s: &Schedule) -> Option<(Point, Owner)> {
        l.left_out(s, None, tok, all)
    }

    /// `let _ = &mk(2);` (statement 10, tokens `&` 13, `mk` 14, `)` 17): the temporary of
    /// `mk(2)` has glue, the reference has none.
    #[test]
    fn a_value_without_glue_excuses_only_its_own_row() {
        let (stmt, val, rf) = (10, Made { from: 14, to: 17 }, Made { from: 13, to: 17 });
        let s = sched(&[(Point::End, Owner::Temp(stmt, val))]);
        let lower = |emit: usize| {
            let mut l = Ledger::default();
            l.open(Some(&s), stmt, (10, 18), tok, all).unwrap();
            l.made(stmt, val, true).unwrap();
            l.made(stmt, rf, false).unwrap();
            let mut r = Ok(());
            for _ in 0..emit {
                l.decide(Point::End, Owner::Temp(stmt, val));
                r = r.and(l.emit(&s, Point::End, Owner::Temp(stmt, val), Head::Any));
            }
            (l, r)
        };
        let (l, r) = lower(1);
        assert!(r.is_ok() && left_out(&l, &s).is_none());
        // the drop of the temporary removed: the reference's record does not decide it
        let (l, _) = lower(0);
        assert_eq!(left_out(&l, &s), Some((Point::End, Owner::Temp(stmt, val))));
        // doubled
        assert!(lower(2).1.is_err());
        // a key the two values shared would be one record for two values: refused
        let mut l = Ledger::default();
        let shared = Made::tok(17);
        l.made(stmt, shared, true).unwrap();
        assert!(l.made(stmt, shared, false).is_err());
        let mut l = Ledger::default();
        l.made(stmt, shared, false).unwrap();
        assert!(l.made(stmt, shared, true).is_err());
        // a value without glue of another statement or key decides nothing here
        let mut l = Ledger::default();
        l.made(stmt + 1, val, false).unwrap();
        assert!(left_out(&l, &s).is_some());
    }

    /// `ensures(result == mz(i + 2).n() - 2)` (statement 50, tokens 50..=60, the temporary of
    /// `mz(..)` 52..=55, a statement nested in it at 53) lowered at three returns.
    #[test]
    fn each_copy_of_a_statement_decides_its_rows() {
        let (stmt, inner, val) = (50, 53, Made { from: 52, to: 55 });
        let key = (Point::End, Owner::Temp(stmt, val));
        let s = sched(&[key]);
        // per copy: how many times the drop is emitted
        let lower = |copies: &[usize]| -> Result<Ledger, String> {
            let mut l = Ledger::default();
            for &emit in copies {
                l.open(Some(&s), stmt, (50, 60), tok, all)?;
                l.open(Some(&s), inner, (53, 56), tok, all)?;
                l.made(stmt, val, true)?;
                for _ in 0..emit {
                    l.decide(key.0, key.1);
                    l.emit(&s, key.0, key.1, Head::Any)?;
                }
            }
            Ok(l)
        };
        let l = lower(&[1, 1, 1]).unwrap();
        assert!(left_out(&l, &s).is_none());
        // removed at the second return: refused when the third copy opens
        assert!(lower(&[1, 0, 1]).unwrap_err().contains("left out"));
        // removed at the last return: refused at the end of the body
        let l = lower(&[1, 1, 0]).unwrap();
        assert_eq!(left_out(&l, &s), Some(key));
        // moved from the second copy to the first
        assert!(lower(&[2, 0, 1]).unwrap_err().contains("twice"));
        // a statement lowered once is not a copy
        assert!(lower(&[1]).is_ok());
    }

    /// `let x = rd(&mk(2)) + small[6] + rd(&mk(3)); let e = mk(4);` (statement 20, the
    /// temporaries end at 24 and 36, `e` at 40): a lowering that stops at the index decides
    /// nothing after it, and no row is excused for that.
    #[test]
    fn rows_after_a_known_trap_are_due() {
        let (stmt, a, b) = (20, Made { from: 22, to: 24 }, Made { from: 33, to: 36 });
        let rows = [(Point::End, Owner::Temp(stmt, a)), (Point::End, Owner::Temp(stmt, b))];
        let mut all_rows = rows.to_vec();
        all_rows.push((Point::End, Owner::Local(40)));
        let s = sched(&all_rows);
        let mut l = Ledger::default();
        l.open(Some(&s), stmt, (20, 38), tok, all).unwrap();
        l.made(stmt, a, true).unwrap();
        l.decide(rows[0].0, rows[0].1);
        l.emit(&s, rows[0].0, rows[0].1, Head::Any).unwrap();
        assert_eq!(l.left_out(&s, Some((20, 38)), tok, all), Some(rows[1]));
        // the rest of the statement and the next one lowered after the trap: all decided
        l.made(stmt, b, true).unwrap();
        l.decide(rows[1].0, rows[1].1);
        assert_eq!(left_out(&l, &s), Some((Point::End, Owner::Local(40))));
        l.decide(Point::End, Owner::Local(40));
        assert!(left_out(&l, &s).is_none());
        // a local without glue in the instance is not due
        let mut l = Ledger::default();
        l.decide(rows[0].0, rows[0].1);
        l.decide(rows[1].0, rows[1].1);
        assert!(l.left_out(&s, None, tok, |n| n != 40).is_none());
    }
}

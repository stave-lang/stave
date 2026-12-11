//! Per-function lowering state: locals, the SSA environment, joins and their
//! block params, places (locals, memory, rvalues) and their projections, drops, requests, sites.
//! Expressions are in [`crate::lower_expr`], statements and patterns in [`crate::lower_stmt`].
//!
//! **Locals.** Every binding node of the checked body is a local, numbered by source position
//! (fn params first). A local whose address is taken (`&x`, an auto-referenced method receiver
//! rooted at it) or whose type needs drop lives in a `slot` created at the front of `b0`, in local
//! order, before any temporary slot; every other local is an SSA value held in the environment.
//!
//! **Joins.** A join block gets one param per SSA local declared before its construct and
//! assigned inside it (a syntactic pre-pass over assignment statements), in local order, after
//! the construct's own leading params (an expression value, a `for` counter). Dead params are
//! removed afterwards ([`crate::lower_post`]), which leaves exactly the live ones.
//!
//! **Owners and drops.** An owner is a droppable local or a temporary with drop glue; temporaries
//! are numbered after the locals, as they are made. The environment holds, per owner, whether it
//! holds its value ([`Init`]): a by-value read of the owner moves it out, a binding or an
//! assignment of the whole brings it back. A value moves whole: a pattern that binds a part by
//! value takes the owner apart where the pattern is committed and drops the parts it ignores
//! there; a part moved by an expression does not reach the lowering. The state flows along
//! every edge the lowering builds: a join merges the states of its edges. Whether a drop runs
//! is not the lowering's to decide: the drop schedule says it per drop ([`Runs`]: emitted,
//! left out, or behind a test of the owner's flag), and which owners have a flag
//! ([`FnCx::make_flags`]). A flag is a `bool` slot, cleared at entry, set where its owner gets
//! its value, cleared where the value is moved out and after each drop of the owner. An
//! owner is dropped where it ends: a local at the end of its scope (reverse declaration order),
//! a temporary at the end of its statement (reverse creation order), both on every `break`,
//! `continue`, `return`, and `?` that leaves them; a place is dropped before it is overwritten.
//! Every drop of a checked body is asked of the body's drop schedule first ([`crate::drops`],
//! [`FnCx::scheduled`]), and the drops of one end or exit of their order there: the schedule is
//! what the borrow checker's CFG has, so a drop it lacks, or in another order, is a drop the
//! checks did not read, and the job fails.

use rustc_hash::{FxHashMap, FxHashSet};
use stave_ir::ir::ConstId;
use stave_ir::{Block, CastKind, FuncBuilder, FuncId, IntrinsicId, Op, Operand, Site, StrId, Value};
use stave_syntax::{NodeKind, Term};

use crate::Program;
use crate::decls::DeclKind;
use crate::drops::{Ledger, Made, Owner, Point, Runs};
use crate::ids::DeclId;
use crate::itemcx::{Brackets, ItemCx};

use crate::mono::{InstKey, LangFns, Req, Resolved};
use crate::resolve::Res;
use crate::sigs::Sigs;
use crate::traits::{MethodRef, World};
use crate::typeck::{Target, Typeck, TypedBody};
use crate::types::{ConstArg, GArg, Interner, Overlay, TypeId, TypeKind, TypeTable};

pub(crate) type Ty = TypeId;

/// Program-wide read-only inputs of one lowering round.
pub(crate) struct G<'a> {
    pub prog: &'a Program,
    pub tc: &'a Typeck,
    pub sigs: &'a Sigs,
    /// typeck's canonical table plus the types interned by earlier rounds.
    pub table: &'a TypeTable,
    pub brackets: &'a [Brackets],
    pub lang: &'a LangFns,
    /// `static` / `static mut` decl → index in `Module::statics`.
    pub statics: &'a FxHashMap<DeclId, u32>,
    /// Per package: built-in (std, runtime, arch).
    pub builtin_pkg: &'a [bool],
    /// Variant indices (`Option.None/Some`, `Result.Ok/Err`).
    pub opt_none: u32,
    pub opt_some: u32,
    pub res_ok: u32,
    pub res_err: u32,
    /// Some fn checks a `requires`: calls that can reach one store the user site first.
    pub any_requires: bool,
    /// Borrow expressions get an instruction of their own and a row in `Body::borrows`.
    pub borrows: bool,
    /// The features generic instances inherit from their type arguments, beyond their `needs`.
    pub inherited: &'a FxHashMap<InstKey, u64>,
    /// Per fn instance with constant conditions: the call graph's answers
    /// ([`crate::callgraph::CallGraph::taken`]), keyed in this table.
    pub taken: &'a FxHashMap<InstKey, Box<[bool]>>,
    /// Lowered as a dynamic x86-64 binary (`dl_open` present in reachable IR); `link_dynamic()`
    /// folds to `1`, otherwise `0`.
    pub link_dyn: bool,
    /// The drop schedules of the checked bodies ([`crate::drops`]); `None`: the program was
    /// lowered without a borrow check.
    pub drops: Option<&'a crate::drops::Schedules>,
}

impl<'a> G<'a> {
    pub fn world(&self) -> World<'a> {
        World { prog: self.prog, sigs: self.sigs }
    }

    /// Whether decl `d` belongs to a built-in package.
    pub fn builtin_decl(&self, d: DeclId) -> bool {
        self.prog
            .decl(d)
            .and_then(|x| self.prog.module(x.module))
            .is_some_and(|m| self.builtin_pkg.get(m.package.idx()).copied().unwrap_or(false))
    }

    /// Whether a call of decl `d` can run a `requires` check, which reports at the user site:
    /// `d` checks one, or `d` is a dispatch fn (its arm may).
    pub fn reaches_requires(&self, d: DeclId) -> bool {
        if !self.any_requires {
            return false;
        }
        if self.prog.decl(d).is_some_and(|x| x.flags.has(crate::decls::DeclFlags::DISPATCH)) {
            return true;
        }
        self.tc.body(d).and_then(|b| b.contracts.as_deref()).is_some_and(|c| !c.checked_requires().is_empty())
    }
}

/// What a [`LowerError`] means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerErrorKind {
    /// A valid construct stage0 does not lower yet (vector code, f16 literals, ...).
    Unsupported,
    /// An inconsistency between the checked program and lowering: a compiler bug.
    Internal,
}

/// A lowering error (unsupported construct or internal inconsistency).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LowerError {
    pub kind: LowerErrorKind,
    /// Checked-IR path of the fn being lowered.
    pub func: String,
    /// `file:line:col` of the construct, if known.
    pub at: String,
    pub msg: String,
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: in {}: {}", self.at, self.func, self.msg)
    }
}

impl std::error::Error for LowerError {}

/// The value of an expression.
#[derive(Clone, Debug)]
pub(crate) enum E {
    V(Operand, Ty),
    Unit,
    /// The current block is terminated (a diverging expression).
    Never,
    P(Place),
}

#[derive(Clone, Debug)]
pub(crate) enum Base {
    /// An SSA local.
    Local(usize),
    /// Memory at a pointer (thin, or fat for a slice / `str` place): the pointer and its type.
    Mem(Operand, Ty),
    /// Read-only static memory of a promoted `const`: thin `*const T` (or slice `&[E]`) and its type.
    ConstMem(Operand, Ty),
    /// An rvalue aggregate.
    Val(Operand, Ty),
}

#[derive(Clone, Debug)]
pub(crate) enum Proj {
    /// Field `i` (struct or tuple), result type.
    Field(u32, Ty),
    /// Element (array or slice), index operand, result type, site token of the `[`.
    Elem(Operand, Ty, u32),
    /// Field `f` of variant `v`, result type.
    EnumField(u32, u32, Ty),
}

#[derive(Clone, Debug)]
pub(crate) struct Place {
    pub base: Base,
    pub proj: Vec<Proj>,
    pub ty: Ty,
    /// The local the place is rooted at without a dereference (moves).
    pub root: Option<usize>,
    /// Reached through a `&` reference (or a match guard's binding) with no intervening raw dereference.
    pub shared: bool,
}

/// A local of the job's body.
#[derive(Clone, Debug)]
pub(crate) struct LocalInfo {
    pub node: u32,
    pub ty: Ty,
    /// Lives in a slot.
    pub mem: bool,
    pub drop: bool,
    /// The flag of an owner: a `bool` slot of the fn that owns it, set while it holds its value.
    pub flag: Option<Operand>,
    /// A temporary.
    pub temp: Option<Temp>,
}

/// Whether an owner holds its value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Init {
    /// No: not bound yet, moved out, or dropped.
    #[default]
    Gone,
    Full,
}

/// Where a temporary's value is.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Home {
    Slot(Operand),
    /// An SSA value, put into a slot only where a part of it is dropped.
    Val(Operand),
    /// The array of a `for` loop over an array value, in a slot: the loop takes its elements one
    /// by one, and the owner holds the ones from the index in the second slot (a `usize`) on.
    Rest(Operand, Operand),
}

/// What ends a temporary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ends {
    /// Its statement: the index in [`FnState::temps`].
    Stmt(usize),
    /// The scope with this index in [`FnState::scopes`].
    Scope(usize),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Temp {
    pub home: Home,
    pub ends: Ends,
    /// The innermost statement open when it was made ([`crate::temps`]).
    pub stmt: u32,
    /// The value it holds ([`crate::drops::Owner::Temp`]): with `stmt` its owner key in the
    /// drop schedule.
    pub made: Made,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Env {
    pub vals: Vec<Option<Operand>>,
    /// Per owner. Shorter than the owner list when temporaries were made since: those are `Gone`.
    pub st: Vec<Init>,
}

/// A join block under construction.
#[derive(Clone, Debug)]
pub(crate) struct Join {
    pub block: Block,
    pub prefix: Vec<Value>,
    pub locals: Vec<usize>,
    pub params: Vec<Value>,
    /// Merged owner states of the edges so far (`None`: no edge yet).
    pub st: Option<Vec<Init>>,
    /// Locals declared before the construct (their states merge).
    pub outer: usize,
    /// The statements and scopes open when the join was made: their temporaries outlive the
    /// construct (their states merge).
    pub stmts: usize,
    pub scopes: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum LoopKind {
    /// `while` / `loop`: `continue` goes to the head with no prefix.
    Plain,
    /// `for` over a range or a sequence: `continue` steps the counter (`i + step`: 1, or the
    /// lane count of a chunk loop); inclusive ranges also carry the `more` flag (`i != end`).
    Count { i: Operand, ty: Ty, end: Option<Operand>, step: u32 },
}

#[derive(Clone, Debug)]
pub(crate) struct LoopCx {
    pub head: usize,
    pub exit: usize,
    pub scope: usize,
    pub kind: LoopKind,
    /// The lengths of `temps` and `stmt_slots` where the loop began: a `break` or `continue`
    /// leaves what lies above them ([`crate::drops::Leave::Outside`]).
    pub marks: (usize, usize),
}

/// One function being built (the instance, a closure, or drop glue).
pub(crate) struct FnState {
    pub b: FuncBuilder,
    pub slot: Vec<Option<Operand>>,
    pub env: Env,
    pub scopes: Vec<Vec<usize>>,
    pub loops: Vec<LoopCx>,
    pub joins: Vec<Join>,
    /// The temporaries of the open statements, in creation order.
    pub temps: Vec<usize>,
    /// Per open statement (or condition, guard, value branch or arm, clause): where its
    /// temporaries start in `temps`.
    pub stmts: Vec<usize>,
    /// The node of each open statement ([`crate::temps`]), innermost last.
    pub open: Vec<u32>,
    /// The node being lowered: a temporary made now is made by it.
    pub cur: u32,
    /// Per open statement: the number of scopes open when it was opened
    /// ([`crate::drops::exit_order`]).
    pub stmt_depth: Vec<usize>,
    /// The owners from this number on are this fn's own temporaries; those below belong to the
    /// fns around a closure body (and are the locals).
    pub own_temps: usize,
    /// Where the next temporary's flag goes among the slots: after the locals' slots and the
    /// flags made before it.
    pub flag_at: usize,
    /// The arms of constant conditions the instance deletes that are being lowered.
    pub deleted: u32,
    /// Subset of `deleted` whose calls/intrinsics/strings/sites must not be requested (`link_dynamic`).
    pub pruned: u32,
    pub ret: Ty,
    pub site_consts: Vec<ConstId>,
    /// The values of the int constants made by [`FnCx::int`], by constant index.
    pub kvals: Vec<Option<i128>>,
    /// The user site stored last in the current block (no store between: std code stores none).
    pub last_site: Option<(Block, u32)>,
    /// Open `scope` statements: (scope depth of their block, the `&mut usize` thread-list
    /// handle); their spawns are joined when that scope ends or is left.
    pub scope_handles: Vec<(usize, Operand)>,
    /// While a `let` initializer is lowered: (the initializer's node, the local the `let` binds,
    /// which is in a slot); an array repeat at that node fills the local's slot in place.
    pub fill_into: Option<(u32, usize)>,
    /// The fn has `ensures` clauses (never set for a closure): each return checks them, and the
    /// end of a unit body (this token, the body's `}`) does too.
    pub ensures_end: Option<u32>,
    /// `&mut` chunk bindings: (scope depth of the chunk body, the write-back of the binding's
    /// slot); written back when that scope ends or is left.
    pub write_backs: Vec<(usize, WriteBack)>,
    /// The borrow side table of the body so far: borrows, and the other events.
    pub borrows: Vec<stave_ir::BorrowMark>,
    pub events: Vec<stave_ir::EventMark>,
    /// While the pattern of a `match` arm with a guard binds: the moves it makes (pointer to
    /// the place, its type). They happen when the guard holds, not when the names are bound.
    pub held: Option<Vec<(Operand, Ty)>>,
    /// With the borrow side table on: the slots of the rvalues whose address the open
    /// statements took (pointer, its type), in order, and per open statement where its slots
    /// start. Each ends with its statement ([`FnCx::end_temps`]).
    pub stmt_slots: Vec<(Operand, Ty)>,
    pub slot_marks: Vec<usize>,
    /// The site of an instruction that has none of its own: the statement's, with the borrow
    /// side table on (a report names source lines); else none.
    pub stmt_site: Site,
    /// The exit being lowered, whose drops are the ones emitted now (else [`Point::End`]).
    pub point: Point,
    /// The drop about to be emitted was found on the schedule ([`FnCx::scheduled`]).
    pub ticket: bool,
    /// While the owners of one end or exit are dropped: the ones dropped so far, in order
    /// ([`FnCx::end_run`]).
    pub run: Option<Vec<Owner>>,
    /// A closure or `spawn` body: the locals it captures. A capture is a reference to a local
    /// of a fn around, which holds its value whenever the body runs.
    pub captures: Vec<usize>,
    /// The captures of [`FnState::captures`] the body only reads: their slot is a `&`.
    pub shared_captures: Vec<usize>,
}

/// The write-back of a `&mut` chunk binding: the vector in `slot` goes to `s[i..i+N]`, only the
/// active lanes of `mask` in a masked tail.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WriteBack {
    pub slot: Operand,
    pub vt: Ty,
    pub s: Operand,
    pub i: Operand,
    pub mask: Option<Operand>,
    pub tok: u32,
}

/// The lowered function.
pub(crate) struct FnOut {
    /// Closure index (`None`: the job's own fn).
    pub closure: Option<u32>,
    pub params: Vec<Ty>,
    pub ret: Option<Ty>,
    pub body: Option<stave_ir::Body>,
    pub site_consts: Vec<ConstId>,
    /// A closure's `fn` token (its PC-table site).
    pub name_off: Option<(stave_diag::FileId, u32)>,
}

/// Everything a job produced (one instance with its closures, or one drop glue).
pub(crate) struct JobOut {
    pub funcs: Vec<FnOut>,
    pub reqs: Vec<Req>,
    pub strs: Vec<Vec<u8>>,
    pub intrs: Vec<String>,
    pub sites: Vec<(stave_diag::FileId, u32)>,
    pub local_types: Vec<TypeKind>,
    pub err: Option<LowerError>,
    /// The fn's name token.
    pub name: Option<(stave_diag::FileId, u32)>,
    /// The target does not build the fn ([`stave_ir::Func::unbuilt`]).
    pub unbuilt: bool,
}

/// The lowering context of one job.
pub(crate) struct FnCx<'a> {
    pub g: &'a G<'a>,
    pub icx: ItemCx<'a>,
    /// Lowering a checked body (false: drop glue).
    pub has_body: bool,
    pub tb: Option<&'a TypedBody>,
    pub tys: Overlay<'a>,
    pub args: Vec<GArg>,
    /// The instance's answer to each constant condition of the body ([`G::taken`]).
    pub taken: Option<&'a [bool]>,
    pub self_ty: Option<Ty>,
    /// The caller is not in a built-in package (user sites, runtime/README.md).
    pub user: bool,
    pub path: String,
    pub locals: Vec<LocalInfo>,
    pub by_node: FxHashMap<u32, usize>,
    /// Assignment statements: (statement node, local), sorted.
    pub assigns: Vec<(u32, usize)>,
    /// Closure-body nodes (literals and `spawn` bodies) in `@<enclosing>.<k>` order.
    pub closure_nodes: Vec<u32>,
    /// Their captures (crate::closures), same order.
    pub closure_info: Vec<crate::closures::ClosureInfo>,
    pub reqs: Vec<Req>,
    req_map: FxHashMap<Req, u32>,
    pub strs: Vec<Vec<u8>>,
    str_map: FxHashMap<Vec<u8>, u32>,
    pub intrs: Vec<String>,
    pub sites: Vec<(stave_diag::FileId, u32)>,
    site_map: FxHashMap<u32, u32>,
    pub drop_memo: FxHashMap<Ty, bool>,
    subst_memo: FxHashMap<Ty, Ty>,
    /// The `?` tokens of the body, sorted.
    pub try_toks: Vec<u32>,
    /// While a match guard is lowered: the owner states when it started, and whether an owner
    /// that held a value then was moved out of since.
    pub guard: Option<(Vec<Init>, bool)>,
    /// With the borrow side table on: binding nodes of the locals that live in a slot because a
    /// value is moved out of them (a move is an event on the bytes of its place).
    pub slotted: FxHashSet<u32>,
    /// Discovered during this attempt: locals that need such a slot.
    pub need_slot: Vec<u32>,
    copy_memo: FxHashMap<Ty, bool>,
    pub err: Option<LowerError>,
    pub f: FnState,
    pub outs: Vec<FnOut>,
    pub depth: u32,
    /// The token of the call being lowered (site of calls the lowering adds, e.g. `as_str`).
    pub cur_tok: u32,
    /// `n_parent` of the body's signature (generic numbering of cast types).
    pub cur_n_parent: u32,
    /// The unsubstituted impl self type of a method body.
    pub raw_self_ty: Option<Ty>,
    /// The needs of the fn being lowered (its closures have the same).
    pub needs: stave_target::FeatureSet,
    /// The `old(e)` snapshots taken at entry, by the call's `(` token: (value, type).
    pub old_vals: FxHashMap<u32, (Operand, Ty)>,
    /// The local `result` names in the `ensures` clauses.
    pub result_local: Option<usize>,
    /// Lowering a `requires` clause: no user-site stores, so a false clause reports the site
    /// the caller stored.
    pub hold_site: bool,
    /// The drop schedule of the body being lowered, when the borrow checker made one.
    pub sched: Option<&'a crate::drops::Schedule>,
    /// The tested drops this instance keeps and its flagged owners, from the schedule and the
    /// instance's deleted arms ([`FnCx::instance_flags`]).
    pub tested: crate::drops::Tested,
    /// What the lowering did with the rows of the schedule ([`FnCx::scheduled`],
    /// [`FnCx::check_asked`]).
    pub ledger: Ledger,
}

impl<'a> FnCx<'a> {
    pub fn new(g: &'a G<'a>, icx: ItemCx<'a>, path: String) -> FnCx<'a> {
        FnCx {
            g,
            icx,
            has_body: false,
            tb: None,
            tys: Overlay::new(g.table),
            args: Vec::new(),
            taken: None,
            self_ty: None,
            user: false,
            path,
            locals: Vec::new(),
            by_node: FxHashMap::default(),
            assigns: Vec::new(),
            closure_nodes: Vec::new(),
            closure_info: Vec::new(),
            reqs: Vec::new(),
            req_map: FxHashMap::default(),
            strs: Vec::new(),
            str_map: FxHashMap::default(),
            intrs: Vec::new(),
            sites: Vec::new(),
            site_map: FxHashMap::default(),
            drop_memo: FxHashMap::default(),
            subst_memo: FxHashMap::default(),
            try_toks: Vec::new(),
            guard: None,
            slotted: FxHashSet::default(),
            need_slot: Vec::new(),
            copy_memo: FxHashMap::default(),
            err: None,
            f: FnState::new(&[], TypeId::NONE),
            outs: Vec::new(),
            depth: 0,
            cur_tok: 0,
            cur_n_parent: 0,
            raw_self_ty: None,
            needs: stave_target::FeatureSet::EMPTY,
            old_vals: FxHashMap::default(),
            result_local: None,
            hold_site: false,
            sched: None,
            tested: crate::drops::Tested::default(),
            ledger: Ledger::default(),
        }
    }

    pub fn icx(&self) -> ItemCx<'a> {
        self.icx
    }

    pub fn tb(&self) -> &'a TypedBody {
        match self.tb {
            Some(t) => t,
            None => empty_body(),
        }
    }

    // ---------- errors ----------

    /// An internal error at token `tok` (a compiler bug); the first error of the fn is kept.
    pub fn fail_at(&mut self, tok: Option<u32>, msg: impl Into<String>) -> E {
        self.error_at(LowerErrorKind::Internal, tok, msg.into())
    }

    pub fn fail(&mut self, n: u32, msg: impl Into<String>) -> E {
        let tok = Some(self.icx.a(n));
        self.fail_at(tok, msg)
    }

    /// A valid construct stage0 does not lower yet, at token `tok`.
    pub fn unsupported_at(&mut self, tok: Option<u32>, msg: impl Into<String>) -> E {
        self.error_at(LowerErrorKind::Unsupported, tok, msg.into())
    }

    /// Vector code, which stage0 does not generate yet; `what` names the construct.
    pub fn vector_unsupported(&mut self, tok: Option<u32>, what: &str) -> E {
        self.unsupported_at(tok, format!("vector code generation is not implemented yet: {what}"))
    }

    fn error_at(&mut self, kind: LowerErrorKind, tok: Option<u32>, msg: String) -> E {
        if self.err.is_none() {
            let at = match (tok, self.has_body) {
                (Some(t), true) => {
                    let sp = self.icx.tok_span(t);
                    match self.g.prog.source_map.locate(sp) {
                        Ok(l) => format!("{}:{}:{}", l.path, l.line, l.col),
                        Err(_) => String::from("?"),
                    }
                }
                _ => String::from("?"),
            };
            self.err = Some(LowerError { kind, func: self.path.clone(), at, msg });
        }
        if self.f.b.is_open() {
            self.f.b.unreachable();
        }
        E::Never
    }

    // ---------- types ----------

    pub fn sub(&mut self, t: Ty) -> Ty {
        if t.is_none() || (self.args.is_empty() && self.self_ty.is_none()) {
            return t;
        }
        if let Some(&r) = self.subst_memo.get(&t) {
            return r;
        }
        let args = std::mem::take(&mut self.args);
        let r = self.tys.subst(t, &args, self.self_ty);
        self.args = args;
        self.subst_memo.insert(t, r);
        r
    }

    /// The substituted type of node `n` (`NONE` if it has none).
    pub fn nty(&mut self, n: u32) -> Ty {
        let t = self.tb().ty(n);
        self.sub(t)
    }

    pub fn kind(&self, t: Ty) -> TypeKind {
        self.tys.kind(t).clone()
    }

    pub fn t_bool(&mut self) -> Ty {
        self.tys.intern(TypeKind::Bool)
    }

    pub fn t_unit(&mut self) -> Ty {
        self.tys.intern(TypeKind::Tuple(Box::new([])))
    }

    pub fn t_int(&mut self, signed: bool, bits: crate::types::IntBits) -> Ty {
        self.tys.intern(TypeKind::Int { signed, bits })
    }

    pub fn t_usize(&mut self) -> Ty {
        self.t_int(false, crate::types::IntBits::Size)
    }

    pub fn t_u32(&mut self) -> Ty {
        self.t_int(false, crate::types::IntBits::B32)
    }

    pub fn t_ref(&mut self, mutable: bool, t: Ty) -> Ty {
        self.tys.intern(TypeKind::Ref { mutable, inner: t })
    }

    pub fn t_ptr(&mut self, mutable: bool, t: Ty) -> Ty {
        self.tys.intern(TypeKind::Ptr { mutable, inner: t })
    }

    pub fn is_unit(&self, t: Ty) -> bool {
        matches!(self.tys.kind(t), TypeKind::Tuple(ts) if ts.is_empty())
    }

    pub fn is_never(&self, t: Ty) -> bool {
        matches!(self.tys.kind(t), TypeKind::Never)
    }

    /// IR return type: `None` for unit and `never`.
    pub fn ret_of(&self, t: Ty) -> Option<Ty> {
        if t.is_none() || self.is_unit(t) || self.is_never(t) { None } else { Some(t) }
    }

    pub fn pointee(&self, t: Ty) -> Option<(Ty, bool, bool)> {
        match self.tys.kind(t) {
            TypeKind::Ref { mutable, inner } => Some((*inner, *mutable, false)),
            TypeKind::Ptr { mutable, inner } => Some((*inner, *mutable, true)),
            _ => None,
        }
    }

    /// A pointer type like `like` (ref / raw, same mutability) to `inner`.
    pub fn ptr_like(&mut self, like: Ty, inner: Ty) -> Ty {
        match self.tys.kind(like).clone() {
            TypeKind::Ptr { mutable, .. } => self.t_ptr(mutable, inner),
            TypeKind::Ref { mutable, .. } => self.t_ref(mutable, inner),
            _ => self.t_ref(true, inner),
        }
    }

    pub fn needs_drop(&mut self, t: Ty) -> bool {
        if t.is_none() {
            return false;
        }
        let w = self.g.world();
        crate::mono::needs_drop(&w, &mut self.tys, t, &[], &mut self.drop_memo)
    }

    /// Whether a by-value use of a place of type `t` copies it (else it moves the value out).
    pub fn is_copy(&mut self, t: Ty) -> bool {
        if t.is_none() {
            return true;
        }
        if let Some(&c) = self.copy_memo.get(&t) {
            return c;
        }
        let w = self.g.world();
        let c = w.is_copy(&mut self.tys, t, &[]);
        self.copy_memo.insert(t, c);
        c
    }

    /// With the borrow side table on: an event of `kind` on the place the thin pointer `p` of
    /// type `pt` names. Its row is on an instruction of its own, an identity cast of `p`.
    pub fn event(&mut self, kind: stave_ir::EventKind, p: Operand, pt: Ty) {
        if !self.g.borrows || !self.open() {
            return;
        }
        let thin = self
            .pointee(pt)
            .is_some_and(|(i, _, _)| !matches!(self.kind(i), TypeKind::Slice { .. } | TypeKind::Str));
        if !thin {
            return;
        }
        if let Operand::Value(value) = self.op1(Op::Cast(CastKind::Exact), pt, p) {
            self.f.events.push(stave_ir::EventMark { value, kind });
        }
    }

    /// [`FnCx::event`] on the slot of local `l`, if it has one.
    pub(crate) fn local_event(&mut self, kind: stave_ir::EventKind, l: usize) {
        if !self.g.borrows {
            return;
        }
        if let Some(p) = self.f.slot.get(l).copied().flatten() {
            let pt = self.slot_ptr_ty(l);
            self.event(kind, p, pt);
        }
    }

    /// The pointer type of local `l`'s slot: `&mut T`, or `&T` for a capture the body only
    /// reads.
    pub(crate) fn slot_ptr_ty(&mut self, l: usize) -> Ty {
        let shared = self.f.shared_captures.contains(&l);
        self.t_ref(!shared, self.locals[l].ty)
    }

    /// The locals of a scope end, last declared first (after their drops).
    pub fn end_locals(&mut self, ls: &[usize]) {
        if !self.g.borrows {
            return;
        }
        for &l in ls.iter().rev() {
            self.local_event(stave_ir::EventKind::End, l);
        }
    }

    pub fn adt_fields(&mut self, t: Ty) -> Option<Vec<Vec<Ty>>> {
        crate::mono::adt_fields(self.g.sigs, &mut self.tys, t)
    }

    /// (size, align) of a concrete type (equal to stave-ir's layout rules).
    pub fn layout(&mut self, t: Ty) -> Option<(u64, u64)> {
        crate::traits::layout_of(&mut self.tys, self.g.sigs, t)
    }

    pub fn ir(t: Ty) -> stave_ir::TypeId {
        stave_ir::TypeId(t.0)
    }

    // ---------- ids ----------

    pub fn req(&mut self, r: Req) -> FuncId {
        if self.f.pruned > 0 {
            return FuncId(0);
        }
        if let Some(&i) = self.req_map.get(&r) {
            return FuncId(i);
        }
        let i = self.reqs.len() as u32;
        self.reqs.push(r.clone());
        // Only start code's `cpu_init` intrinsic calls `runtime.cpu.init`: a program gets it
        // exactly when it can read the feature word.
        if let Req::Inst(k) = &r
            && Some(k.decl) == self.g.lang.cpu_features
            && let Some(init) = self.g.lang.cpu_init
        {
            self.req(Req::Inst(InstKey { decl: init, args: Vec::new() }));
        }
        self.req_map.insert(r, i);
        FuncId(i)
    }

    pub fn string(&mut self, bytes: &[u8]) -> StrId {
        if self.f.pruned > 0 {
            return StrId(0);
        }
        if let Some(&i) = self.str_map.get(bytes) {
            return StrId(i);
        }
        let i = self.strs.len() as u32;
        self.strs.push(bytes.to_vec());
        self.str_map.insert(bytes.to_vec(), i);
        StrId(i)
    }

    pub fn intrinsic(&mut self, name: &str) -> IntrinsicId {
        if self.f.pruned > 0 {
            return IntrinsicId(0);
        }
        if let Some(i) = self.intrs.iter().position(|n| n == name) {
            return IntrinsicId(i as u32);
        }
        self.intrs.push(name.to_string());
        IntrinsicId(self.intrs.len() as u32 - 1)
    }

    /// The site of token `tok` of the current item.
    pub fn site(&mut self, tok: u32) -> Site {
        if self.f.pruned > 0 || !self.has_body {
            return Site::NONE;
        }
        let icx = self.icx;
        let off = icx.tok_start(tok);
        if let Some(&i) = self.site_map.get(&off) {
            return Site(i);
        }
        let i = self.sites.len() as u32;
        self.sites.push((icx.fid(), off));
        self.site_map.insert(off, i);
        Site(i)
    }

    // ---------- emission ----------

    pub fn int(&mut self, v: i128) -> Operand {
        let o = self.f.b.int(v);
        if let Operand::Const(c) = o {
            let i = c.index();
            if self.f.kvals.len() <= i {
                self.f.kvals.resize(i + 1, None);
            }
            self.f.kvals[i] = Some(v);
        }
        o
    }

    /// The int value of a constant operand made by [`FnCx::int`].
    pub fn kval(&self, o: Operand) -> Option<i128> {
        match o {
            Operand::Const(c) => self.f.kvals.get(c.index()).copied().flatten(),
            _ => None,
        }
    }

    pub fn op1(&mut self, op: Op, t: Ty, a: Operand) -> Operand {
        Operand::Value(self.f.b.op(op, Self::ir(t), &[a]))
    }

    pub fn op2(&mut self, op: Op, t: Ty, a: Operand, b: Operand) -> Operand {
        Operand::Value(self.f.b.op(op, Self::ir(t), &[a, b]))
    }

    pub fn opn(&mut self, op: Op, t: Ty, args: &[Operand]) -> Operand {
        Operand::Value(self.f.b.op(op, Self::ir(t), args))
    }

    /// Emits a trapping instruction at the site of `tok`.
    pub fn trapping(&mut self, tok: u32, op: Op, t: Option<Ty>, args: &[Operand]) -> Option<Operand> {
        let s = self.site(tok);
        self.f.b.set_site(s);
        let r = self.f.b.inst(op, t.map(Self::ir), args);
        self.f.b.set_site(self.f.stmt_site);
        r.map(Operand::Value)
    }

    pub fn unit_val(&mut self) -> Operand {
        let u = self.t_unit();
        self.opn(Op::Make, u, &[])
    }

    pub fn open(&self) -> bool {
        self.f.b.is_open()
    }

    /// Ends the block after a trap the lowering knows runs (an index out of a constant length)
    /// and goes on in a block nothing reaches, which the post-pass deletes: the rest is lowered
    /// as after a run-time check that traps, so its drops are decided as the schedule has them
    /// and none runs. The borrow CFG does not know the trap; the lowering cuts nothing it has.
    pub fn after_trap(&mut self) {
        self.f.b.unreachable();
        let b = self.f.b.create_block();
        self.f.b.switch_to(b);
    }

    pub fn new_slot(&mut self, t: Ty) -> Operand {
        let p = self.t_ref(true, t);
        Operand::Value(self.f.b.slot(Self::ir(p)))
    }

    /// Converts a pointer value to pointer type `want` (thin: `cast`; fat: rebuilt).
    pub fn convert_ptr(&mut self, v: Operand, from: Ty, want: Ty) -> Operand {
        if from == want {
            return v;
        }
        let Some((inner, want_mut, want_raw)) = self.pointee(want) else { return v };
        // the element pointer is as mutable as the source: a `&mut` keeps a mutable rebuild valid
        let mutable = self.pointee(from).is_some_and(|(_, m, _)| m);
        let elem = match self.kind(inner) {
            TypeKind::Slice { elem, .. } => elem,
            TypeKind::Str => self.t_int(false, crate::types::IntBits::B8),
            _ => return self.op1(Op::Cast(CastKind::Exact), want, v),
        };
        let us = self.t_usize();
        let ep = self.t_ref(mutable, elem);
        let p = self.op1(Op::SlicePtr, ep, v);
        let p = if want_mut && !mutable && want_raw {
            let rp = self.t_ptr(true, elem);
            self.op1(Op::Cast(CastKind::Exact), rp, p)
        } else {
            p
        };
        let n = self.op1(Op::SliceLen, us, v);
        self.op2(Op::SliceMake, want, p, n)
    }

    // ---------- locals ----------

    pub fn local_of(&self, res: Res) -> Option<usize> {
        match res {
            Res::Local(b) | Res::SelfValue(b) => self.by_node.get(&b.node).copied(),
            _ => None,
        }
    }

    pub fn local_place(&mut self, l: usize) -> Place {
        let ty = self.locals[l].ty;
        let shared = self.guard.is_some() && self.f.scopes.last().is_some_and(|s| s.contains(&l));
        if let Some(t) = self.locals[l].temp {
            return match t.home {
                Home::Slot(p) | Home::Rest(p, _) => {
                    let pt = self.t_ref(true, ty);
                    Place { base: Base::Mem(p, pt), proj: Vec::new(), ty, root: Some(l), shared }
                }
                Home::Val(v) => Place { base: Base::Val(v, ty), proj: Vec::new(), ty, root: Some(l), shared },
            };
        }
        match self.f.slot.get(l).copied().flatten() {
            Some(p) => {
                let pt = self.slot_ptr_ty(l);
                Place { base: Base::Mem(p, pt), proj: Vec::new(), ty, root: Some(l), shared }
            }
            None => Place { base: Base::Local(l), proj: Vec::new(), ty, root: Some(l), shared },
        }
    }

    /// Declares local `l` with its initial value (moves it into the slot, if any).
    pub fn bind(&mut self, l: usize, v: Option<Operand>) {
        let slot = self.f.slot.get(l).copied().flatten();
        if let Some(p) = slot {
            self.local_event(stave_ir::EventKind::Begin, l);
            if let Some(v) = v {
                self.f.b.store(p, v);
            }
        } else {
            let v = match v {
                Some(v) => v,
                None => self.unit_val(),
            };
            if let Some(x) = self.f.env.vals.get_mut(l) {
                *x = Some(v);
            }
        }
        if self.locals[l].drop {
            self.set_flag(l, true);
            self.set_st(l, Init::Full);
        }
        // a scope lists the locals it drops and, with the borrow side table on, the ones whose
        // slot ends with it
        if (self.locals[l].drop || (self.g.borrows && slot.is_some()))
            && let Some(s) = self.f.scopes.last_mut()
        {
            s.push(l);
        }
    }

    // ---------- owners ----------

    /// Whether owner `l` holds its value.
    pub fn st(&self, l: usize) -> Init {
        self.f.env.st.get(l).copied().unwrap_or(Init::Gone)
    }

    pub fn set_st(&mut self, l: usize, s: Init) {
        if self.f.env.st.len() <= l {
            self.f.env.st.resize(l + 1, Init::Gone);
        }
        self.f.env.st[l] = s;
    }

    /// Sets the flag of owner `l`, if it has one.
    fn set_flag(&mut self, l: usize, on: bool) {
        let Some(p) = self.locals[l].flag else { return };
        if self.open() {
            let v = self.int(i128::from(on));
            self.f.b.store(p, v);
        }
    }

    /// Decides once per instance which tested drops of the schedule it keeps, and so which
    /// owners have a flag: those not in an arm the instance deletes
    /// ([`crate::constcond::DeadSites`], [`crate::drops::row_tok`]).
    pub fn instance_flags(&mut self) {
        let Some(s) = self.sched else { return };
        let icx = self.icx;
        let dead = match (self.tb, self.taken) {
            (Some(tb), Some(t)) => crate::constcond::DeadSites::of(&icx, tb, t),
            _ => None,
        };
        self.tested = s.instance(|p, o| {
            let t = crate::drops::row_tok(&icx, p, o);
            matches!((&dead, t), (Some(d), Some(t)) if d.holds_tok(t))
        });
    }

    /// Whether owner `o` has a flag: the instance's answer. A lowering without a schedule (of
    /// a program that was not borrow checked) gives every owner of a body one.
    fn has_flag(&self, o: Owner) -> bool {
        match self.sched {
            Some(_) => self.tested.flagged(o),
            None => self.has_body,
        }
    }

    /// Whether a temporary made here gets a flag: one made in an arm the instance deletes has
    /// none, as all of its drops are there (an `ensures` clause lowered at a `return` in the
    /// arm included).
    fn temp_flag(&self, o: Owner) -> bool {
        self.f.deleted == 0 && self.has_flag(o)
    }

    /// A flag: a `bool` slot at position `at` among the slots, cleared at entry.
    fn new_flag(&mut self, at: usize) -> Operand {
        let bt = self.t_bool();
        let p = self.t_ref(true, bt);
        let fs = Operand::Value(self.f.b.slot_at(Self::ir(p), at));
        let zero = self.int(0);
        self.f.b.entry_store(fs, zero);
        fs
    }

    /// The flags of the locals the fn being lowered owns (closure body `owner`, or the fn's
    /// own), in local order, directly after the locals' slots: the temporaries' flags follow,
    /// in the order the temporaries are made.
    pub fn make_flags(&mut self, owner: Option<u32>) {
        for l in 0..self.locals.len() {
            let li = &self.locals[l];
            if li.drop
                && li.temp.is_none()
                && self.owner(li.node) == owner
                && self.has_flag(Owner::Local(li.node))
            {
                let fs = self.new_flag(usize::MAX);
                self.locals[l].flag = Some(fs);
            }
        }
        self.f.flag_at = self.f.b.slot_count();
    }

    /// Owner `l` is moved out.
    pub fn mark_moved(&mut self, l: usize) {
        if let Some((st, moved)) = &mut self.guard
            && st.get(l).is_some_and(|s| *s != Init::Gone)
        {
            *moved = true;
        }
        self.set_st(l, Init::Gone);
        self.set_flag(l, false);
    }

    /// Whether place `p` is its owner as a whole, or an element of it (which stands for its
    /// whole array): the places a value with drop glue is moved out of.
    pub fn whole(p: &Place) -> bool {
        !matches!(p.proj.first(), Some(Proj::Field(..) | Proj::EnumField(..)))
    }

    /// A by-value read of place `p` moves the owner it is rooted at (droppable values only). A
    /// value moves whole: the checker rejects a move of a part (E0504).
    pub fn note_move(&mut self, p: &Place) {
        let Some(l) = p.root else { return };
        if !self.locals[l].drop || !self.needs_drop(p.ty) {
            return;
        }
        if !Self::whole(p) {
            self.fail_at(None, "a part of a value is moved out");
            return;
        }
        self.mark_moved(l);
    }

    /// A temporary that owns a value of droppable type `ty`: it ends with the innermost open
    /// statement, or with the innermost scope when `scoped`. `made`: the value in the drop
    /// schedule ([`crate::drops::Owner::Temp`]).
    pub fn new_temp(&mut self, ty: Ty, home: Home, scoped: bool, made: Made) -> usize {
        let ends = if scoped {
            Ends::Scope(self.f.scopes.len().saturating_sub(1))
        } else {
            Ends::Stmt(self.f.temps.len())
        };
        let stmt = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        let mut flag = None;
        if self.temp_flag(Owner::Temp(stmt, made)) {
            let fs = self.new_flag(self.f.flag_at);
            self.f.flag_at += 1;
            let one = self.int(1);
            self.f.b.store(fs, one);
            flag = Some(fs);
        }
        let l = self.locals.len();
        self.made_value(stmt, made, true);
        self.locals.push(LocalInfo {
            node: 0,
            ty,
            mem: true,
            drop: true,
            flag,
            temp: Some(Temp { home, ends, stmt, made }),
        });
        self.set_st(l, Init::Full);
        match ends {
            Ends::Scope(d) => {
                if let Some(s) = self.f.scopes.get_mut(d) {
                    s.push(l);
                }
            }
            Ends::Stmt(_) => {
                self.made_at();
                self.f.temps.push(l);
            }
        }
        l
    }

    /// A temporary of the innermost open statement is made: that must be the statement the
    /// table gives the node being lowered, the one whose end ends it.
    pub(crate) fn made_at(&mut self) {
        let open = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        if self.tb().stmt_ends.of(self.f.cur) != open {
            self.fail_at(None, "a temporary outside the statement that ends it");
        }
    }

    /// A temporary for rvalue `v` in a slot of its own: the place. `made`: as for
    /// [`FnCx::new_temp`].
    pub fn slot_temp(&mut self, v: Operand, t: Ty, made: Made) -> Place {
        let (s, st, l) = self.slot_temp_at(v, t, made);
        Place { base: Base::Mem(s, st), proj: Vec::new(), ty: t, root: Some(l), shared: false }
    }

    /// [`FnCx::slot_temp`] as the slot, its pointer type, and the owner.
    pub fn slot_temp_at(&mut self, v: Operand, t: Ty, made: Made) -> (Operand, Ty, usize) {
        let (s, st) = self.spill(v, t);
        let l = self.new_temp(t, Home::Slot(s), false, made);
        (s, st, l)
    }

    /// A temporary for rvalue `v`, read as the value it is: the place. With a flag the value
    /// lives in a slot, since its drop is then not dominated by `v`.
    pub fn value_temp(&mut self, v: Operand, t: Ty, scoped: bool, made: Made) -> Place {
        let stmt = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        if self.temp_flag(Owner::Temp(stmt, made)) {
            let (s, st) = self.spill(v, t);
            let l = self.new_temp(t, Home::Slot(s), scoped, made);
            return Place { base: Base::Mem(s, st), proj: Vec::new(), ty: t, root: Some(l), shared: false };
        }
        let l = self.new_temp(t, Home::Val(v), scoped, made);
        Place { base: Base::Val(v, t), proj: Vec::new(), ty: t, root: Some(l), shared: false }
    }

    /// Whether the innermost open statement already materialized a temporary under `made`.
    pub fn has_stmt_temp(&self, made: Made) -> bool {
        let stmt = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        let from = self.f.stmts.last().copied().unwrap_or(0);
        self.f.temps.get(from..).unwrap_or(&[]).iter().any(|&l| {
            self.locals.get(l).and_then(|x| x.temp).is_some_and(|t| t.stmt == stmt && t.made == made)
        })
    }

    /// A value the drop schedule may name as a temporary (`made`, of the innermost open
    /// statement) gets none here: its type has no drop glue in this instance, so its scheduled
    /// drops are decided ([`FnCx::check_asked`]).
    pub fn no_temp(&mut self, made: Made) {
        let stmt = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        self.made_value(stmt, made, false);
    }

    /// Records value `made` of statement `stmt` in the ledger ([`Ledger::made`]).
    fn made_value(&mut self, stmt: u32, made: Made, temp: bool) {
        if let Err(e) = self.ledger.made(stmt, made, temp) {
            self.fail_at(None, e);
        }
    }

    /// Forgets the temporaries at the end of the owner list that have ended: their numbers are
    /// used again, so the list stays as long as the owners alive at once.
    fn trim_temps(&mut self) {
        while self.locals.len() > self.f.own_temps
            && let Some(li) = self.locals.last()
        {
            let Some(t) = li.temp else { break };
            let l = self.locals.len() - 1;
            let alive = match t.ends {
                Ends::Stmt(i) => self.f.temps.get(i) == Some(&l),
                Ends::Scope(d) => self.f.scopes.get(d).is_some_and(|s| s.contains(&l)),
            };
            if alive {
                break;
            }
            self.locals.pop();
            if let Some(s) = self.f.env.st.get_mut(l) {
                *s = Init::Gone;
            }
        }
    }

    /// Whether a `?` is written in tokens `a..=b`.
    pub fn try_between(&self, a: u32, b: u32) -> bool {
        let i = self.try_toks.partition_point(|&t| t < a);
        self.try_toks.get(i).is_some_and(|&t| t <= b)
    }

    /// Whether one of the operands `rest` may leave the fn by `?`.
    pub fn try_in(&self, rest: &[u32]) -> bool {
        match (rest.first(), rest.last()) {
            (Some(&a), Some(&b)) if !self.try_toks.is_empty() => {
                self.try_between(self.icx.a(a), self.icx.end_tok(b))
            }
            _ => false,
        }
    }

    /// Operand value `v`, already evaluated, becomes a temporary until [`FnCx::release`]: a `?`
    /// in a later operand drops it. `made`: as for [`FnCx::new_temp`].
    pub fn hold(&mut self, v: Operand, t: Ty, held: &mut Vec<usize>, made: Made) {
        if !t.is_none() && self.needs_drop(t) {
            held.push(self.slot_temp_at(v, t, made).2);
        } else {
            self.no_temp(made);
        }
    }

    /// The held operands were consumed.
    pub fn release(&mut self, held: &[usize]) {
        for &l in held {
            self.mark_moved(l);
        }
    }

    // ---------- joins ----------

    /// SSA locals declared before construct `n` and assigned inside it (local order).
    pub fn assigned_in(&self, n: u32) -> Vec<usize> {
        if !self.has_body {
            return Vec::new();
        }
        let lo = self.icx.ast.descendants(n).start;
        let a = self.assigns.partition_point(|x| x.0 < lo);
        let b = self.assigns.partition_point(|x| x.0 < n);
        let mut out: Vec<usize> = Vec::new();
        for &(_, l) in &self.assigns[a..b] {
            let li = &self.locals[l];
            if li.node < lo && !li.mem && self.f.env.vals.get(l).is_some_and(|v| v.is_some()) {
                out.push(l);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|&l| l < self.locals.len());
        out
    }

    /// Creates a join block for construct `n` with leading params of types `prefix`.
    pub fn join(&mut self, n: u32, prefix: &[Ty]) -> usize {
        let locals = self.assigned_in(n);
        let block = self.f.b.create_block();
        let prefix: Vec<Value> = prefix.iter().map(|&t| self.f.b.add_param(block, Self::ir(t))).collect();
        let mut params = Vec::with_capacity(locals.len());
        for &l in &locals {
            let t = self.locals[l].ty;
            params.push(self.f.b.add_param(block, Self::ir(t)));
        }
        let outer = if self.has_body { self.icx.ast.descendants(n).start as usize } else { 0 };
        let (stmts, scopes) = (self.f.stmts.len(), self.f.scopes.len());
        self.f.joins.push(Join { block, prefix, locals, params, st: None, outer, stmts, scopes });
        self.f.joins.len() - 1
    }

    /// The branch args to join `j` from the current env (records the edge's moved states).
    pub fn edge(&mut self, j: usize, prefix: &[Operand]) -> Vec<Operand> {
        let mut args: Vec<Operand> = prefix.to_vec();
        let locals = self.f.joins[j].locals.clone();
        for &l in &locals {
            let v = match self.f.env.vals.get(l).copied().flatten() {
                Some(v) => v,
                None => {
                    let t = self.locals[l].ty;
                    self.dummy(t)
                }
            };
            args.push(v);
        }
        let st = self.edge_state(j);
        match self.f.joins[j].st.take() {
            None => self.f.joins[j].st = Some(st),
            Some(mut merged) => {
                self.merge_states(&mut merged, &st);
                self.f.joins[j].st = Some(merged);
            }
        }
        args
    }

    /// Merges the owner states `st` of one more edge into `merged`: an owner that holds its
    /// value on one edge may hold it after the join.
    pub fn merge_states(&mut self, merged: &mut Vec<Init>, st: &[Init]) {
        if merged.len() < st.len() {
            merged.resize(st.len(), Init::Gone);
        }
        for (l, b) in st.iter().enumerate() {
            if *b == Init::Full && l < self.locals.len() {
                merged[l] = Init::Full;
            }
        }
    }

    /// The owner states an edge to join `j` carries from here: those of the owners that outlive
    /// the construct (a local declared before it, a temporary of a statement or scope that was
    /// open when the join was made); every other owner has ended.
    fn edge_state(&self, j: usize) -> Vec<Init> {
        let jn = &self.f.joins[j];
        let stmt_temps = self.f.stmts.get(jn.stmts).copied().unwrap_or(self.f.temps.len());
        let mut st = Vec::with_capacity(self.locals.len());
        for (l, li) in self.locals.iter().enumerate() {
            let outlives = li.drop
                && match li.temp {
                    Some(_) if l < self.f.own_temps => false,
                    Some(t) => match t.ends {
                        Ends::Stmt(i) => i < stmt_temps,
                        Ends::Scope(d) => d < jn.scopes,
                    },
                    None => (li.node as usize) < jn.outer,
                };
            st.push(if outlives { self.st(l) } else { Init::Gone });
        }
        st
    }

    pub fn br_join(&mut self, j: usize, prefix: &[Operand]) {
        if !self.open() {
            return;
        }
        let args = self.edge(j, prefix);
        let b = self.f.joins[j].block;
        self.f.b.br(b, &args);
    }

    /// Continues in join `j`'s block with its params as the env.
    pub fn enter(&mut self, j: usize) {
        let jn = self.f.joins[j].clone();
        self.f.b.switch_to(jn.block);
        for (&l, &p) in jn.locals.iter().zip(&jn.params) {
            self.f.env.vals[l] = Some(Operand::Value(p));
        }
        if let Some(st) = jn.st {
            self.f.env.st = st;
        }
        let outer = jn.outer;
        for (l, li) in self.locals.iter().enumerate() {
            if (li.node as usize) >= outer
                && li.drop
                && li.temp.is_none()
                && let Some(s) = self.f.env.st.get_mut(l)
            {
                *s = Init::Gone;
            }
        }
    }

    /// A value of type `t` for a path where the local has none (dead or erroneous code).
    pub fn dummy(&mut self, t: Ty) -> Operand {
        match self.kind(t) {
            TypeKind::Int { .. } | TypeKind::Bool | TypeKind::Char => self.int(0),
            TypeKind::Float(crate::types::FloatBits::F32) => self.f.b.f32(0.0),
            TypeKind::Float(_) => self.f.b.f64(0.0),
            _ => {
                let pt = self.t_ptr(false, t);
                let z = self.int(0);
                let p = self.op1(Op::Cast(CastKind::Exact), pt, z);
                Operand::Value(self.f.b.load(Self::ir(t), p))
            }
        }
    }

    // ---------- places ----------

    /// `*v` for a pointer value of type `pt`, preserving whether the place came through a `&`.
    pub fn deref_from(&mut self, v: Operand, pt: Ty, was_shared: bool) -> Place {
        let (inner, shared) = match self.pointee(pt) {
            Some((inner, _, true)) => (inner, false),
            Some((inner, mutable, false)) => (inner, was_shared || !mutable),
            None => (TypeId::NONE, false),
        };
        Place { base: Base::Mem(v, pt), proj: Vec::new(), ty: inner, root: None, shared }
    }

    /// Copies an rvalue into a fresh slot, which owns nothing.
    pub fn spill(&mut self, v: Operand, t: Ty) -> (Operand, Ty) {
        let p = self.new_slot(t);
        let pt = self.t_ref(true, t);
        // each evaluation is a new temporary
        self.event(stave_ir::EventKind::Begin, p, pt);
        self.f.b.store(p, v);
        (p, pt)
    }

    /// Whether value bytes of `t` contain `std.cell.UnsafeCell` (interior mutability).
    pub(crate) fn has_cell(&mut self, t: Ty) -> bool {
        let uc = self.g.sigs.lang.unsafe_cell;
        if uc.is_none() || t.is_none() {
            return false;
        }
        let mut stack = vec![t];
        let mut seen = FxHashSet::default();
        while let Some(cur) = stack.pop() {
            if cur.is_none() || !seen.insert(cur) {
                continue;
            }
            match self.tys.kind(cur).clone() {
                TypeKind::Array { elem, .. } | TypeKind::Slice { elem, .. } => stack.push(elem),
                TypeKind::Tuple(ts) => stack.extend(ts.iter().copied()),
                TypeKind::Adt { def, .. } if def == uc => return true,
                TypeKind::Adt { .. } => {
                    if let Some(vs) = self.adt_fields(cur) {
                        stack.extend(vs.into_iter().flatten());
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// The address of a place, as pointer type `want` when given.
    pub fn addr(&mut self, p: &Place, want: Option<Ty>) -> Option<Operand> {
        self.addr_t(p, want).map(|a| a.0)
    }

    /// [`FnCx::addr`] with the pointer's type.
    pub fn addr_t(&mut self, p: &Place, want: Option<Ty>) -> Option<(Operand, Ty)> {
        self.addr_t_mode(p, want, false)
    }

    /// Like [`FnCx::addr_t`], forcing a mutable stack copy when `p` is rooted in `.rodata`.
    pub fn addr_t_mut(&mut self, p: &Place, want: Option<Ty>) -> Option<(Operand, Ty)> {
        self.addr_t_mode(p, want, true)
    }

    fn addr_t_mode(&mut self, p: &Place, want: Option<Ty>, force_mut: bool) -> Option<(Operand, Ty)> {
        let is_const = matches!(p.base, Base::ConstMem(..));
        let want_mut = want.is_some_and(|w| self.pointee(w).is_some_and(|x| x.1));
        let materialize = is_const && (force_mut || want_mut || (want.is_some() && self.has_cell(p.ty)));
        let (mut cur, mut cur_t) = match &p.base {
            Base::Mem(v, t) | Base::ConstMem(v, t) => (*v, *t),
            Base::Val(v, t) => {
                let (s, st) = self.spill(*v, *t);
                if self.g.borrows && !self.f.stmts.is_empty() {
                    self.made_at();
                    self.f.stmt_slots.push((s, st));
                }
                (s, st)
            }
            Base::Local(_) => {
                // every form that takes the address of a local gives it a slot in `setup`: a
                // copy here would be read and written in the local's stead
                self.fail_at(None, "the address of a local kept as an SSA value");
                return None;
            }
        };
        let n = p.proj.len();
        for (k, pr) in p.proj.iter().enumerate() {
            let last = k + 1 == n && !materialize;
            match pr {
                Proj::Field(i, ft) => {
                    let nt = match (last, want) {
                        (true, Some(w)) => w,
                        _ => self.ptr_like(cur_t, *ft),
                    };
                    let i = self.int(*i as i128);
                    cur = self.op2(Op::FieldAddr, nt, cur, i);
                    cur_t = nt;
                }
                Proj::EnumField(v, f, ft) => {
                    let nt = match (last, want) {
                        (true, Some(w)) => w,
                        _ => self.ptr_like(cur_t, *ft),
                    };
                    let (v, f) = (self.int(*v as i128), self.int(*f as i128));
                    cur = self.opn(Op::EnumFieldAddr, nt, &[cur, v, f]);
                    cur_t = nt;
                }
                Proj::Elem(idx, et, tok) => {
                    let base_t = self.pointee(cur_t).map_or(TypeId::NONE, |x| x.0);
                    let n = match self.kind(base_t) {
                        TypeKind::Array { len: ConstArg::Value(n), .. } => self.int(n as i128),
                        _ => {
                            let us = self.t_usize();
                            self.op1(Op::SliceLen, us, cur)
                        }
                    };
                    self.trapping(*tok, Op::BoundsCheck, None, &[*idx, n]);
                    let nt = match (last, want) {
                        (true, Some(w)) => w,
                        _ => self.ptr_like(cur_t, *et),
                    };
                    cur = self.op2(Op::ElemAddr, nt, cur, *idx);
                    cur_t = nt;
                }
            }
        }
        if materialize {
            if matches!(self.kind(p.ty), TypeKind::Slice { .. } | TypeKind::Str) {
                self.fail_at(None, "mutable address of an unsized place");
                return None;
            }
            let v = if self.is_unit(p.ty) {
                self.unit_val()
            } else {
                Operand::Value(self.f.b.load(Self::ir(p.ty), cur))
            };
            let (s, st) = self.spill(v, p.ty);
            if self.g.borrows && !self.f.stmts.is_empty() {
                self.made_at();
                self.f.stmt_slots.push((s, st));
            }
            cur = s;
            cur_t = st;
        }
        if let Some(w) = want
            && (n == 0 || materialize)
        {
            cur = self.convert_ptr(cur, cur_t, w);
            cur_t = w;
        }
        Some((cur, cur_t))
    }

    /// Reads a place by value (a move of its owner, when droppable).
    pub fn read(&mut self, p: &Place) -> Option<Operand> {
        let r = self.take(p);
        self.note_move(p);
        r
    }

    /// The value of a place that is moved out of it, without the move of its owner: a part a
    /// pattern binds by value (its owner is moved where the pattern is committed).
    pub fn take(&mut self, p: &Place) -> Option<Operand> {
        let sized = !matches!(self.tys.kind(p.ty), TypeKind::Slice { .. } | TypeKind::Str);
        if self.g.borrows
            && sized
            && !matches!(p.base, Base::Val(..) | Base::ConstMem(..))
            && !self.is_unit(p.ty)
            && !self.is_copy(p.ty)
        {
            match &p.base {
                // a move is an event on the bytes of its place: the local gets a slot
                Base::Local(l) => self.need_slot.push(self.locals[*l].node),
                _ => {
                    let (a, at) = self.addr_t(p, None)?;
                    let v = Operand::Value(self.f.b.load(Self::ir(p.ty), a));
                    match &mut self.f.held {
                        Some(h) => h.push((a, at)),
                        None => self.event(stave_ir::EventKind::Gone, a, at),
                    }
                    return Some(v);
                }
            }
        }
        self.peek(p)
    }

    /// Reads a place without moving out of it (discriminants, copies of borrowed values).
    pub fn peek(&mut self, p: &Place) -> Option<Operand> {
        if self.is_unit(p.ty) {
            return Some(self.unit_val());
        }
        match &p.base {
            Base::Local(l) => {
                let v = self.f.env.vals.get(*l).copied().flatten();
                let v = match v {
                    Some(v) => v,
                    None => {
                        let t = self.locals[*l].ty;
                        self.dummy(t)
                    }
                };
                self.read_proj(v, &p.proj)
            }
            Base::Val(v, _) => self.read_proj(*v, &p.proj),
            Base::Mem(..) | Base::ConstMem(..) => {
                if matches!(self.kind(p.ty), TypeKind::Slice { .. } | TypeKind::Str) {
                    self.fail_at(None, "read of an unsized place");
                    return None;
                }
                let a = self.addr(p, None)?;
                Some(Operand::Value(self.f.b.load(Self::ir(p.ty), a)))
            }
        }
    }

    fn read_proj(&mut self, mut v: Operand, proj: &[Proj]) -> Option<Operand> {
        for pr in proj {
            v = match pr {
                Proj::Field(i, t) => {
                    let i = self.int(*i as i128);
                    self.op2(Op::Get, *t, v, i)
                }
                Proj::Elem(idx, t, tok) => self.trapping(*tok, Op::Get, Some(*t), &[v, *idx])?,
                Proj::EnumField(var, f, t) => {
                    let (a, b) = (self.int(*var as i128), self.int(*f as i128));
                    self.opn(Op::EnumGet, *t, &[v, a, b])
                }
            };
        }
        Some(v)
    }

    /// Writes `v` into a place (no drop of the old value; see [`FnCx::assign`]).
    pub fn write(&mut self, p: &Place, v: Operand) {
        match &p.base {
            Base::Mem(..) => {
                if let Some(a) = self.addr(p, None) {
                    self.f.b.store(a, v);
                }
            }
            Base::Local(l) => {
                let l = *l;
                if p.proj.is_empty() {
                    self.f.env.vals[l] = Some(v);
                    return;
                }
                let Some(root) = self.f.env.vals.get(l).copied().flatten() else { return };
                // aggregates along the path
                let mut chain = vec![(root, self.locals[l].ty)];
                for pr in &p.proj[..p.proj.len() - 1] {
                    let (cur, _) = *chain.last().unwrap_or(&(root, TypeId::NONE));
                    let next = match pr {
                        Proj::Field(i, t) => {
                            let i = self.int(*i as i128);
                            (self.op2(Op::Get, *t, cur, i), *t)
                        }
                        Proj::Elem(idx, t, tok) => match self.trapping(*tok, Op::Get, Some(*t), &[cur, *idx])
                        {
                            Some(x) => (x, *t),
                            None => return,
                        },
                        Proj::EnumField(..) => {
                            self.fail_at(None, "assignment to an enum payload of an SSA value");
                            return;
                        }
                    };
                    chain.push(next);
                }
                let mut nv = v;
                for (pr, &(agg, at)) in p.proj.iter().zip(chain.iter()).rev() {
                    nv = match pr {
                        Proj::Field(i, _) => {
                            let i = self.int(*i as i128);
                            self.opn(Op::Set, at, &[agg, i, nv])
                        }
                        Proj::Elem(idx, _, tok) => {
                            match self.trapping(*tok, Op::Set, Some(at), &[agg, *idx, nv]) {
                                Some(x) => x,
                                None => return,
                            }
                        }
                        Proj::EnumField(..) => return,
                    };
                }
                self.f.env.vals[l] = Some(nv);
            }
            Base::Val(..) | Base::ConstMem(..) => {
                self.fail_at(None, "assignment to a temporary");
            }
        }
    }

    /// `place = v`: drops the old value of the place where it holds one, then writes it. An
    /// owner assigned as a whole holds its value afterwards.
    /// `at`: the node of the destination expression.
    pub fn assign(&mut self, p: &Place, v: Operand, at: u32) {
        let key = (Point::Assign(at), Owner::Old);
        self.ledger.decide(key.0, key.1);
        match p.root {
            // a captured place always holds a value: the closure's own owner states say
            // nothing about a local of the fn around
            Some(l) if self.f.captures.contains(&l) => {
                if self.needs_drop(p.ty) {
                    self.scheduled(key.0, key.1, p.ty);
                }
                self.drop_place(p);
                self.write(p, v);
            }
            Some(l) if self.locals[l].drop => {
                // the right side is read before the old value is dropped: an owner it moved out
                // holds no old value, and the checks must find it gone too
                if p.proj.is_empty()
                    && self.st(l) == Init::Gone
                    && self.needs_drop(p.ty)
                    && self.open()
                    && self.runs(l, key).0 == Runs::Always
                {
                    let (point, owner) = key;
                    let e = format!("an old value the code moved out is dropped: {owner:?} at {point:?}");
                    self.fail_at(None, e);
                    return;
                }
                self.drop_if_held(l, p, key);
                self.write(p, v);
                if p.proj.is_empty() {
                    self.set_st(l, Init::Full);
                    self.set_flag(l, true);
                }
            }
            // a part of a local without drop glue has none either
            Some(_) => {
                if self.needs_drop(p.ty) {
                    self.fail_at(None, "an overwritten value with drop glue in a local without");
                }
                self.write(p, v);
            }
            None => {
                if self.needs_drop(p.ty) {
                    self.scheduled(key.0, key.1, p.ty);
                }
                self.drop_place(p);
                self.write(p, v);
            }
        }
    }

    /// A drop of a value of type `t` is about to be emitted: the body's schedule
    /// ([`crate::drops`]) must have it, and no drop emitted before may have consumed its row.
    /// A drop it lacks is one no check has seen; a row two drops match is a drop no check has
    /// seen behind one it has.
    pub fn scheduled(&mut self, point: Point, owner: Owner, t: Ty) {
        self.f.ticket = true;
        if let Some(r) = &mut self.f.run {
            r.push(owner);
        }
        let Some(s) = self.sched else { return };
        let head = crate::drops::head(&self.tys, t);
        if let Err(e) = self.ledger.emit(s, point, owner, head) {
            let tok = self.has_body.then(|| self.icx.a(self.f.cur));
            self.fail_at(tok, e);
        }
    }

    /// The owners of one end (a scope, a statement) or exit are dropped from here to the
    /// matching [`FnCx::end_run`].
    fn begin_run(&mut self) {
        self.f.run = Some(Vec::new());
    }

    /// The drops emitted since [`FnCx::begin_run`] ran in this order: the schedule must have
    /// them in that order at the point, since the checks judge each drop by what is still
    /// alive when it runs.
    fn end_run(&mut self) {
        let Some(run) = self.f.run.take() else { return };
        if let Some(s) = self.sched
            && run.len() > 1
            && !s.in_order(self.f.point, &run)
        {
            let tok = self.has_body.then(|| self.icx.a(self.f.cur));
            let point = self.f.point;
            self.fail_at(tok, format!("drops in an order the schedule does not have: {run:?} at {point:?}"));
        }
    }

    /// Every drop the body's schedule has in code that can run must have been decided by the
    /// lowering where it lowered that point ([`Ledger::left_out`]): a scheduled drop it never
    /// considered is a value it leaks, or one the checks keep alive that the code never made.
    /// A local or a temporary whose type has no drop glue in this instance is none.
    pub fn check_asked(&mut self) {
        let Some(s) = self.sched else { return };
        if self.err.is_some() {
            return;
        }
        let icx = self.icx;
        let local_due = |n: u32| self.by_node.get(&n).is_none_or(|&l| self.locals[l].drop);
        if let Some((point, owner)) =
            self.ledger.left_out(s, None, |p, o| Self::row_tok(&icx, p, o), local_due)
        {
            self.fail_at(None, format!("a scheduled drop the lowering left out: {owner:?} at {point:?}"));
        }
    }

    /// A token of the source a scheduled drop belongs to: its exit, its pattern or assignment,
    /// its local's binding, its temporary's expression.
    fn row_tok(icx: &ItemCx<'_>, point: Point, owner: Owner) -> u32 {
        match (point, owner) {
            (Point::Return(t) | Point::Try(t) | Point::Jump(t), _) => t,
            (Point::Bind(n) | Point::Assign(n), _) | (Point::End, Owner::Local(n)) => icx.a(n),
            (Point::End, Owner::Temp(_, m)) => m.to,
            (Point::End, Owner::Part(_) | Owner::Old) => u32::MAX,
        }
    }

    /// The schedule key of owner `l` at the point being lowered.
    fn owner_key(&self, l: usize) -> (Point, Owner) {
        let owner = match self.locals[l].temp {
            Some(t) => Owner::Temp(t.stmt, t.made),
            None => Owner::Local(self.locals[l].node),
        };
        (self.f.point, owner)
    }

    /// Whether the drop of owner `l` at `key` runs: the drop schedule's answer, where a drop no
    /// path from the entry reaches runs never; with it, whether it is a tested drop in an arm
    /// the instance deletes ([`FnCx::instance_flags`]). Without a schedule: never where the
    /// owner's state says it holds no value, else behind its flag.
    fn runs(&self, l: usize, key: (Point, Owner)) -> (Runs, bool) {
        match self.sched {
            Some(s) => match s.runs(key.0, key.1).unwrap_or(Runs::Never) {
                Runs::Flag => (Runs::Flag, !self.tested.kept(key.0, key.1)),
                r => (r, false),
            },
            None if self.st(l) == Init::Gone => (Runs::Never, false),
            None => (Runs::Flag, false),
        }
    }

    /// Drops the value in place `p`, which is owner `l` or a part of it, as the drop schedule
    /// says ([`FnCx::runs`]): always, never, or where the owner's flag is set (blocks: the drop,
    /// then the code after it).
    fn drop_if_held(&mut self, l: usize, p: &Place, key: (Point, Owner)) {
        if !self.needs_drop(p.ty) || !self.open() {
            return;
        }
        let (runs, deleted) = self.runs(l, key);
        // the instance's answer and the arms the lowering lowers as deleted agree
        if deleted && self.f.deleted == 0 {
            let (point, owner) = key;
            self.fail_at(
                None,
                format!(
                    "a tested drop the instance deletes is lowered where it runs: {owner:?} at {point:?}"
                ),
            );
            return;
        }
        match runs {
            Runs::Never => {
                // the lowering's state follows the same moves: a value it may hold here is
                // one the checks find gone
                if self.st(l) == Init::Full {
                    let (point, owner) = key;
                    self.fail_at(
                        None,
                        format!("a value the checks find gone is held: {owner:?} at {point:?}"),
                    );
                }
            }
            Runs::Always => self.drop_held(l, p, key),
            Runs::Flag => {
                let Some(fs) = self.locals[l].flag else {
                    // nothing reaches a drop in a deleted arm: lowered untested
                    if self.f.deleted > 0 {
                        self.drop_held(l, p, key);
                        return;
                    }
                    let (point, owner) = key;
                    self.fail_at(
                        None,
                        format!("a tested drop of an owner without a flag: {owner:?} at {point:?}"),
                    );
                    return;
                };
                let bt = self.t_bool();
                let fv = Operand::Value(self.f.b.load(Self::ir(bt), fs));
                let yes = self.f.b.create_block();
                let cont = self.f.b.create_block();
                self.f.b.cbr(fv, yes, &[], cont, &[]);
                self.f.b.switch_to(yes);
                self.drop_held(l, p, key);
                if self.open() {
                    self.f.b.br(cont, &[]);
                }
                self.f.b.switch_to(cont);
            }
        }
    }

    /// Drops what owner `l` holds of its value in place `p`: all of it, or, of the array a `for`
    /// loop takes element by element, the elements the loop has not taken.
    fn drop_held(&mut self, l: usize, p: &Place, key: (Point, Owner)) {
        self.scheduled(key.0, key.1, p.ty);
        match self.locals[l].temp {
            Some(Temp { home: Home::Rest(s, taken), .. }) => self.drop_rest(s, taken, p.ty),
            _ => self.drop_place(p),
        }
    }

    /// Drops the elements of the array of type `t` in slot `s` from the index in slot `taken`
    /// on, in order.
    fn drop_rest(&mut self, s: Operand, taken: Operand, t: Ty) {
        let TypeKind::Array { elem, len } = self.kind(t) else {
            self.fail_at(None, "a `for` loop owns a value that is no array");
            return;
        };
        let us = self.t_usize();
        let bt = self.t_bool();
        let (head, hv) = self.f.b.create_block_with(&[Self::ir(us)]);
        let body = self.f.b.create_block();
        let exit = self.f.b.create_block();
        let first = Operand::Value(self.f.b.load(Self::ir(us), taken));
        self.f.b.br(head, &[first]);
        self.f.b.switch_to(head);
        let i = Operand::Value(hv[0]);
        let n = self.int(len.value().unwrap_or(0) as i128);
        let c = self.op2(Op::Lt, bt, i, n);
        self.f.b.cbr(c, body, &[], exit, &[]);
        self.f.b.switch_to(body);
        let ep = self.t_ref(true, elem);
        let a = self.op2(Op::ElemAddr, ep, s, i);
        self.drop_ptr(a, elem);
        let one = self.int(1);
        let next = self.op2(Op::AddWrap, us, i, one);
        self.f.b.br(head, &[next]);
        self.f.b.switch_to(exit);
    }

    // ---------- drops ----------

    /// Drops the value in a place (memory).
    pub fn drop_place(&mut self, p: &Place) {
        if !self.needs_drop(p.ty) {
            return;
        }
        let pt = self.t_ref(true, p.ty);
        let Some(a) = self.addr(p, Some(pt)) else { return };
        self.drop_ptr(a, p.ty);
    }

    /// `drop(*a)` for a `&mut T` pointer `a`. In a checked body every drop is asked of the
    /// schedule first ([`FnCx::scheduled`]).
    pub fn drop_ptr(&mut self, a: Operand, t: Ty) {
        if !self.needs_drop(t) {
            return;
        }
        if self.has_body && !std::mem::take(&mut self.f.ticket) {
            self.fail_at(None, "a drop emitted without asking the schedule");
        }
        let w = self.g.world();
        let direct = match crate::mono::drop_method(&w, &mut self.tys, t) {
            Some(k) => {
                let fields = self.adt_fields(t).unwrap_or_default();
                let mut any = false;
                for f in fields.into_iter().flatten() {
                    any |= self.needs_drop(f);
                }
                if any { None } else { Some(k) }
            }
            None => None,
        };
        let f = match direct {
            Some(k) => self.req(Req::Inst(k)),
            None => self.req(Req::Glue(t)),
        };
        self.f.last_site = None;
        // the glue runs on a `&mut` borrow of the place; then the value is gone from it
        let pt = self.t_ref(true, t);
        let arg = self.borrowed(a, pt);
        self.f.b.call(f, None, &[arg]);
        self.event(stave_ir::EventKind::Gone, a, pt);
    }

    /// Drops owner `l` where it ends, if it holds its value (its state is kept: the caller knows
    /// whether the owner is left on this path only).
    pub fn drop_owner(&mut self, l: usize) {
        if !self.locals[l].drop {
            return;
        }
        let key = self.owner_key(l);
        self.ledger.decide(key.0, key.1);
        if !self.open() {
            return;
        }
        if self.runs(l, key).0 == Runs::Never && self.st(l) == Init::Gone {
            return;
        }
        let p = match self.local_place(l) {
            // the value is dropped in memory
            Place { base: Base::Val(v, t), .. } => {
                let (s, st) = self.spill(v, t);
                Place { base: Base::Mem(s, st), proj: Vec::new(), ty: t, root: Some(l), shared: false }
            }
            p => p,
        };
        let key = self.owner_key(l);
        self.drop_if_held(l, &p, key);
        if let Some(Temp { home: Home::Slot(s) | Home::Rest(s, _), .. }) = self.locals[l].temp {
            // the slot of a temporary ends with it
            let pt = self.t_ref(true, self.locals[l].ty);
            self.event(stave_ir::EventKind::End, s, pt);
        }
        // a flag says "holds its value": a temporary's each time its statement runs
        self.set_flag(l, false);
    }

    /// Drops the droppable locals of scope `s` (a depth index) on a path that leaves it,
    /// keeping their states: first the chunk write-backs and the joins of the threads spawned
    /// in a `scope` block whose scope it is; `end`: then their slots end.
    fn exit_scope(&mut self, s: usize, end: bool) {
        let wbs: Vec<WriteBack> =
            self.f.write_backs.iter().rev().filter(|w| w.0 == s + 1).map(|w| w.1).collect();
        for w in wbs {
            self.write_back(w);
        }
        let hs: Vec<Operand> =
            self.f.scope_handles.iter().rev().filter(|h| h.0 == s + 1).map(|h| h.1).collect();
        for h in hs {
            self.scope_join(h);
        }
        let ls = self.f.scopes.get(s).cloned().unwrap_or_default();
        for &l in ls.iter().rev() {
            self.drop_owner(l);
        }
        if end {
            self.end_locals(&ls);
        }
    }

    pub fn push_scope(&mut self) {
        self.f.scopes.push(Vec::new());
    }

    /// Ends the innermost scope: drops its locals (if the block is still open).
    pub fn pop_scope(&mut self) {
        self.pop_scope_at(false);
    }

    /// [`FnCx::pop_scope`]; `frame_exit`: the fn returns next, which ends every slot of the
    /// frame, so the locals get no end of their own.
    pub fn pop_scope_at(&mut self, frame_exit: bool) {
        let d = self.f.scopes.len();
        while let Some(&(wd, w)) = self.f.write_backs.last()
            && wd == d
        {
            self.f.write_backs.pop();
            self.write_back(w);
        }
        while let Some(&(hd, h)) = self.f.scope_handles.last()
            && hd == d
        {
            self.f.scope_handles.pop();
            self.scope_join(h);
        }
        let Some(ls) = self.f.scopes.pop() else { return };
        self.begin_run();
        for &l in ls.iter().rev() {
            self.drop_owner(l);
            self.set_st(l, Init::Gone);
        }
        self.end_run();
        if !frame_exit {
            self.end_locals(&ls);
        }
        self.trim_temps();
    }

    /// Stores a `&mut` chunk binding's vector back to its slice (active lanes only when masked).
    pub fn write_back(&mut self, w: WriteBack) {
        if !self.open() {
            return;
        }
        let v = Operand::Value(self.f.b.load(Self::ir(w.vt), w.slot));
        match w.mask {
            Some(m) => self.vop(w.tok, stave_ir::VecOp::StoreMasked, None, &[w.s, w.i, v, m]),
            None => self.vop(w.tok, stave_ir::VecOp::Store, None, &[w.s, w.i, v]),
        };
    }

    /// `runtime.thread.scope_join(h)`: waits for the threads spawned into the `scope` handle `h`.
    pub fn scope_join(&mut self, h: Operand) {
        if !self.open() {
            return;
        }
        let Some(d) = self.g.prog.known.decl(stave_ir::Known::ScopeJoin) else {
            self.fail_at(None, "`runtime.thread.scope_join` not found");
            return;
        };
        let f = self.req(Req::Inst(InstKey { decl: d, args: Vec::new() }));
        self.f.last_site = None;
        self.f.b.call(f, None, &[h]);
    }

    /// Opens statement `b` (a node [`crate::temps`] names): the temporaries made from here on
    /// end at the matching [`FnCx::end_temps`].
    pub fn begin_temps(&mut self, b: u32) {
        if !self.tb().stmt_ends.is_stmt(b) {
            self.fail(b, "a statement the temporaries table does not name");
        }
        self.f.stmts.push(self.f.temps.len());
        self.f.slot_marks.push(self.f.stmt_slots.len());
        self.f.open.push(b);
        self.f.stmt_depth.push(self.f.scopes.len());
        let icx = self.icx;
        let local_due = |n: u32| self.by_node.get(&n).is_none_or(|&l| self.locals[l].drop);
        let tok = |p, o| Self::row_tok(&icx, p, o);
        if let Err(e) = self.ledger.open(self.sched, b, (icx.a(b), icx.end_tok(b)), tok, local_due) {
            self.fail_at(None, e);
        }
    }

    /// Ends the innermost open statement: drops its temporaries, last made first, then ends
    /// the slots of the rvalues it took the address of (every temporary ends with its
    /// statement, M14).
    pub fn end_temps(&mut self) {
        let Some(from) = self.f.stmts.pop() else { return };
        let ts: Vec<usize> = self.f.temps.get(from..).unwrap_or(&[]).to_vec();
        self.begin_run();
        for &l in ts.iter().rev() {
            self.drop_owner(l);
            self.set_st(l, Init::Gone);
        }
        self.end_run();
        self.f.temps.truncate(from);
        self.trim_temps();
        let at = self.f.slot_marks.pop().unwrap_or(0);
        self.end_slots(at, self.f.stmt_slots.len());
        self.f.stmt_slots.truncate(at);
        self.f.open.pop();
        self.f.stmt_depth.pop();
    }

    /// Drops, on a path that leaves it, the temporaries of open statement `i` (keeping them for
    /// the paths that stay), last made first; `end`: then ends the slots of the rvalues it took
    /// the address of.
    fn exit_stmt(&mut self, i: usize, end: bool) {
        let t0 = self.f.stmts[i];
        let s0 = self.f.slot_marks.get(i).copied().unwrap_or(self.f.stmt_slots.len());
        self.exit_temps((t0, s0), i + 1, end);
    }

    /// The temporaries from `temps[from.0]` and the slots from `stmt_slots[from.1]` up to where
    /// open statement `to` (none open: the last) begins: drops, last made first, then, `end`,
    /// the slot ends.
    fn exit_temps(&mut self, from: (usize, usize), to: usize, end: bool) {
        let t1 = self.f.stmts.get(to).copied().unwrap_or(self.f.temps.len());
        // the marks of open statements nest: one that does not names temporaries this exit
        // cannot know, and an exit that dropped none of them would be code no check has seen
        let Some(ts) = self.f.temps.get(from.0..t1) else {
            self.fail_at(None, "an exit's temporaries outside the marks of its statements");
            return;
        };
        let ts = ts.to_vec();
        for &l in ts.iter().rev() {
            self.drop_owner(l);
        }
        if end {
            let s1 = self.f.slot_marks.get(to).copied().unwrap_or(self.f.stmt_slots.len());
            self.end_slots(from.1, s1);
        }
    }

    /// The drops of exit `point`, which leaves the open statements from index `stmts` on, the
    /// scopes `scopes..`, and the temporaries and slots above `marks` (lengths of `temps` and
    /// `stmt_slots`; a frame exit: 0), in the order [`crate::drops::exit_order`] gives, with the
    /// ends it says run there.
    pub fn exit_drops(&mut self, point: Point, stmts: usize, scopes: usize, marks: (usize, usize)) {
        let outer = std::mem::replace(&mut self.f.point, point);
        self.begin_run();
        let frame = !matches!(point, Point::Jump(_));
        let order = crate::drops::exit_order(&self.f.stmt_depth, stmts, scopes, self.f.scopes.len(), frame);
        for (step, end) in order {
            match step {
                crate::drops::Leave::Stmt(i) => self.exit_stmt(i, end),
                crate::drops::Leave::Scope(s) => self.exit_scope(s, end),
                crate::drops::Leave::Outside => self.exit_temps(marks, stmts, end),
            }
        }
        self.end_run();
        self.f.point = outer;
    }

    /// The statements opened inside the scopes `scope..`: those from this index on.
    pub fn stmts_inside(&self, scope: usize) -> usize {
        self.f.stmt_depth.partition_point(|&d| d <= scope)
    }

    /// The end of the rvalue slots `stmt_slots[at..to]`, last taken first.
    fn end_slots(&mut self, at: usize, to: usize) {
        let Some(ss) = self.f.stmt_slots.get(at..to) else {
            self.fail_at(None, "rvalue slots outside the marks of their statements");
            return;
        };
        let ss = ss.to_vec();
        for &(s, st) in ss.iter().rev() {
            self.event(stave_ir::EventKind::End, s, st);
        }
    }

    // ---------- calls ----------

    /// Signature of an instance (params, ret), substituted.
    pub fn inst_sig(&mut self, k: &InstKey) -> Option<(Vec<Ty>, Ty)> {
        let sig = self.g.sigs.fn_sig(k.decl)?;
        let mut ps = Vec::with_capacity(sig.params.len());
        for &p in &sig.params {
            ps.push(self.tys.subst(p, &k.args, None));
        }
        let r = self.tys.subst(sig.ret, &k.args, None);
        Some((ps, r))
    }

    /// Emits a direct call of instance `k` (with a user-site store first when a user fn calls
    /// into a built-in package). Returns the result.
    pub fn call_inst(&mut self, k: InstKey, args: &[Operand], tok: u32) -> E {
        let (_, ret) = match self.inst_sig(&k) {
            Some(s) => s,
            None => return self.fail_at(Some(tok), "call of a fn without a signature"),
        };
        let builtin = self.g.builtin_decl(k.decl);
        let requires = self.g.reaches_requires(k.decl);
        if self.user && (builtin || requires) {
            self.user_site(tok);
        } else {
            self.f.last_site = None;
        }
        let f = self.req(Req::Inst(k));
        let r = self.emit_call(f, args, ret, tok);
        if requires && !builtin {
            // user code ran: it may have stored other sites
            self.f.last_site = None;
        }
        r
    }

    pub fn user_site(&mut self, tok: u32) {
        if self.hold_site {
            return;
        }
        let Some(sus) = self.g.lang.set_user_site else { return };
        let s = self.site(tok);
        let here = self.f.b.current().map(|b| (b, s.0));
        if here.is_some() && self.f.last_site == here {
            return;
        }
        self.f.last_site = here;
        self.call_runtime(sus, &[], Some(s), Some(tok));
    }

    /// In a user fn, a call of error-trace hook `hook` (`runtime.errtrace.push` / `restart`) with
    /// the site of token `tok`. Like the user-site store it is no call-graph edge, so it adds no
    /// effect; the callee neither traps nor stores a user site.
    pub fn errtrace_hook(&mut self, hook: Option<DeclId>, tok: u32) {
        let Some(d) = hook else { return };
        if !self.user || !self.open() {
            return;
        }
        let s = self.site(tok);
        self.call_runtime(d, &[], Some(s), Some(tok));
    }

    /// A call of `d`, a non-generic runtime fn without a result that lowering inserts, with
    /// `args` and, when it is given a position to report, the site `row`. The row is an int
    /// constant at the param that [`stave_ir::known::site_param`] names for `d`'s known item,
    /// where later stages look for it; a caller and that table disagreeing on the row is an
    /// internal error (at `tok`).
    pub fn call_runtime(&mut self, d: DeclId, args: &[Operand], row: Option<Site>, tok: Option<u32>) {
        if self.f.pruned > 0 {
            return;
        }
        let row = row.map(|s| {
            let c = self.f.b.int(s.0 as i128);
            if let Operand::Const(ci) = c {
                self.f.site_consts.push(ci);
            }
            c
        });
        let param = self.g.prog.known.of(d).and_then(stave_ir::known::site_param);
        let Some(all) = place_site(args, row, param) else {
            self.fail_at(tok, "a runtime call and the known-item table disagree on its site row");
            return;
        };
        let f = self.req(Req::Inst(InstKey { decl: d, args: Vec::new() }));
        self.f.b.call(f, None, &all);
    }

    pub fn emit_call(&mut self, f: FuncId, args: &[Operand], ret: Ty, tok: u32) -> E {
        let rt = self.ret_of(ret);
        let s = self.site(tok);
        self.f.b.set_site(s);
        let r = self.f.b.call(f, rt.map(Self::ir), args);
        self.f.b.set_site(self.f.stmt_site);
        self.call_result(r, ret)
    }

    pub fn call_result(&mut self, r: Option<Value>, ret: Ty) -> E {
        if self.is_never(ret) {
            self.f.b.unreachable();
            return E::Never;
        }
        match r {
            Some(v) => E::V(Operand::Value(v), ret),
            None => E::Unit,
        }
    }

    /// Resolves a method reference with flat args to a callable.
    pub fn resolve_method(&mut self, m: &MethodRef, args: &[GArg]) -> Option<Resolved> {
        let args: Vec<GArg> = args.iter().map(|a| self.sub_garg(*a)).collect();
        match m {
            MethodRef::Impl { method, .. } => Some(Resolved::Inst(InstKey { decl: *method, args })),
            MethodRef::Bound { method, trait_args, self_ty } => {
                let st = self.sub(*self_ty);
                let np = self.g.sigs.fn_sig(*method).map_or(0, |s| s.n_parent as usize);
                let ta: Vec<GArg> = trait_args.iter().map(|a| self.sub_garg(*a)).collect();
                let own: Vec<GArg> = args.get(np..).unwrap_or(&[]).to_vec();
                let w = self.g.world();
                crate::mono::resolve_trait_method(&w, &mut self.tys, *method, st, &ta, &own)
            }
            MethodRef::Builtin(_) => None,
        }
    }

    pub fn sub_garg(&mut self, a: GArg) -> GArg {
        match a {
            GArg::Type(t) => GArg::Type(self.sub(t)),
            GArg::Const(ConstArg::Param(i)) => match self.args.get(i as usize) {
                Some(GArg::Const(c)) => GArg::Const(*c),
                _ => a,
            },
            c => c,
        }
    }

    /// Evaluates `if [unsafe(...)] link_dynamic() != 0` / `== 0` (optionally prefixed with `!`)
    /// using the pass's `link_dyn` mode. Returns `None` for any other condition shape.
    pub fn link_dyn_cond(&self, n: u32) -> Option<bool> {
        let kids = self.kids(n);
        let &c0 = kids.first()?;
        let icx = self.icx;
        let mut c = c0;
        let mut neg = false;
        for _ in 0..=crate::typeck::MAX_DEPTH {
            if self.nkind(c) == Some(NodeKind::Unary) && icx.is(icx.a(c), Term::Bang) {
                c = icx.last_child(c)?;
                neg = !neg;
            } else {
                break;
            }
        }
        if self.nkind(c) != Some(NodeKind::CmpExpr) {
            return None;
        }
        let ckids = self.kids(c);
        let (&lhs, &opn, &rhs) = (ckids.first()?, ckids.get(1)?, ckids.get(2)?);
        let op = icx.tk(icx.a(opn));
        let eq = if op == Term::EqEq as u8 {
            true
        } else if op == Term::BangEq as u8 {
            false
        } else {
            return None;
        };
        let is_zero = |e: u32| {
            self.nkind(e) == Some(NodeKind::Primary)
                && icx.a(e) == icx.end_tok(e)
                && icx.is(icx.a(e), Term::IntLit)
                && matches!(crate::literals::parse_int(icx.tok_str(icx.a(e))), Some((0, _)))
        };
        let is_link_dyn = |mut e: u32| -> bool {
            for _ in 0..=crate::typeck::MAX_DEPTH {
                if self.nkind(e) == Some(NodeKind::Unary) && icx.is(icx.a(e), Term::KwUnsafe) {
                    let Some(inner) = icx.last_child(e) else { return false };
                    e = inner;
                } else {
                    break;
                }
            }
            if !matches!(self.nkind(e), Some(NodeKind::Primary | NodeKind::Postfix)) {
                return false;
            }
            let a = icx.a(e);
            let end = icx.end_tok(e);
            let Some(paren) = end.checked_sub(1) else { return false };
            if !icx.is(a, Term::Ident) || !icx.is(paren, Term::LParen) || icx.close(paren) != end {
                return false;
            }
            let Some(Target::Intrinsic { decl }) = self.target(paren) else { return false };
            self.g.prog.decl(*decl).is_some_and(|d| self.g.prog.strings.get(d.name) == "link_dynamic")
        };
        if !((is_link_dyn(lhs) && is_zero(rhs)) || (is_zero(lhs) && is_link_dyn(rhs))) {
            return None;
        }
        let raw = if eq { !self.g.link_dyn } else { self.g.link_dyn };
        Some(raw ^ neg)
    }

    /// The target recorded at token `t`.
    pub fn target(&self, t: u32) -> Option<&'a Target> {
        self.tb().target(t)
    }

    pub fn decl_kind(&self, d: DeclId) -> Option<DeclKind> {
        self.g.prog.decl(d).map(|x| x.kind)
    }

    pub fn kids(&self, n: u32) -> crate::itemcx::Kids {
        self.icx().kids_vec(n)
    }

    pub fn nkind(&self, n: u32) -> Option<NodeKind> {
        self.icx().kind(n)
    }
}

impl FnState {
    pub fn new(params: &[Ty], ret: Ty) -> FnState {
        let ps: Vec<stave_ir::TypeId> = params.iter().map(|&t| FnCx::ir(t)).collect();
        FnState {
            b: FuncBuilder::new(&ps),
            slot: Vec::new(),
            env: Env::default(),
            scopes: Vec::new(),
            loops: Vec::new(),
            joins: Vec::new(),
            temps: Vec::new(),
            stmts: Vec::new(),
            open: Vec::new(),
            cur: crate::temps::NONE,
            stmt_depth: Vec::new(),
            own_temps: 0,
            flag_at: 0,
            deleted: 0,
            pruned: 0,
            ret,
            site_consts: Vec::new(),
            kvals: Vec::new(),
            last_site: None,
            scope_handles: Vec::new(),
            fill_into: None,
            write_backs: Vec::new(),
            borrows: Vec::new(),
            events: Vec::new(),
            held: None,
            stmt_slots: Vec::new(),
            slot_marks: Vec::new(),
            stmt_site: Site::NONE,
            point: Point::End,
            ticket: false,
            run: None,
            captures: Vec::new(),
            shared_captures: Vec::new(),
            ensures_end: None,
        }
    }
}

/// `args` with `row` inserted as param `param`. `None` unless there is both a row and a param
/// for it or neither, and the param is an index of the resulting list.
fn place_site(args: &[Operand], row: Option<Operand>, param: Option<usize>) -> Option<Vec<Operand>> {
    let mut all = args.to_vec();
    match (row, param) {
        (None, None) => {}
        (Some(row), Some(p)) if p <= all.len() => all.insert(p, row),
        _ => return None,
    }
    Some(all)
}

fn empty_body() -> &'static TypedBody {
    static B: std::sync::OnceLock<TypedBody> = std::sync::OnceLock::new();
    B.get_or_init(|| TypedBody {
        decl: DeclId::NONE,
        item: crate::ids::ItemId::NONE,
        node: 0,
        lo: 0,
        node_types: Vec::new(),
        locals: Vec::new(),
        targets: Vec::new(),
        callees: Vec::new(),
        tries: Vec::new(),
        coercions: Vec::new(),
        sites: Vec::new(),
        implicit: Vec::new(),
        for_kinds: Vec::new(),
        chunk_loops: Vec::new(),
        loop_rows: Vec::new(),
        const_ifs: Vec::new(),
        moves: Vec::new(),
        drops: Vec::new(),
        denied: Vec::new(),
        valued: Vec::new(),
        fn_items: Vec::new(),
        fn_item_tys: Vec::new(),
        has_error: true,
        emulated: Vec::new(),
        contracts: None,
        test_domain: None,
        stmt_ends: crate::temps::StmtEnds::default(),
        internal: Vec::new(),
        held: Vec::new(),
        temps: Vec::new(),
        envs: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_site_row_goes_where_the_param_says_or_nowhere() {
        let [a, b, row] = [1, 2, 3].map(|i| Operand::Func(FuncId(i)));
        let at = |p| place_site(&[a, b], Some(row), Some(p));
        assert_eq!(at(0), Some(vec![row, a, b]));
        assert_eq!(at(1), Some(vec![a, row, b]));
        assert_eq!(at(2), Some(vec![a, b, row]));
        assert_eq!(place_site(&[a, b], None, None), Some(vec![a, b]));
        // past the list, a row without a param, a param without its row
        assert_eq!(at(3), None);
        assert_eq!(place_site(&[a, b], Some(row), None), None);
        assert_eq!(place_site(&[a, b], None, Some(0)), None);
    }
}

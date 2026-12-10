//! The borrow CFG: a MIR-like body per fn, built from the typed AST (not from stave-ir,
//! which is post-mono SSA).
//!
//! Places are `local.(field|deref|index)*` ([`Place`]). Every statement is one of: an assignment
//! of an rvalue to a place (a `&`/`&mut` rvalue creates a loan, [`Rvalue::Ref`]), the activation
//! of a two-phase loan ([`StmtKind::Activate`]), an explicit read (a pattern test, an f-string
//! hole, an index operand, a condition: `Builder::read_here`), an implicit drop, a storage-dead,
//! or a return. Operands are copies or moves of places, or constants (string literals have the
//! static origin: no origins at all).
//! Accesses (read, write, move, drop, storage-dead) follow from the statement shapes
//! ([`crate::check`]).
//!
//! The CFG shape follows the syntax nesting (Stave has no goto): `if`, `while`, `loop`, `for`,
//! `match`, `&&`/`||`, value `if`, `?`, `break`/`continue`/`return`, and calls to `-> never`
//! fns. Evaluation order is the lowering's (stave-sema `lower_*`): left to right, the receiver
//! first, a call's arguments before the call; an operand takes its value when it is evaluated,
//! before the operands after it: a by-value one moves its place there, a Copy one is read there
//! (`Builder::hold`). A place reads the pointers and Soa headers on its path where it is
//! evaluated, so its later operands (an index, a range, its assignment's right side) run under a
//! hold of them (`Builder::hold_resolved`). Every temporary ends with its statement, after the
//! drops of the ones with drop glue (`Builder::end_stmt_temps`), as lowered.
//!
//! **Drops.** Every drop statement is made by `Builder::drop_at`, with its row in the body's drop
//! schedule ([`Body::schedule`], [`stave_sema::drops`]): what the checks read as dropped is what
//! the schedule lists, and the lowering fails on a drop the schedule lacks. A value with drop
//! glue is an owner from the statement that makes it to the statement that moves it out: a
//! local on its scope's list, a temporary on its statement's (`Builder::push` takes it off only
//! when a statement that moves it is added), and each end or exit drops what is on the lists.
//! Whether such a drop runs is decided once, by the init dataflow over the finished CFG
//! (`decide_drops`), and stored in the schedule for the lowering to read. Besides the
//! owners' ends there are the drops of the parts a moving pattern ignores (at its binding
//! point), of the value an assignment overwrites (before the write), and of the operand a
//! `select` does not pick (a temporary of its own).
//!
//! Closures and `spawn` blocks are built as nested bodies ([`Body::nested`]) whose captured
//! locals are params; the closure value (or the `scope`'s join local, which accumulates every
//! spawn's loans and is read wherever the scope is left, and used on every path that stops or
//! loops for ever inside it) holds one loan per captured local, created at the closure's `fn` /
//! `spawn` token; a closure value with captures also borrows its environment ([`Local::env`]).
//! The capture list and modes are stave-sema's capture analysis (`stave_sema::closures`: by
//! reference only; `&` only when every use is a proven read, else `&mut`), the same modes the
//! thread rules read. A capture held by `&` that the nested body writes, mutably borrows, or
//! activates, or a captured local the analysis does not list, fails the body as unsupported: the
//! two must agree.
//! The closure value's origin set is the union of its capture loans, so the loans live while the
//! value (or a result of a call through it, which takes the callee's origins too) lives. Every
//! call of the value uses the same loans, so a closure's result may borrow only the captures held
//! by `&` (E0512 otherwise: [`Local::capture_mut`]). Captures are references: moving a non-Copy
//! capture out of the body is E0504.

use rustc_hash::{FxHashMap, FxHashSet};
use stave_diag::Span;
use stave_sema::drops::{Leave, Made, Owner, Point, Row, Runs, Schedule};
use stave_sema::itemcx::{EndMemo, ItemCx};
use stave_sema::loops::ForKind;
use stave_sema::patterns::{PatTarget, pat_target};
use stave_sema::traits::{Adjust, FlatWitness, World};
use stave_sema::types::{GArg, Interner, TypeId, TypeKind};
use stave_sema::{BindingRef, Coercion, DeclKind, Res, Target, TypedBody};
use stave_syntax::{NodeKind, Term};

use crate::bits::Bits;
use crate::ty::{DerefKind, Flows, Tys, call_flows, fn_value_flows};

pub type LocalId = u32;
pub type BlockId = u32;
pub type LoanId = u32;

/// Nesting limit of the builder's recursion: the type checker's (a deeper body is E0005 and is
/// skipped for its type error).
pub const MAX_DEPTH: u32 = stave_sema::typeck::MAX_DEPTH;

/// The tokens of an expression that only reads ([`Builder::may_write`]). `,` and `;` occur there
/// only in array literals and generic arguments; `(` and `{` are not here.
const READ_ONLY_TOKENS: &[Term] = &[
    Term::Ident,
    Term::KwSelf,
    Term::KwSelfType,
    Term::IntLit,
    Term::FloatLit,
    Term::CharLit,
    Term::StrLit,
    Term::KwTrue,
    Term::KwFalse,
    Term::Dot,
    Term::ColonColon,
    Term::LBracket,
    Term::RBracket,
    Term::Comma,
    Term::Semi,
    Term::DotDot,
    Term::DotDotEq,
    Term::Amp,
    Term::AmpAmp,
    Term::PipePipe,
    Term::Bang,
    Term::Tilde,
    Term::Star,
    Term::StarPercent,
    Term::StarPipe,
    Term::Plus,
    Term::PlusPercent,
    Term::PlusPipe,
    Term::Minus,
    Term::MinusPercent,
    Term::MinusPipe,
    Term::Slash,
    Term::Percent,
    Term::Caret,
    Term::Pipe,
    Term::LtLt,
    Term::LtLtPercent,
    Term::GtGt,
    Term::EqEq,
    Term::BangEq,
    Term::Lt,
    Term::LtEq,
    Term::Gt,
    Term::GtEq,
    Term::KwAs,
    Term::AsPercent,
    Term::AsPipe,
    Term::AsTilde,
    Term::AsQuestion,
];

/// One projection step of a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Proj {
    Deref(DerefKind),
    /// Struct or tuple field.
    Field(u32),
    /// Field `.1` of variant `.0`.
    EnumField(u32, u32),
    /// Any element of an array or slice.
    Index,
    /// Column `.0` of a `std.soa.Soa<T>` (field `.0` of T): disjoint from the other columns,
    /// inside the whole value (so a `&mut self` method call conflicts with it).
    Column(u32),
    /// The elements of a `std.vec.Vec<T>`, a `[T]`: inside the whole value (a `&mut` use, move,
    /// drop, or assignment of the Vec conflicts with it), in storage the Vec's `ptr` and `len`
    /// name. Followed by [`Proj::Index`], or borrowed whole by a `for` loop over the Vec.
    Elems,
}

/// `local.(field|deref|index)*` with the type of the whole place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub local: LocalId,
    pub proj: Vec<Proj>,
    pub ty: TypeId,
}

impl Place {
    pub fn local(local: LocalId, ty: TypeId) -> Place {
        Place { local, proj: Vec::new(), ty }
    }

    pub fn derefs(&self) -> usize {
        self.proj.iter().filter(|p| matches!(p, Proj::Deref(_))).count()
    }

    pub fn has_deref(&self) -> bool {
        self.proj.iter().any(|p| matches!(p, Proj::Deref(_)))
    }

    fn with(&self, p: Proj, ty: TypeId) -> Place {
        let mut q = self.clone();
        q.proj.push(p);
        q.ty = ty;
        q
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpKind {
    Copy,
    Move,
    Const,
}

/// A use of a place's value (or a constant).
#[derive(Clone, Debug)]
pub struct Operand {
    pub kind: OpKind,
    /// Meaningless for `Const`.
    pub place: Place,
    pub span: Span,
    /// The AST node (borrow dump `N`).
    pub node: u32,
    /// The move site (`Move` only), index into [`Body::move_sites`].
    pub site: u32,
}

/// One entry of a parameter's `from` clause: a value with the origins of param (at a call:
/// argument) `source` (`copy`: with the origins of the view it points to) may be stored into
/// what `target` points to, or into a view object reached from there through `&mut` pointers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store {
    pub target: u32,
    pub source: u32,
    pub copy: bool,
    /// At a call: whether the target argument points to a ref-like type at this instance. If
    /// not, nothing is stored into what it points to, but the callee, checked with the type as
    /// a view, may still have stored through its other sources.
    pub into_view: bool,
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    Use(Operand),
    /// `&place` / `&mut place`: creates `loan`.
    Ref {
        place: Place,
        mutable: bool,
        loan: LoanId,
    },
    /// Struct, tuple, array, variant, closure values: the union of the operands' origins.
    Agg(Vec<Operand>),
    Call {
        args: Vec<Operand>,
        flows: Flows,
        /// What the callee may store through its arguments: the entries of its parameters'
        /// `from` clauses whose source argument is ref-like (a call through a fn value, a
        /// built-in, an operator: none).
        stores: Vec<Store>,
        /// The token typeck keys the call by (the call graph's call token): a call's `(`, a
        /// method's name, a user operator, the `for` token of a `next` call.
        tok: u32,
    },
    /// Operators, casts, comparisons, built-ins with a non-ref result: no origins.
    Pure(Vec<Operand>),
}

impl Rvalue {
    /// A call that stores nothing through its arguments.
    fn call(args: Vec<Operand>, flows: Flows, tok: u32) -> Rvalue {
        Rvalue::Call { args, flows, stores: Vec::new(), tok }
    }
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    /// `init`: a fresh binding or temporary (no E0503, no drop of an old value).
    Assign {
        dest: Place,
        rv: Rvalue,
        init: bool,
    },
    /// A two-phase loan becomes active (the call it was made for starts).
    Activate {
        local: LocalId,
        reserved: LoanId,
        active: LoanId,
    },
    Read(Operand),
    /// Reads the prefixes evaluated to find an otherwise unconsumed place (`resolving = true`).
    ReadPrefix(Operand),
    Drop(Place),
    StorageDead(LocalId),
    Return(Operand),
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
    pub node: u32,
}

#[derive(Clone, Debug)]
pub enum Terminator {
    Goto(BlockId),
    Branch(Vec<BlockId>),
    Return,
    Unreachable,
}

impl Terminator {
    pub fn succs(&self) -> &[BlockId] {
        match self {
            Terminator::Goto(b) => std::slice::from_ref(b),
            Terminator::Branch(v) => v,
            Terminator::Return | Terminator::Unreachable => &[],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub term: Terminator,
}

#[derive(Clone, Debug)]
pub struct Loan {
    pub place: Place,
    pub mutable: bool,
    /// The creation (`&` expression, auto-referenced receiver, closure, spawn).
    pub span: Span,
    pub node: u32,
    /// A two-phase reservation (acts as `&` until its activation loan takes over).
    pub reserved: bool,
    /// A capture loan of a closure or spawn (mutability is checked inside the nested body).
    pub capture: bool,
    /// The reborrow of a temporary that holds exactly this loan (`f(&mut x)`: the argument is
    /// `&mut *t` with `t = &mut x`): the same pointer, to the whole of that loan's place.
    pub whole: Option<LoanId>,
    /// The reborrow a `&mut` place cast to `*mut` stands for.
    pub cast: bool,
    /// The hold of a prefix a place's evaluation read to find its target
    /// ([`Builder::resolved_prefixes`]): a `&` loan that only an access of the prefix's own
    /// bytes meets (not one behind its dereferences and columns, [`crate::check::behind`]).
    pub resolved: bool,
}

#[derive(Clone, Debug)]
pub struct Local {
    pub ty: TypeId,
    pub mutable: bool,
    /// The binding (or the temporary's expression) span.
    pub span: Span,
    /// Place-text name; empty: the source text of `span` (the identifier, or a temporary's
    /// expression), taken when reported.
    pub name: String,
    /// The param index (captures of a nested body are params too).
    pub param: Option<u32>,
    /// A capture of a nested body: the closure's `fn` / `spawn` token span.
    pub capture: Option<Span>,
    /// A capture the closure value holds by `&mut`: a call of the closure may write it or lend
    /// it again.
    pub capture_mut: bool,
    pub temp: bool,
    /// A binding as seen by a match guard: the guard runs after the arm's bindings are bound
    /// from the scrutinee, so inside it they are read-only (no move, no write, no `&mut`). A
    /// by-value one is a copy of its part; it stands for the part because its type is Copy or
    /// `Frozen` ([`GuardEffect::Bind`]).
    pub guard: bool,
    /// The binding node (a temporary: its expression node; borrow dump `N` of drops).
    pub node: u32,
    /// What ends a temporary (`None`: no statement ends it, or no temporary).
    pub end: Option<TempEnd>,
    /// A temporary: the innermost statement open when it was made ([`stave_sema::temps`]).
    pub stmt: u32,
    /// A temporary: the value it holds (`None`: the value of expression `node`). With `stmt`
    /// its owner key in the drop schedule, the key the lowering names for the same value
    /// ([`Builder::owner_of`]).
    pub made: Option<Made>,
    /// The local standing for the storage of an immutable `static` (never moved from). A
    /// `static mut` has a local of its own too, without this mark ([`Builder::path_val`]).
    pub static_root: bool,
    /// The local standing for the storage of a `static` or `static mut`: a temporary that is
    /// a place an assignment may write ([`Builder::assign_root`]).
    pub static_item: bool,
    /// The environment of a closure literal with captures (the captured places' addresses): a
    /// slot of the frame of the body that evaluates the literal, which the fn value points to.
    /// It lives as long as that frame, is never written or moved, and is borrowed by every fn
    /// value made from the literal, so such a value cannot leave the frame (E0512 case `env`,
    /// E0513); a call result or returned value that cannot reach a fn value does not keep that
    /// loan ([`Builder::drop_env`]).
    pub env: bool,
    /// A binding of a `match` arm, `for`, or tail pattern: it is bound where its block begins,
    /// so no declaration of it can move before a statement or local around that block.
    pub matched: bool,
}

/// What ends a temporary: its statement ([`stave_sema::temps`]), or the `for` loop whose
/// iterator it is. It picks the E0501 `temporary` case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TempEnd {
    Stmt(stave_sema::temps::Bound),
    Loop,
}

/// What a return is checked against.
#[derive(Clone, Debug)]
pub enum RetCheck {
    /// The result carries no origins.
    None,
    /// A nested body (closure): only E0512.
    LocalsOnly,
    /// `from` params (index, copy), the `From` clause span (the return type's without a clause),
    /// and whether the signature has a `from` clause.
    From(Vec<(u32, bool)>, Span, bool),
}

/// What a match guard may not do: it only reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardEffect {
    /// A by-value use of a non-Copy value.
    Move(Place),
    Assign(Place),
    MutBorrow(Place),
    /// A `?`.
    Try,
    /// The arm binds a non-Copy part by value (the guard's local of the name) and the part's
    /// type is not `Frozen` (the witness). The code copies the part into the name before the
    /// guard runs and never again, so a change the guard makes through `&`, to the copy or to
    /// the scrutinee, would leave the two different: the arm, or the next one, would own a
    /// stale value.
    Bind(Place, FlatWitness),
}

/// Why a by-value use of a non-Copy place is E0504.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MoveOut {
    /// Behind a dereference or an index, or a guard binding.
    Behind,
    /// A capture of the closure with this (`fn` / `spawn` token) span.
    Capture(Span),
    /// A part of this place, whose type has an `impl Drop`: its destructor reads every part.
    Drop(Place),
    /// An immutable `static` or a part of it.
    Static,
    /// A part of this place (a local or a temporary): a non-Copy value is moved whole, or taken
    /// apart whole by a pattern.
    Part(Place, PartFix),
}

/// The fix an E0504 `part` names, by what is moved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartFix {
    /// A `&mut` part: pass it on by a reborrow.
    Reborrow,
    /// Take the owner apart with this pattern (every part bound).
    Pattern(String),
    /// The owner cannot be taken apart here (an enum on the way, a field private to another
    /// module): `mem.replace`.
    Replace,
}

#[derive(Clone, Debug)]
pub struct Body {
    pub locals: Vec<Local>,
    pub blocks: Vec<Block>,
    pub loans: Vec<Loan>,
    /// Move sites: the moved place and the move's span.
    pub move_sites: Vec<(Place, Span)>,
    /// E0504: by-value uses of non-Copy places that cannot be moved from (place, span, why),
    /// kept as copies in the CFG.
    pub bad_moves: Vec<(Place, Span, MoveOut)>,
    /// Moves made by an operand that has later operands ([`Builder::hold`]): the move site and
    /// the span of the whole expression (an E0502 use inside it is case `operand`).
    pub operand_moves: Vec<(u32, Span)>,
    /// E0505: what a match guard (or a closure written in one) does besides reading.
    pub guard_effects: Vec<(Span, GuardEffect)>,
    /// E0503 case `temporary`: assignments whose target is not rooted in a local, a static, or
    /// a dereference ([`Builder::assign_root`]): the target's span and text.
    pub temp_writes: Vec<(Span, String)>,
    /// E0503 case `static`: the `&mut` borrows of an immutable static's storage (the borrow's
    /// span, the place). Each is a constant in the CFG, as a `&` of that storage is: no loan, so
    /// nothing is reported for where the rejected reference flows.
    pub static_borrows: Vec<(Span, Place)>,
    pub ret: RetCheck,
    /// The `from` clauses of the fn's params (a nested body: none).
    pub declared: Vec<Store>,
    /// A closure or spawn body: its params and captures take no `from` clause.
    pub is_nested: bool,
    /// A closure or spawn body: the span of its first token (the call graph's closure node has
    /// the same).
    pub at: Option<Span>,
    /// Bodies of closures and spawn blocks inside this one.
    pub nested: Vec<Body>,
    /// The join local of each `scope` statement with the statement's span: a read of it is the
    /// join of the threads spawned there.
    pub joins: Vec<(LocalId, Span)>,
    /// Why this body cannot be checked (nothing is reported for it).
    pub unsupported: Option<&'static str>,
    /// A disagreement with stave-sema the builder found (a compiler bug): the body is not
    /// checked, and the run fails as an internal error.
    pub internal: Option<&'static str>,
    /// The loops: (head, exit, end). The blocks of a loop are those from its head to `end`
    /// (exclusive) but its exit; an edge to the head from one of them starts the next iteration.
    pub loops: Vec<(BlockId, BlockId, BlockId)>,
    /// The drop schedule of the body ([`stave_sema::drops`]): one row per drop statement made
    /// ([`Builder::drop_at`]), and per assignment that overwrites a value with drop glue.
    pub schedule: Schedule,
    /// The types of the dropped values whose drop may run a destructor on a value holding
    /// references ([`Tys::drop_reaches_refs`]): their drop, and an assignment through a
    /// dereference that drops one, is an access of what the value reaches.
    pub deep_drops: FxHashSet<TypeId>,
    /// The tokens of the `return`, `?`, `break`, and `continue` exits: the drops on an exit
    /// path are at its token, so a drop there that reads a borrow is named by what it drops
    /// (E0501 cases `exit-temp`, `exit-local`).
    pub exit_spans: Vec<Span>,
    /// The statements an exit leaves, by node: how an E0501 fix names one (the `before` hole).
    pub stmt_words: FxHashMap<u32, &'static str>,
}

impl Body {
    /// Whether dropping a value of `t` accesses what it reaches (decided by the builder).
    pub fn deep_drop(&self, t: TypeId) -> bool {
        self.deep_drops.contains(&t)
    }

    pub fn n_params(&self) -> usize {
        self.locals.iter().filter(|l| l.param.is_some()).count()
    }
}

/// A two-phase borrow's temporary, reservation loan, and activation loan.
type Activation = (LocalId, LoanId, LoanId);

/// A value under construction.
#[derive(Clone, Debug)]
enum V {
    P(Place),
    Const,
    Never,
}

/// A postfix chain's state between steps.
enum Cur {
    /// A path with the token of its last segment.
    Path(Res, u32),
    TypeRel,
    Val(V),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Move,
    Ref(bool),
    /// Guard pre-binding: read-only guard locals ([`Local::guard`]).
    Peek,
}

struct LoopCx {
    head: BlockId,
    exit: BlockId,
    scopes: usize,
    temps: TempMark,
}

/// Where the temporaries of an open statement begin: on the drop list and in the list of every
/// temporary made ([`Builder::end_stmt_temps`]), and the depth of the open statements below it.
#[derive(Clone, Copy)]
struct TempMark {
    drops: usize,
    made: usize,
    open: usize,
}

/// An open statement: its node, where its temporaries begin, and the number of scopes open
/// when it was opened ([`stave_sema::drops::exit_order`]).
#[derive(Clone, Copy)]
struct OpenStmt {
    node: u32,
    mark: TempMark,
    depth: usize,
}

/// Builds one body.
pub struct Builder<'a, 'b> {
    icx: ItemCx<'a>,
    tb: &'a TypedBody,
    tys: &'b mut Tys<'a>,
    body: Body,
    cur: Option<BlockId>,
    scopes: Vec<Vec<LocalId>>,
    loops: Vec<LoopCx>,
    /// The temporaries of the open statements that have drop glue and still hold their value.
    temps: Vec<LocalId>,
    /// Every temporary the open statements made, in order ([`Builder::end_stmt_temps`]).
    made: Vec<LocalId>,
    /// The open statements ([`stave_sema::temps`]), innermost last.
    stmts: Vec<OpenStmt>,
    /// By local: a loan of the local's own bytes was made (not one through a dereference).
    lent: Vec<bool>,
    by_node: FxHashMap<u32, LocalId>,
    /// The node spans computed so far, by node index from the body's first node (sized on first
    /// use): a node's span is taken for its temporary, its statement, and each of its operands,
    /// and finding a node's end walks down to its last token and re-lexes it.
    spans: Vec<Option<Span>>,
    /// The end tokens of the same nodes: a node that ends where its child ends reads the child's.
    ends: EndMemo,
    depth: u32,
    /// Nested body: the closure (or spawn) node range; outer locals become captures.
    range: Option<(u32, u32)>,
    captures: Vec<(u32, LocalId)>,
    /// Nested body: the closure's `fn` / `spawn` token span (captures' E0504 label).
    closure_span: Option<Span>,
    /// The closure bodies of the fn with their capture analysis (stave-sema `closures`), shared by
    /// the nested builders.
    infos: std::rc::Rc<Vec<stave_sema::closures::ClosureInfo>>,
    /// Open `scope` statements: (scope depth of the block, hidden local accumulating the capture
    /// loans of every thread spawned into it, read where the scope is left: the join).
    joins: Vec<(usize, LocalId)>,
    /// Binding nodes of the match guards being built (in a nested body: those of the enclosing
    /// guards it is built in); see [`Local::guard`].
    guard_binds: Vec<u32>,
    /// Inside a match guard (or a closure written in one): the guard only reads.
    in_guard: u32,
    /// The pattern being bound by [`Builder::destructure`]: the projection length of its source
    /// and whether it took a non-Copy part by value.
    destr: Option<(usize, bool)>,
    /// The scrutinees of the guards being built in this body (a `&mut` of one is E0501 already).
    guard_scruts: Vec<Place>,
    /// The temporary holding the array a `for` loop iterates by value: its elements are moved
    /// into the loop binding one per iteration (not an E0504 move out of an index).
    owned_elems: Option<LocalId>,
    /// The local each `old(e)` of the `ensures` clauses names (by the call's `(` token): `e`
    /// evaluated at entry.
    olds: FxHashMap<u32, LocalId>,
    /// The local `result` names in the `ensures` clauses: the returned value, from the return
    /// to the end of the clauses.
    result: Option<LocalId>,
    /// The block temporaries of reference chunk bindings, with their store back.
    chunk_temps: FxHashMap<LocalId, ChunkWriteBack>,
    /// The drop statements made ([`Builder::drop_at`]).
    drop_stmts: Vec<DropStmt>,
    /// Binding an arm of a `match` that has another way on (a second arm, a guard): a
    /// temporary scrutinee the arm takes whole is still dropped at the statement's end on the
    /// other ways.
    arm_scrut: bool,
    /// The scheduled drops with the block their statement is in: the ones in a block the
    /// entry reaches are due ([`Schedule::require`]).
    due: Vec<(BlockId, Point, Owner)>,
    /// The environments of the closure literals this body evaluates ([`Builder::make_envs`]).
    envs: Vec<EnvSlot>,
}

/// The environment of a closure literal with captures ([`Local::env`]): its local, the loan every
/// fn value made from the literal holds, and the passive loan of `*env` that stands for it where
/// a value cannot reach a fn value ([`Builder::drop_env`]).
#[derive(Clone, Copy)]
struct EnvSlot {
    node: u32,
    local: LocalId,
    loan: LoanId,
    passive: LoanId,
}

/// A by-reference chunk binding's store back (see `Builder::chunk_ref_bind`): the chunk of the
/// sequence (through the loop's loan), `&mut`, the loop's node.
#[derive(Clone)]
struct ChunkWriteBack {
    chunk: Place,
    m: bool,
    node: u32,
}

/// Builds the body of fn decl node `fn_node` (params in `params`, return type `ret_ty`, signature
/// `from` list, the params' `from` clauses).
pub fn build_fn<'a>(
    icx: ItemCx<'a>,
    tb: &'a TypedBody,
    tys: &mut Tys<'a>,
    fn_node: u32,
    (params, ret_ty): (&[TypeId], TypeId),
    ret: RetCheck,
    declared: Vec<Store>,
) -> Body {
    let mut b = Builder::new(icx, tb, tys, None);
    let infos = {
        let ov = &b.tys.ov;
        stave_sema::closures::closures(&icx, tb, ov, fn_node)
    };
    b.infos = std::rc::Rc::new(infos);
    b.make_envs(None, fn_node);
    b.body.ret = ret;
    b.body.declared = declared;
    b.fn_body(fn_node, params, ret_ty);
    b.finish()
}

impl<'a, 'b> Builder<'a, 'b> {
    fn new(icx: ItemCx<'a>, tb: &'a TypedBody, tys: &'b mut Tys<'a>, range: Option<(u32, u32)>) -> Self {
        let body = Body {
            locals: Vec::new(),
            blocks: vec![Block { stmts: Vec::new(), term: Terminator::Unreachable }],
            loans: Vec::new(),
            move_sites: Vec::new(),
            bad_moves: Vec::new(),
            guard_effects: Vec::new(),
            temp_writes: Vec::new(),
            static_borrows: Vec::new(),
            operand_moves: Vec::new(),
            ret: RetCheck::None,
            declared: Vec::new(),
            is_nested: range.is_some(),
            at: None,
            nested: Vec::new(),
            joins: Vec::new(),
            unsupported: None,
            internal: None,
            loops: Vec::new(),
            schedule: Schedule::default(),
            deep_drops: FxHashSet::default(),
            exit_spans: Vec::new(),
            stmt_words: FxHashMap::default(),
        };
        Builder {
            icx,
            tb,
            tys,
            body,
            cur: Some(0),
            scopes: Vec::new(),
            loops: Vec::new(),
            temps: Vec::new(),
            made: Vec::new(),
            stmts: Vec::new(),
            lent: Vec::new(),
            by_node: FxHashMap::default(),
            spans: Vec::new(),
            ends: EndMemo::default(),
            depth: 0,
            range,
            captures: Vec::new(),
            closure_span: None,
            infos: std::rc::Rc::new(Vec::new()),
            joins: Vec::new(),
            guard_binds: Vec::new(),
            in_guard: 0,
            destr: None,
            guard_scruts: Vec::new(),
            owned_elems: None,
            olds: FxHashMap::default(),
            result: None,
            chunk_temps: FxHashMap::default(),
            drop_stmts: Vec::new(),
            arm_scrut: false,
            due: Vec::new(),
            envs: Vec::new(),
        }
    }

    fn finish(mut self) -> Body {
        // a drop in a block the entry reaches is one the code must decide; a block nothing
        // leads to (after a loop without `break`, a `scope` that never ends) may not be lowered
        let mut reached = vec![false; self.body.blocks.len()];
        let mut work: Vec<BlockId> = vec![0];
        while let Some(b) = work.pop() {
            if std::mem::replace(&mut reached[b as usize], true) {
                continue;
            }
            work.extend_from_slice(self.body.blocks[b as usize].term.succs());
        }
        for &(b, point, owner) in &self.due {
            if reached[b as usize] {
                self.body.schedule.require(point, owner);
            }
        }
        decide_drops(&mut self.body, &self.drop_stmts);
        self.body
    }

    fn unsupported(&mut self, why: &'static str) {
        if self.body.unsupported.is_none() {
            self.body.unsupported = Some(why);
        }
    }

    /// The type of a value the type checker recorded no type for. An unknown type counts as
    /// Copy and as having no drop glue, so a value of one would be moved, taken apart, and
    /// outlived by its borrows unseen: the body is not checked, and the run fails.
    fn untyped(&mut self) -> TypeId {
        self.body.internal.get_or_insert("a value without a type");
        TypeId::NONE
    }

    /// A form that no body without a type error has: the builder disagrees with the stages
    /// before it. A constant, an invented place, or a missing binding in its stead would hide
    /// what the code borrows, so the body is not checked, and the run fails.
    fn disagree(&mut self, why: &'static str) {
        self.body.internal.get_or_insert(why);
    }

    /// [`Self::disagree`] for an expression: it has no value, and its path ends.
    fn no_value(&mut self, why: &'static str) -> V {
        self.disagree(why);
        self.terminate(Terminator::Unreachable);
        V::Never
    }

    // ---------- CFG primitives ----------

    fn new_block(&mut self) -> BlockId {
        self.body.blocks.push(Block { stmts: Vec::new(), term: Terminator::Unreachable });
        (self.body.blocks.len() - 1) as BlockId
    }

    fn open(&self) -> bool {
        self.cur.is_some()
    }

    fn terminate(&mut self, t: Terminator) {
        if let Some(b) = self.cur.take() {
            self.body.blocks[b as usize].term = t;
        }
    }

    fn goto(&mut self, b: BlockId) {
        self.terminate(Terminator::Goto(b));
    }

    fn switch_to(&mut self, b: BlockId) {
        self.cur = Some(b);
    }

    /// Adds a statement. A temporary with drop glue is an owner from the statement that makes
    /// it to the statement that moves it out: only then it leaves the drop list, so an exit
    /// taken between its evaluation as an operand and the statement consuming it drops it.
    fn push(&mut self, kind: StmtKind, span: Span, node: u32) {
        if !self.temps.is_empty() {
            let mut moved: Vec<LocalId> = Vec::new();
            let mut note = |o: &Operand| {
                if o.kind == OpKind::Move && o.place.proj.is_empty() {
                    moved.push(o.place.local);
                }
            };
            match &kind {
                StmtKind::Assign { rv, .. } => crate::loans::for_each_op(rv, &mut note),
                StmtKind::Read(o) | StmtKind::ReadPrefix(o) | StmtKind::Return(o) => note(o),
                _ => {}
            }
            if !moved.is_empty() {
                self.temps.retain(|t| !moved.contains(t));
            }
        }
        if let Some(b) = self.cur {
            self.body.blocks[b as usize].stmts.push(Stmt { kind, span, node });
        }
    }

    /// The owner key of local `l` in the drop schedule: a temporary is named by its statement
    /// and the value it holds.
    fn owner_of(&self, l: LocalId) -> Owner {
        let loc = &self.body.locals[l as usize];
        if !loc.temp {
            return Owner::Local(loc.node);
        }
        let made = match loc.made {
            None if loc.node != u32::MAX => stave_sema::drops::value_key(&self.icx, loc.node),
            None => Made::tok(u32::MAX),
            Some(m) => m,
        };
        Owner::Temp(loc.stmt, made)
    }

    /// The drop of the value in `p` at `point`: the statement every check reads, and its row in
    /// the drop schedule, which the lowering's drop there is checked against. No other code
    /// makes a drop statement.
    fn drop_at(&mut self, p: Place, point: Point, owner: Owner, span: Span, node: u32) {
        let head = stave_sema::drops::head(&self.tys.ov, p.ty);
        self.body.schedule.add(Row { point, owner, head });
        self.note_deep_drop(p.ty);
        if let Some(b) = self.cur {
            self.due.push((b, point, owner));
            let holder = self.owner_of(p.local);
            let at = self.body.blocks[b as usize].stmts.len();
            self.drop_stmts.push(DropStmt { block: b, at, point, owner, holder });
        }
        self.push(StmtKind::Drop(p), span, node);
    }

    fn note_deep_drop(&mut self, t: TypeId) {
        if self.tys.drop_reaches_refs(t) {
            self.body.deep_drops.insert(t);
        }
    }

    // ---------- locals, temps, loans ----------

    fn span(&mut self, n: u32) -> Span {
        let lo = self.tb.lo;
        if self.spans.is_empty() {
            let len = (self.tb.node + 1).saturating_sub(lo) as usize;
            self.spans = vec![None; len];
            self.ends = EndMemo::new(lo, len);
        }
        let slot = n.checked_sub(lo).map(|i| i as usize).filter(|&i| i < self.spans.len());
        if let Some(s) = slot.and_then(|i| self.spans[i]) {
            return s;
        }
        let end = self.ends.end(&self.icx, n);
        let s = self.icx.range_span(self.icx.a(n), end);
        if let Some(i) = slot {
            self.spans[i] = Some(s);
        }
        s
    }

    fn nty(&self, n: u32) -> TypeId {
        self.tb.ty(n)
    }

    fn new_local(
        &mut self,
        ty: TypeId,
        mutable: bool,
        span: Span,
        name: String,
        temp: Option<u32>,
    ) -> LocalId {
        self.body.locals.push(Local {
            ty,
            mutable,
            span,
            name,
            param: None,
            capture: None,
            capture_mut: false,
            temp: temp.is_some(),
            end: temp.and_then(|n| self.tb.stmt_ends.bound(n)).map(TempEnd::Stmt),
            stmt: self.stmts.last().map_or(stave_sema::temps::NONE, |o| o.node),
            made: None,
            guard: false,
            node: u32::MAX,
            static_root: false,
            static_item: false,
            env: false,
            matched: false,
        });
        let l = (self.body.locals.len() - 1) as LocalId;
        if let Some(n) = temp {
            self.made_at(n);
            self.made.push(l);
        }
        l
    }

    /// Temporary `t` lives past the statement that made it: its owner ends it (a `for` loop's
    /// iterator, an `old(e)` value, the storage of a `static`).
    fn past_stmt(&mut self, t: LocalId) {
        if let Some(i) = self.made.iter().rposition(|&m| m == t) {
            self.made.remove(i);
        }
    }

    /// The local of binding node `b` (created on first sight: patterns bind in place). A
    /// binding in a later alternative of an or-pattern names the first alternative's local.
    fn binding_local(&mut self, b: u32) -> LocalId {
        let icx = self.icx;
        let b = icx.res.canonical(b);
        if let Some(&l) = self.by_node.get(&b) {
            return l;
        }
        let ty = self.tb.local(BindingRef { node: b }).unwrap_or(TypeId::NONE);
        let bind = icx.res.binding(BindingRef { node: b });
        let mutable = bind.is_some_and(|x| x.mutable);
        let span = match bind {
            Some(x) => icx.tok_span(x.token),
            None => icx.node_span(b),
        };
        let l = self.new_local(ty, mutable, span, String::new(), None);
        self.body.locals[l as usize].node = b;
        self.body.locals[l as usize].matched = bind.is_some_and(|x| {
            use stave_sema::BindKind;
            match x.kind {
                BindKind::Arm | BindKind::For | BindKind::Tail => true,
                BindKind::Let | BindKind::Param | BindKind::SelfParam | BindKind::ClosureParam => false,
            }
        });
        self.by_node.insert(b, l);
        if let Some(s) = self.scopes.last_mut() {
            s.push(l);
        }
        l
    }

    /// The local a resolution names (an outer local of a nested body becomes a capture).
    fn local_of(&mut self, r: Res) -> Option<LocalId> {
        let b = match r {
            Res::Local(b) | Res::SelfValue(b) => b.node,
            _ => return None,
        };
        if let Some(&l) = self.by_node.get(&b) {
            return Some(l);
        }
        if let Some((lo, hi)) = self.range
            && !(lo..=hi).contains(&b)
        {
            let icx = self.icx;
            let ty = self.tb.local(BindingRef { node: b }).unwrap_or(TypeId::NONE);
            let bind = icx.res.binding(BindingRef { node: b });
            let mutable = bind.is_some_and(|x| x.mutable && x.kind != stave_sema::BindKind::SelfParam);
            let (span, name) = match bind {
                Some(x) if x.kind == stave_sema::BindKind::SelfParam => {
                    (icx.tok_span(x.token), "self".to_string())
                }
                Some(x) => (icx.tok_span(x.token), icx.tok_str(x.token).to_string()),
                None => (icx.node_span(b), icx.node_text(b).to_string()),
            };
            let l = self.new_local(ty, mutable, span, name, None);
            let np = self.body.n_params() as u32;
            self.body.locals[l as usize].param = Some(np);
            self.body.locals[l as usize].capture = self.closure_span;
            self.body.locals[l as usize].guard = self.guard_binds.contains(&b);
            self.body.locals[l as usize].node = b;
            self.by_node.insert(b, l);
            self.captures.push((b, l));
            return Some(l);
        }
        None
    }

    /// A temporary for the value of node `n` (named by its source text when reported).
    fn temp(&mut self, ty: TypeId, n: u32) -> LocalId {
        let span = self.span(n);
        let t = self.new_local(ty, false, span, String::new(), Some(n));
        self.body.locals[t as usize].node = n;
        t
    }

    /// Assigns `rv` to a fresh temporary of type `ty`.
    fn put_temp(&mut self, rv: Rvalue, ty: TypeId, n: u32) -> V {
        if !self.open() {
            return V::Never;
        }
        if self.tys.is_unknown(ty) {
            self.untyped();
        }
        let t = self.temp(ty, n);
        let span = self.span(n);
        self.push(StmtKind::Assign { dest: Place::local(t, ty), rv, init: true }, span, n);
        if self.tys.needs_drop(ty) {
            self.temps.push(t);
        }
        V::P(Place::local(t, ty))
    }

    fn new_loan(&mut self, place: &Place, mutable: bool, span: Span, node: u32, reserved: bool) -> LoanId {
        if !place.has_deref() {
            let l = place.local as usize;
            if self.lent.len() <= l {
                self.lent.resize(l + 1, false);
            }
            self.lent[l] = true;
        }
        self.body.loans.push(Loan {
            place: place.clone(),
            mutable,
            span,
            node,
            reserved,
            capture: false,
            whole: None,
            cast: false,
            resolved: false,
        });
        (self.body.loans.len() - 1) as LoanId
    }

    /// `&place` / `&mut place` into a temporary; `two_phase`: the loan is a reservation, returned
    /// with the activation loan.
    fn borrow(
        &mut self,
        place: Place,
        mutable: bool,
        two_phase: bool,
        span: Span,
        n: u32,
    ) -> (V, Option<(LocalId, LoanId, LoanId)>) {
        if !self.open() {
            return (V::Never, None);
        }
        if mutable && self.in_guard > 0 && !self.guard_reported(&place) {
            self.body.guard_effects.push((span, GuardEffect::MutBorrow(place.clone())));
        }
        let ty = self.tys.ov.mk_ref(mutable, place.ty);
        // A `&` of an immutable static's storage (it never ends, is never moved from, and is
        // written only through interior mutability) borrows nothing: the reference is a
        // constant, as a string literal is, wherever it flows. A `&mut` of that storage is
        // E0503 and a constant too.
        let fixed = mutable && self.static_storage(&place);
        if fixed {
            self.body.static_borrows.push((span, place.clone()));
        }
        let shared = !mutable && self.body.locals.get(place.local as usize).is_some_and(|l| l.static_root);
        if fixed || shared {
            let t = self.new_local(ty, false, span, String::new(), Some(n));
            let c = Operand {
                kind: OpKind::Const,
                place: Place::local(0, TypeId::NONE),
                span,
                node: n,
                site: u32::MAX,
            };
            self.push(
                StmtKind::Assign { dest: Place::local(t, ty), rv: Rvalue::Use(c), init: true },
                span,
                n,
            );
            return (V::P(Place::local(t, ty)), None);
        }
        let res = self.new_loan(&place, mutable && !two_phase, span, n, two_phase);
        let act = two_phase.then(|| self.new_loan(&place, true, span, n, false));
        let t = self.new_local(ty, false, span, String::new(), Some(n));
        self.push(
            StmtKind::Assign {
                dest: Place::local(t, ty),
                rv: Rvalue::Ref { place, mutable, loan: res },
                init: true,
            },
            span,
            n,
        );
        (V::P(Place::local(t, ty)), act.map(|a| (t, res, a)))
    }

    /// The prefixes of place `p` that evaluating it reads to find what it names, with their
    /// types: the pointer before each dereference, the Soa before each column (its `ptr`, `len`,
    /// `cap`), the Vec before its elements (its `ptr`, `len`). The lowering reads them where it
    /// evaluates the step, before the place's later operands (stave-sema `lower_expr`: `derefs`,
    /// `column_step`, `vec_elems`), and reaches the place through the words read. A field,
    /// variant field, or index step is an offset into the storage its prefix names and reads
    /// nothing (a slice's length is read with the pointer to it); every other step reads. A
    /// place rooted in a temporary or an immutable `static` lists none: no operand can change
    /// those.
    fn resolved_prefixes(&mut self, p: &Place) -> Vec<Place> {
        let Some(root) = self.body.locals.get(p.local as usize) else { return Vec::new() };
        if root.temp && !(root.static_item && !root.static_root) {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut q = Place::local(p.local, root.ty);
        for &x in &p.proj {
            if !matches!(x, Proj::Field(_) | Proj::EnumField(..) | Proj::Index) {
                out.push(q.clone());
            }
            let t = self.step_ty(q.ty, x);
            q = q.with(x, t);
        }
        out
    }

    /// The type of the place one step `x` below a place of type `t` (`NONE` if unknown).
    fn step_ty(&mut self, t: TypeId, x: Proj) -> TypeId {
        match x {
            Proj::Deref(_) => self.tys.deref(t).map_or(TypeId::NONE, |d| d.0),
            Proj::Field(i) => self.tys.field_ty(t, 0, i),
            Proj::EnumField(v, f) => self.tys.field_ty(t, v, f),
            Proj::Index => self.tys.elem(t),
            Proj::Column(c) => {
                let row = match self.tys.kind(t) {
                    TypeKind::Adt { args, .. } => match args.first() {
                        Some(GArg::Type(r)) => *r,
                        _ => TypeId::NONE,
                    },
                    _ => TypeId::NONE,
                };
                let et = self.tys.field_ty(row, 0, c);
                self.tys.ov.intern(TypeKind::Slice { elem: et, align: 0 })
            }
            Proj::Elems => self.tys.elems_ty(t),
        }
    }

    /// Holds what evaluating place `p` read to find its target ([`Self::resolved_prefixes`])
    /// until [`Self::release_resolved`]: a `&` loan of each prefix, marked [`Loan::resolved`], in
    /// a temporary of node `n`. In between, an access that changes a prefix's own bytes (a write,
    /// `&mut`, move, or drop of it or of a place holding it) is E0501 case `place`; an access
    /// through its dereferences, columns, and Vec elements is not. The loans are made where the
    /// lowering reads the prefixes, so a `&mut` of one that is live there and used later
    /// conflicts too.
    fn hold_resolved(&mut self, p: &Place, span: Span, n: u32) -> Vec<Place> {
        if !self.open() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for q in self.resolved_prefixes(p) {
            let ty = self.tys.ov.mk_ref(false, q.ty);
            let loan = self.new_loan(&q, false, span, n, false);
            self.body.loans[loan as usize].resolved = true;
            let t = self.new_local(ty, false, span, String::new(), Some(n));
            let rv = Rvalue::Ref { place: q, mutable: false, loan };
            let dest = Place::local(t, ty);
            self.push(StmtKind::Assign { dest, rv, init: true }, span, u32::MAX);
            out.push(Place::local(t, ty));
        }
        out
    }

    /// The use of the holds [`Self::hold_resolved`] made, where the place is used (`span`).
    fn release_resolved(&mut self, holds: Vec<Place>, span: Span) {
        for h in holds {
            let r = self.op_of_place(h, span, u32::MAX, false);
            self.push(StmtKind::Read(r), span, u32::MAX);
        }
    }

    /// Reads the prefixes evaluated to reach `p` (peeling reference layers when a pattern or
    /// `match` does) so discarded or unconsumed place expressions still check the words they load.
    fn read_resolved(&mut self, p: &Place, peel_refs: bool, span: Span, n: u32) {
        if !self.open() {
            return;
        }
        let target = if peel_refs { self.peel(p.clone(), Mode::Move).0 } else { p.clone() };
        for q in self.resolved_prefixes(&target) {
            let op = self.op_of_place(q, span, n, false);
            self.push(StmtKind::ReadPrefix(op), span, n);
        }
    }

    /// Whether evaluating expression `n` may change a place, decided on its tokens and resolved
    /// targets: scalar and string literals, names, paths, field and index steps, `&`, casts, and
    /// built-in operators only read; any other token (an f-string, a call's `(`, `mut`, `fn`, a
    /// block, `?`, a keyword) or a user-defined operator (`Target::Op`, whose Copy operand may
    /// hold a fn value) may. Where it cannot, a place evaluated before `n` needs no hold across
    /// it: nothing in `n` can meet one.
    fn may_write(&self, n: u32) -> bool {
        let icx = self.icx;
        let (a, z) = (icx.a(n), icx.end_tok(n));
        z < a
            || (a..=z).any(|t| {
                let k = icx.tk(t);
                !READ_ONLY_TOKENS.iter().any(|&r| r as u8 == k)
                    || matches!(self.tb.target(t), Some(Target::Op { .. }))
            })
    }

    /// Whether `p` is storage of an immutable `static`, which no code may write or borrow
    /// mutably (E0503 case `static`): the answer of [`crate::check::mutability`].
    fn static_storage(&self, p: &Place) -> bool {
        (p.local as usize) < self.body.locals.len()
            && matches!(crate::check::mutability(&self.body, p), Err((crate::check::Fixed::Static, _)))
    }

    /// A write or `&mut` of `p` in a guard that is reported otherwise: of a guard binding or
    /// of a static's storage (E0503), of the guard's scrutinee (E0501), or the reborrow of a
    /// temporary `&mut` (the borrow or call that made it is).
    fn guard_reported(&self, p: &Place) -> bool {
        let Some(l) = self.body.locals.get(p.local as usize) else { return false };
        l.guard
            || self.static_storage(p)
            || (l.temp && matches!(p.proj.as_slice(), [Proj::Deref(_)]))
            || self
                .guard_scruts
                .iter()
                .any(|s| crate::check::places_conflict(p, s, crate::check::Access::MutBorrow))
    }

    fn place_of(&mut self, v: V, n: u32) -> Option<Place> {
        match v {
            V::P(p) => Some(p),
            V::Const => {
                let ty = self.nty(n);
                let op = self.const_op(n);
                match self.put_temp(Rvalue::Use(op), ty, n) {
                    V::P(p) => Some(p),
                    _ => None,
                }
            }
            V::Never => None,
        }
    }

    fn const_op(&mut self, n: u32) -> Operand {
        Operand {
            kind: OpKind::Const,
            place: Place::local(0, TypeId::NONE),
            span: self.span(n),
            node: n,
            site: u32::MAX,
        }
    }

    /// The value of `v` as a by-value operand (moves unless Copy). Moves out of a dereference
    /// or an index are taken as copies (no code exists for them; see the crate docs).
    fn operand(&mut self, v: V, n: u32) -> Option<Operand> {
        match v {
            V::P(p) => {
                let span = self.span(n);
                Some(self.op_of_place(p, span, n, true))
            }
            V::Const => Some(self.const_op(n)),
            V::Never => None,
        }
    }

    fn op_of_place(&mut self, p: Place, span: Span, n: u32, consume: bool) -> Operand {
        let by_value = consume && !self.tys.is_copy(p.ty);
        let why = if by_value { self.move_out(&p, false) } else { None };
        // a `for` binding takes a fresh element of the owned array on every iteration
        let fresh_elem = self.owned_elem(&p);
        let movable = by_value && why.is_none() && !fresh_elem;
        // passing on a fresh `&mut` is the borrow that made it, judged there
        let fresh_ref = p.proj.is_empty()
            && self.body.locals.get(p.local as usize).is_some_and(|l| l.temp)
            && self.tys.deref(p.ty).is_some();
        if by_value && why.is_none() && self.in_guard > 0 && !fresh_ref {
            self.body.guard_effects.push((span, GuardEffect::Move(p.clone())));
        }
        if let Some(why) = why {
            self.body.bad_moves.push((p.clone(), span, why));
        }
        if movable {
            self.body.move_sites.push((p.clone(), span));
            let site = (self.body.move_sites.len() - 1) as u32;
            Operand { kind: OpKind::Move, place: p, span, node: n, site }
        } else {
            Operand { kind: OpKind::Copy, place: p, span, node: n, site: u32::MAX }
        }
    }

    /// Why a by-value use of the non-Copy place `p` is E0504 (`None`: it may move). Every by-value
    /// use ends here: an operand or receiver through [`Self::op_of_place`], and a binding of a
    /// `let`, `match` (every alternative, nested sub-patterns), or `for` pattern (over a range, an
    /// owned array, an iterator) through [`Self::bind_name`] (`part`: a binding inside a pattern
    /// that takes its value apart, [`Self::destructure`]). Params of fns and closures are names.
    /// Only a whole value moves: a part of a place is E0504 unless a pattern takes the whole
    /// value apart, and not even then when the value has a destructor.
    fn move_out(&mut self, p: &Place, part: bool) -> Option<MoveOut> {
        let l = self.body.locals.get(p.local as usize)?;
        let (capture, guard, stat, lty) = (l.capture, l.guard, l.static_root, l.ty);
        let from = usize::from(self.owned_elem(p));
        let behind = p.proj[from..].iter().any(|x| !matches!(x, Proj::Field(_) | Proj::EnumField(..)));
        if stat {
            Some(MoveOut::Static)
        } else if let Some(c) = capture.filter(|_| !behind) {
            Some(MoveOut::Capture(c))
        } else if behind || guard {
            Some(MoveOut::Behind)
        } else if let Some(o) = self.drop_owner(p, from) {
            Some(MoveOut::Drop(o))
        } else if !part && p.proj.len() > from {
            let owner = Place { local: p.local, proj: p.proj[..from].to_vec(), ty: TypeId::NONE };
            let fix = if matches!(self.tys.deref(p.ty), Some((_, DerefKind::Mut))) {
                PartFix::Reborrow
            } else {
                let mut t = lty;
                if from > 0 {
                    t = self.tys.elem(t);
                }
                let path = p.proj[from..].to_vec();
                match self.part_pattern(t, &path, "e", 0) {
                    Some(pat) => PartFix::Pattern(pat),
                    None => PartFix::Replace,
                }
            };
            Some(MoveOut::Part(owner, fix))
        } else {
            None
        }
    }

    /// The pattern that takes a value of type `t` apart along projections `path`: every part
    /// bound by name (a tuple element `{prefix}{i}`), the part on the path nested; `None` when a
    /// part cannot be named here (an enum, a field private to another module).
    fn part_pattern(&mut self, t: TypeId, path: &[Proj], prefix: &str, depth: u32) -> Option<String> {
        if depth > 64 {
            return None;
        }
        let next = |i: usize| match path.first() {
            Some(Proj::Field(f)) if *f as usize == i && path.len() > 1 => Some(&path[1..]),
            _ => None,
        };
        match self.tys.kind(t) {
            TypeKind::Tuple(ts) => {
                let mut parts = Vec::new();
                for (i, &et) in ts.iter().enumerate() {
                    let name = format!("{prefix}{i}");
                    parts.push(match next(i) {
                        Some(rest) => self.part_pattern(et, rest, &format!("{name}_"), depth + 1)?,
                        None => name,
                    });
                }
                let comma = if parts.len() == 1 { "," } else { "" };
                Some(format!("({}{comma})", parts.join(", ")))
            }
            TypeKind::Adt { def, .. } => {
                let prog = self.tys.prog;
                let here = prog.item(self.icx.item).map_or(stave_sema::ModuleId::NONE, |i| i.module);
                let decl = prog.decl(def)?;
                let adt = self.tys.sigs.adt(def)?;
                if adt.is_enum {
                    return None;
                }
                let fields: Vec<(String, bool)> = adt
                    .variants
                    .first()?
                    .fields
                    .iter()
                    .map(|f| {
                        (prog.strings.get(f.name).to_string(), prog.hidden_field(f.decl, here).is_some())
                    })
                    .collect();
                let mut parts = Vec::new();
                for (i, (name, hidden)) in fields.into_iter().enumerate() {
                    if hidden {
                        return None;
                    }
                    parts.push(match next(i) {
                        Some(rest) => {
                            let ft = self.tys.field_ty(t, 0, i as u32);
                            let sub = self.part_pattern(ft, rest, &format!("{name}_"), depth + 1)?;
                            format!("{name}: {sub}")
                        }
                        None => name,
                    });
                }
                let tn = prog.strings.get(decl.name);
                Some(if parts.is_empty() {
                    format!("{tn}.{{}}")
                } else {
                    format!("{tn}.{{ {} }}", parts.join(", "))
                })
            }
            _ => None,
        }
    }

    /// `p` is an element (or a part of one) of the array a `for` loop owns and moves out
    /// element by element.
    fn owned_elem(&self, p: &Place) -> bool {
        self.owned_elems == Some(p.local) && p.proj.first() == Some(&Proj::Index) && !p.has_deref()
    }

    /// The longest proper prefix of `p` (from projection `from` on) whose type has an `impl Drop` (moving `p` out of it would
    /// leave its destructor a moved-out part to read), when `p` is reached by fields only.
    fn drop_owner(&mut self, p: &Place, from: usize) -> Option<Place> {
        let mut t = self.body.locals.get(p.local as usize)?.ty;
        if from > 0 {
            t = self.tys.elem(t);
        }
        let mut owner = None;
        for (i, pr) in p.proj.iter().enumerate().skip(from) {
            if self.tys.has_drop_impl(t) {
                owner = Some(Place { local: p.local, proj: p.proj[..i].to_vec(), ty: t });
            }
            t = match *pr {
                Proj::Field(f) => self.tys.field_ty(t, 0, f),
                Proj::EnumField(v, f) => self.tys.field_ty(t, v, f),
                _ => return None,
            };
        }
        owner
    }

    /// Operand `o` of an expression in which something is still to be evaluated after it: a
    /// later operand, or the activation of the receiver's `&mut`. Operands are evaluated left to
    /// right and each takes its value when it is evaluated, as the lowering loads it (stave-sema
    /// `lower_expr`, `operand_held`). So the value of a place is taken here, into a temporary
    /// the expression then consumes: a move is made here and a copy is read here, and what
    /// follows (the later operands and the statements they make: nested calls, borrows) sees
    /// the place moved, or no longer read by this expression. A read left to the consuming
    /// statement would be checked after a `&mut` of the place whose last use is a later operand,
    /// and would keep what the operand borrows borrowed across the later operands. A constant
    /// is a value already. So is a temporary, taken by the statement that made it; a part of
    /// one is copied like any place.
    fn hold(&mut self, o: Operand, whole: Span) -> Operand {
        if o.kind == OpKind::Const || !self.open() {
            return o;
        }
        let moved = o.kind == OpKind::Move;
        if self.body.locals[o.place.local as usize].temp && (moved || o.place.proj.is_empty()) {
            return o;
        }
        let ty = o.place.ty;
        let (span, node) = (o.span, o.node);
        if moved {
            self.body.operand_moves.push((o.site, whole));
        }
        let t = self.new_local(ty, false, span, String::new(), Some(node));
        self.body.locals[t as usize].node = node;
        self.push(StmtKind::Assign { dest: Place::local(t, ty), rv: Rvalue::Use(o), init: true }, span, node);
        if moved && self.tys.needs_drop(ty) {
            self.temps.push(t);
        }
        self.op_of_place(Place::local(t, ty), span, node, moved)
    }

    /// The operands of expressions `ns` of the expression at `whole`, each held
    /// ([`Self::hold`]) until the last is evaluated.
    fn operands_in_order(&mut self, ns: &[u32], whole: Span) -> Option<Vec<Operand>> {
        let mut out: Vec<Operand> = Vec::with_capacity(ns.len());
        for &c in ns {
            if let Some(prev) = out.pop() {
                let h = self.hold(prev, whole);
                out.push(h);
            }
            let v = self.expr(c);
            out.push(self.operand(v, c)?);
        }
        Some(out)
    }

    /// A non-consuming read of `v`, as an operand: nothing is read until a statement takes it.
    #[must_use = "an operand no statement takes is no read: the place is neither accessed nor used"]
    fn read(&mut self, v: V, n: u32) -> Option<Operand> {
        match v {
            V::P(p) => {
                let span = self.span(n);
                Some(self.op_of_place(p, span, n, false))
            }
            V::Const => Some(self.const_op(n)),
            V::Never => None,
        }
    }

    /// The read of a value that no other statement takes: one that only decides where control
    /// goes (the condition of an `if`, `while`, or value `if`, an operand of `&&` / `||`, a
    /// guard), a check of a clause, an index, the range a `for` counts through. It is a
    /// statement of its own, where the value is evaluated: a place is accessed there, and what
    /// it was reached through is used there. A branch carries no operand, so without the
    /// statement a reference last used as a condition would be dead before it. `false`: `v`
    /// never comes.
    fn read_here(&mut self, v: V, n: u32) -> bool {
        let Some(op) = self.read(v, n) else { return false };
        if op.kind != OpKind::Const {
            let span = op.span;
            self.push(StmtKind::Read(op), span, n);
        }
        true
    }

    // ---------- scopes ----------

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    /// Ends the innermost scope at `at` (the block's `}`).
    fn pop_scope(&mut self, at: Option<Span>) {
        let Some(s) = self.scopes.pop() else { return };
        for &l in s.iter().rev() {
            self.end_local(l, true, at, Point::End);
        }
    }

    /// The drop (at schedule point `point`) and storage-dead of local `l` at `at` (default: its
    /// binding).
    fn end_local(&mut self, l: LocalId, dead: bool, at: Option<Span>, point: Point) {
        let loc = &self.body.locals[l as usize];
        let (ty, node) = (loc.ty, loc.node);
        let span = at.unwrap_or(loc.span);
        if dead && let Some(w) = self.chunk_temps.get(&l).cloned() {
            // the block of a reference chunk binding is left (its end, `break`, `continue`,
            // `return`, `?`): the code stores the chunk back here
            self.chunk_write_back(w, span);
        }
        if self.tys.needs_drop(ty) {
            let owner = self.owner_of(l);
            self.drop_at(Place::local(l, ty), point, owner, span, node);
        }
        if dead {
            self.push(StmtKind::StorageDead(l), span, node);
        }
    }

    /// The start of the temporaries of a statement opened here.
    fn temp_mark(&self) -> TempMark {
        TempMark { drops: self.temps.len(), made: self.made.len(), open: self.stmts.len() }
    }

    /// Opens statement `b` (a node [`stave_sema::temps`] names): the temporaries made from here
    /// on end at the matching [`Self::end_stmt_temps`].
    fn open_stmt(&mut self, b: u32) -> TempMark {
        let mark = self.temp_mark();
        if !self.tb.stmt_ends.is_stmt(b) {
            self.body.internal.get_or_insert("a statement the temporaries table does not name");
        }
        self.stmts.push(OpenStmt { node: b, mark, depth: self.scopes.len() });
        mark
    }

    /// A temporary is made at node `n`: the innermost open statement must be the one the table
    /// gives it, the statement whose end ends it.
    fn made_at(&mut self, n: u32) {
        let open = self.stmts.last().map_or(stave_sema::temps::NONE, |o| o.node);
        if n != u32::MAX && self.tb.stmt_ends.of(n) != open {
            self.body.internal.get_or_insert("a temporary outside the statement that ends it");
        }
    }

    /// The end of the statement opened at `mark` (also a condition, a guard, the body of a
    /// value-`match` arm, a clause): every temporary it made ends here. The ones with drop glue
    /// that still hold their value are dropped first, the last made first; then every other
    /// one that was borrowed ends, so a borrow of a temporary used after its statement is
    /// E0501. No temporary is kept longer, whatever holds the borrow (a `let`, a literal, a
    /// call result, a `match` binding); the exceptions are the ones [`Self::past_stmt`] names.
    fn end_stmt_temps(&mut self, mark: TempMark) {
        self.stmts.truncate(mark.open);
        let ts: Vec<LocalId> = self.temps.drain(mark.drops.min(self.temps.len())..).collect();
        for &t in ts.iter().rev() {
            self.end_local(t, true, None, Point::End);
        }
        let made: Vec<LocalId> = self.made.drain(mark.made.min(self.made.len())..).collect();
        for &t in made.iter().rev() {
            if self.lent.get(t as usize) == Some(&true) && !ts.contains(&t) {
                self.end_local_storage(t, None);
            }
        }
    }

    /// The storage-dead of a temporary that has no drop left to run.
    fn end_local_storage(&mut self, l: LocalId, at: Option<Span>) {
        let loc = &self.body.locals[l as usize];
        let span = at.unwrap_or(loc.span);
        let node = loc.node;
        self.push(StmtKind::StorageDead(l), span, node);
    }

    /// Forgets the temporaries of the statement opened at `mark` on a path that is closed.
    fn forget_stmt_temps(&mut self, mark: TempMark) {
        self.stmts.truncate(mark.open);
        self.temps.truncate(mark.drops);
        self.made.truncate(mark.made);
    }

    /// Drops on an exit path (the statements and scopes above the marks), without forgetting
    /// them, in the order [`stave_sema::drops::exit_order`] gives, which also says what ends
    /// there: on a jump to a loop's head or exit (`dead`) all of it, on a return what lies
    /// inside the statements it leaves. A `scope` statement left on the way joins its threads
    /// before its own locals are dropped. `point`: the exit, for the drop schedule.
    fn exit_path(&mut self, scopes: usize, temps: TempMark, dead: bool, at: Span, point: Point) {
        if point != Point::End {
            self.body.exit_spans.push(at);
        }
        let opened: Vec<usize> = self.stmts.iter().map(|o| o.depth).collect();
        let first = temps.open.min(self.stmts.len());
        let order = stave_sema::drops::exit_order(&opened, first, scopes, self.scopes.len(), !dead);
        for (step, end) in order {
            match step {
                Leave::Stmt(i) => {
                    let node = self.stmts[i].node;
                    let word = self.stmt_word(node);
                    self.body.stmt_words.insert(node, word);
                    let from = self.stmts[i].mark;
                    let to = self.stmts.get(i + 1).map(|o| o.mark);
                    self.exit_temps(from, to, end, at, point);
                }
                Leave::Scope(s) => self.exit_scope(s, end, at, point),
                Leave::Outside => {
                    let to = self.stmts.get(first).map(|o| o.mark);
                    self.exit_temps(temps, to, end, at, point);
                }
            }
        }
    }

    /// How an E0501 fix names statement `s` (a choice of its `before` hole): by the keyword
    /// of a statement whose temporaries live across the blocks inside it.
    fn stmt_word(&self, s: u32) -> &'static str {
        let a = self.icx.a(s);
        if self.icx.is(a, Term::KwMatch) {
            "the `match`"
        } else if self.icx.is(a, Term::KwFor) {
            "the `for`"
        } else if self.icx.is(a, Term::KwLet) {
            "the `let`"
        } else {
            "the statement"
        }
    }

    /// The temporaries from mark `from` to mark `to` (the next open statement's; `None`: the
    /// last made) on an exit path: the ones with drop glue, last made first; where they end
    /// (`dead`), then the storage ends of the lent ones without.
    fn exit_temps(&mut self, from: TempMark, to: Option<TempMark>, dead: bool, at: Span, point: Point) {
        let (d1, m1) = to.map_or((self.temps.len(), self.made.len()), |t| (t.drops, t.made));
        // the marks of open statements nest: one that does not names temporaries this exit
        // cannot know, and an exit that dropped none of them would be unchecked code
        let (Some(ts), Some(made)) = (self.temps.get(from.drops..d1), self.made.get(from.made..m1)) else {
            self.body.internal.get_or_insert("an exit's temporaries outside the marks of its statements");
            return;
        };
        let (ts, made) = (ts.to_vec(), made.to_vec());
        for &t in ts.iter().rev() {
            self.end_local(t, dead, Some(at), point);
        }
        if dead {
            for &t in made.iter().rev() {
                if self.lent.get(t as usize) == Some(&true) && !ts.contains(&t) {
                    self.end_local_storage(t, Some(at));
                }
            }
        }
    }

    /// The locals of scope `s` (a depth index) on an exit path, after the joins of a `scope`
    /// statement whose block it is; `dead`: their storage ends there.
    fn exit_scope(&mut self, s: usize, dead: bool, at: Span, point: Point) {
        let depth = s + 1;
        let js: Vec<LocalId> = self.joins.iter().filter(|j| j.0 == depth).map(|j| j.1).collect();
        for j in js {
            self.join_read(j, at, u32::MAX);
        }
        let ls: Vec<LocalId> = self.scopes.get(s).cloned().unwrap_or_default();
        for &l in ls.iter().rev() {
            self.end_local(l, dead, Some(at), point);
        }
    }

    /// The join of a `scope`'s threads: a read of the local holding their capture loans.
    fn join_read(&mut self, j: LocalId, at: Span, node: u32) {
        let jt = self.body.locals[j as usize].ty;
        let r = Operand { kind: OpKind::Copy, place: Place::local(j, jt), span: at, node, site: u32::MAX };
        self.push(StmtKind::Read(r), at, node);
    }

    // ---------- fn body ----------

    fn fn_body(&mut self, fn_node: u32, params: &[TypeId], ret: TypeId) {
        let icx = self.icx;
        self.push_scope();
        if let Some(ps) = icx.child(fn_node, NodeKind::Params) {
            for (i, p) in icx.kids_vec(ps).into_iter().enumerate() {
                let ty = params.get(i).copied().unwrap_or(TypeId::NONE);
                let (name, span, key) = match icx.child(p, NodeKind::SelfParam) {
                    Some(sp) => ("self".to_string(), icx.node_span(sp), Some(sp)),
                    None => (String::new(), icx.tok_span(icx.a(p)), None),
                };
                let l = self.new_local(ty, false, span, name, None);
                self.body.locals[l as usize].param = Some(i as u32);
                self.body.locals[l as usize].node = p;
                self.by_node.insert(p, l);
                if let Some(k) = key {
                    self.by_node.insert(k, l);
                }
                if let Some(s) = self.scopes.last_mut() {
                    s.push(l);
                }
            }
        }
        self.contract_entry(ret);
        if let Some(b) = icx.child(fn_node, NodeKind::Block) {
            self.block(b);
        }
        self.end_of_body(fn_node);
    }

    fn end_of_body(&mut self, n: u32) {
        if self.open() {
            let at = self.body_end(n);
            if self.result.is_some() {
                let op = self.const_op(n);
                self.leave(op, at, Point::End);
                return;
            }
            self.exit_path(0, TempMark { drops: 0, made: 0, open: 0 }, false, at, Point::End);
            let op = self.const_op(n);
            let span = self.span(n);
            self.push(StmtKind::Return(op), span, n);
            self.terminate(Terminator::Return);
        }
    }

    // ---------- contract clauses ----------

    /// The fn's clauses at entry, as the code they are there: each `requires` in order, then the
    /// `old(e)` values of the `ensures` clauses, each held in a local that lives to the clauses
    /// that read it (so what it borrows stays borrowed across the body).
    fn contract_entry(&mut self, ret: TypeId) {
        let tb = self.tb;
        let Some(c) = tb.contracts.as_deref() else { return };
        for cl in &c.requires {
            self.clause(cl.expr);
        }
        for &(paren, e) in &c.olds {
            if !self.open() {
                return;
            }
            let mark = self.open_stmt(e);
            let v = self.expr(e);
            let Some(op) = self.operand(v, e) else { return };
            let (ty, span) = (self.nty(e), self.span(e));
            let l = self.new_local(ty, false, span, String::new(), Some(e));
            self.past_stmt(l);
            self.body.locals[l as usize].node = e;
            self.push(
                StmtKind::Assign { dest: Place::local(l, ty), rv: Rvalue::Use(op), init: true },
                span,
                e,
            );
            self.end_stmt_temps(mark);
            self.olds.insert(paren, l);
        }
        if let Some(first) = c.ensures.first() {
            let span = self.icx.tok_span(self.icx.a(first.node));
            let l = self.new_local(ret, false, span, "result".to_string(), None);
            self.body.locals[l as usize].node = c.result;
            self.by_node.insert(c.result, l);
            self.result = Some(l);
        }
    }

    /// A clause where it runs: each of its checks ([`stave_sema::temps::conjuncts`]) evaluated
    /// and read in order, each a statement. A false check does not return, so the path that
    /// goes on is the one where every check before it held.
    fn clause(&mut self, cl: u32) {
        for e in stave_sema::temps::conjuncts(&self.icx, cl) {
            if !self.open() {
                return;
            }
            let mark = self.open_stmt(e);
            let v = self.expr(e);
            self.read_here(v, e);
            self.end_stmt_temps(mark);
        }
    }

    /// Returns `op` from the fn at `at`. With `ensures` clauses the value goes to `result`, the
    /// scopes are left, the clauses run in order over the params as the body left them, and
    /// `result` is returned: it is live across the clauses, as is every `old(e)` a clause reads.
    fn leave(&mut self, op: Operand, at: Span, point: Point) {
        let op = self.env_free(op);
        let (span, node) = (op.span, op.node);
        let Some(res) = self.result else {
            self.push(StmtKind::Return(op), span, node);
            self.exit_path(0, TempMark { drops: 0, made: 0, open: 0 }, false, at, point);
            self.terminate(Terminator::Return);
            return;
        };
        let dest = Place::local(res, self.body.locals[res as usize].ty);
        self.push(StmtKind::Assign { dest: dest.clone(), rv: Rvalue::Use(op), init: true }, span, node);
        self.exit_path(0, TempMark { drops: 0, made: 0, open: 0 }, false, at, point);
        let tb = self.tb;
        let clauses = tb.contracts.as_deref().map_or(&[][..], |c| &c.ensures);
        // a clause is built once per return: the bindings of a `match` in it are fresh locals
        // each time
        let first = self.body.locals.len() as LocalId;
        for cl in clauses {
            self.clause(cl.expr);
            self.by_node.retain(|_, l| *l < first);
        }
        if !self.open() {
            return;
        }
        let rop = self.op_of_place(dest, span, node, true);
        self.push(StmtKind::Return(rop), span, node);
        self.terminate(Terminator::Return);
    }

    // ---------- statements ----------

    /// The span of the `}` closing block `b`.
    fn close_span(&self, b: u32) -> Span {
        self.icx.tok_span(self.icx.close(self.icx.a(b)))
    }

    /// The end of a fn or closure body: its block's `}`.
    fn body_end(&mut self, n: u32) -> Span {
        match self.icx.child(n, NodeKind::Block) {
            Some(b) => self.close_span(b),
            None => self.span(n),
        }
    }

    fn block(&mut self, b: u32) {
        self.push_scope();
        for s in self.icx.kids_vec(b) {
            if !self.open() {
                break;
            }
            self.stmt(s);
        }
        let at = self.close_span(b);
        self.pop_scope(Some(at));
    }

    fn stmt(&mut self, s: u32) {
        let icx = self.icx;
        let a = icx.a(s);
        let kids = icx.kids_vec(s);
        let mark = self.open_stmt(s);
        let is = |t: Term| icx.is(a, t);
        if is(Term::KwLet) {
            self.let_stmt(&kids);
        } else if is(Term::KwIf) {
            if let Some(&i) = kids.first() {
                self.if_stmt(i);
            }
        } else if is(Term::KwWhile) {
            if let (Some(&c), Some(&b)) = (kids.first(), kids.get(1)) {
                self.while_stmt(c, b);
            }
        } else if is(Term::KwLoop) {
            if let Some(&b) = kids.first() {
                self.loop_stmt(b);
            }
        } else if is(Term::KwFor) {
            if let Some(&f) = kids.first() {
                self.for_stmt(f);
            }
        } else if is(Term::KwMatch) {
            self.match_(s, &kids, false);
        } else if is(Term::KwReturn) {
            self.return_stmt(s, kids.first().copied());
        } else if is(Term::KwBreak) || is(Term::KwContinue) {
            self.break_continue(s, is(Term::KwBreak));
        } else if is(Term::KwSpawn) {
            if let Some(&b) = kids.first() {
                self.spawn(s, b);
            }
        } else if is(Term::KwScope) {
            if let Some(&b) = kids.first() {
                self.scope_stmt(s, b);
            }
        } else if is(Term::KwUnsafe) {
            if let Some(&b) = kids.iter().find(|&&c| icx.kind(c) == Some(NodeKind::Block)) {
                self.block(b);
            }
        } else if is(Term::KwStrict) || is(Term::KwEmulate) || is(Term::LBrace) {
            if let Some(&b) = kids.first() {
                self.block(b);
            }
        } else if let Some(&e) = kids.first() {
            self.expr_stmt(e);
        }
        if self.open() {
            self.end_stmt_temps(mark);
        } else {
            self.forget_stmt_temps(mark);
        }
    }

    fn let_stmt(&mut self, kids: &[u32]) {
        let icx = self.icx;
        let Some(&pat) = kids.first() else { return };
        let Some(init) = kids.iter().copied().find(|&c| icx.is_expr(c)) else { return };
        let v = self.expr(init);
        if matches!(v, V::Never) || !self.open() {
            return;
        }
        let mut inner = pat;
        loop {
            let a = icx.a(inner);
            if !icx.is(a, Term::LParen) {
                break;
            }
            let close = icx.close(a);
            let sub = icx.kids_vec(inner);
            if sub.len() == 1 && !icx.is(close - 1, Term::Comma) {
                inner = sub[0];
            } else {
                break;
            }
        }
        if icx.is(icx.a(inner), Term::Underscore) {
            if let V::P(p) = &v {
                let span = self.span(init);
                self.read_resolved(p, false, span, init);
            }
            return; // `let _ = e;` (and `let (_) = e;`) moves nothing; a temporary is dropped at the end of the statement
        }
        let Some(p) = self.place_of(v, init) else { return };
        let before = self.cur.map_or(0, |b| self.body.blocks[b as usize].stmts.len());
        self.destructure(pat, p.clone(), Mode::Move, init);
        if self.cur.is_some_and(|b| self.body.blocks[b as usize].stmts.len() == before) {
            let span = self.span(init);
            self.read_resolved(&p, true, span, init);
        }
    }

    fn expr_stmt(&mut self, es: u32) {
        let icx = self.icx;
        let kids = icx.kids_vec(es);
        if kids.len() >= 3 {
            let (lhs, op, rhs) = (kids[0], kids[1], kids[2]);
            let compound = !icx.is(icx.a(op), Term::Eq);
            let lv = self.expr(lhs);
            if !self.assign_root(&lv) {
                let span = self.span(lhs);
                self.body.temp_writes.push((span, stave_diag::spelled(icx.node_text(lhs))));
            }
            if self.in_guard > 0
                && let V::P(p) = &lv
                && !self.guard_reported(p)
            {
                let span = self.span(lhs);
                self.body.guard_effects.push((span, GuardEffect::Assign(p.clone())));
            }
            let Some(lp) = (match lv {
                V::P(p) => Some(p),
                _ => None,
            }) else {
                // an assignment to a `static mut`: the right side is consumed like any other
                let rv = self.expr(rhs);
                if let Some(op) = self.operand(rv, rhs)
                    && op.kind != OpKind::Const
                {
                    let span = op.span;
                    self.push(StmtKind::Read(op), span, rhs);
                }
                return;
            };
            // The place is evaluated before `e` (`=` and `op=` alike): what it read to find its
            // target stays as read until the write.
            let holds = if self.may_write(rhs) {
                let span = self.span(lhs);
                self.hold_resolved(&lp, span, lhs)
            } else {
                Vec::new()
            };
            // `p op= e` is `p = p op e`: the left operand is a copy of `p` read before `e` (the
            // type checker accepts an operator only on operands that are Copy where it is used,
            // E0422), and the write replaces `p`.
            let old = if compound {
                self.read(V::P(lp.clone()), lhs).map(|o| {
                    let at = o.span;
                    self.hold(o, at)
                })
            } else {
                None
            };
            let rv = self.expr(rhs);
            let Some(mut r) = self.operand(rv, rhs) else { return };
            if self.tys.needs_drop(lp.ty) && !lp.has_deref() {
                // the old value's drop below is a statement of its own, and the code reads the
                // right side before it: a move of a place is taken here, so the drop sees the
                // place moved (`x = x` leaves no old value) and is a use of the old value
                // after the move (`x = y` while the old `x` borrows `y` conflicts)
                let whole = self.span(es);
                r = self.hold(r, whole);
            }
            let rv = match old {
                Some(o) => {
                    let user = self.tb.target(icx.a(op)).cloned();
                    match user {
                        Some(Target::Op { .. }) => Rvalue::call(vec![o, r], Flows::None, icx.a(op)),
                        None => Rvalue::Pure(vec![o, r]),
                        Some(_) => {
                            self.disagree("an operator with an unexpected target");
                            Rvalue::Pure(vec![o, r])
                        }
                    }
                }
                None => Rvalue::Use(r),
            };
            let span = self.span(lhs);
            // The value the write replaces is dropped after the right side, before the write: a
            // use of what it borrows. Behind a dereference the assignment itself stands for that
            // drop (it reads its operands first, uses the pointer, and the lock check reads it as
            // the drop).
            if self.tys.needs_drop(lp.ty) {
                if lp.has_deref() {
                    self.note_deep_drop(lp.ty);
                    let head = stave_sema::drops::head(&self.tys.ov, lp.ty);
                    self.body.schedule.add(Row { point: Point::Assign(lhs), owner: Owner::Old, head });
                    if let Some(b) = self.cur {
                        self.due.push((b, Point::Assign(lhs), Owner::Old));
                    }
                } else {
                    self.drop_at(lp.clone(), Point::Assign(lhs), Owner::Old, span, lhs);
                }
            }
            self.push(StmtKind::Assign { dest: lp, rv, init: false }, span, lhs);
            let at = icx.tok_span(icx.a(op));
            self.release_resolved(holds, at);
            return;
        }
        let Some(&e) = kids.first() else { return };
        if let V::P(p) = self.expr(e) {
            let span = self.span(e);
            self.read_resolved(&p, false, span, e);
        }
    }

    /// Whether the target `v` of an assignment (`=` or a compound `op=`) is a place rooted in a
    /// local, a static, or a dereference. Any other target is a part of a value no binding
    /// holds (a call result, a literal, a const, a value `if`): the statement drops it, so
    /// the write would be lost.
    fn assign_root(&self, v: &V) -> bool {
        match v {
            V::P(p) => {
                let l = &self.body.locals[p.local as usize];
                p.has_deref() || !l.temp || l.static_item
            }
            V::Never => true,
            V::Const => false,
        }
    }

    fn if_stmt(&mut self, n: u32) {
        let icx = self.icx;
        let kids = icx.kids_vec(n);
        let (Some(&c), Some(&tb)) = (kids.first(), kids.get(1)) else { return };
        let els = kids.get(2).copied();
        let mark = self.open_stmt(c);
        let cv = self.expr(c);
        self.read_here(cv, c);
        self.end_stmt_temps(mark);
        if !self.open() {
            return;
        }
        let then = self.new_block();
        let join = self.new_block();
        let eb = if els.is_some() { self.new_block() } else { join };
        self.terminate(Terminator::Branch(vec![then, eb]));
        self.switch_to(then);
        self.block(tb);
        self.goto(join);
        if let Some(e) = els {
            self.switch_to(eb);
            if icx.kind(e) == Some(NodeKind::IfStmt) {
                self.if_stmt(e);
            } else {
                self.block(e);
            }
            self.goto(join);
        }
        self.switch_to(join);
    }

    fn while_stmt(&mut self, c: u32, b: u32) {
        let head = self.new_block();
        let body = self.new_block();
        let exit = self.new_block();
        self.goto(head);
        self.switch_to(head);
        let mark = self.open_stmt(c);
        let cv = self.expr(c);
        self.read_here(cv, c);
        self.end_stmt_temps(mark);
        self.terminate(Terminator::Branch(vec![body, exit]));
        self.switch_to(body);
        self.loops.push(LoopCx { head, exit, scopes: self.scopes.len(), temps: self.temp_mark() });
        self.block(b);
        self.goto(head);
        self.loops.pop();
        self.body.loops.push((head, exit, self.body.blocks.len() as BlockId));
        self.switch_to(exit);
    }

    fn loop_stmt(&mut self, b: u32) {
        let body = self.new_block();
        let exit = self.new_block();
        self.goto(body);
        self.switch_to(body);
        self.loops.push(LoopCx { head: body, exit, scopes: self.scopes.len(), temps: self.temp_mark() });
        self.block(b);
        self.goto(body);
        self.loops.pop();
        self.body.loops.push((body, exit, self.body.blocks.len() as BlockId));
        self.switch_to(exit);
    }

    fn break_continue(&mut self, s: u32, is_break: bool) {
        let Some(lp) = self.loops.last() else {
            self.terminate(Terminator::Unreachable);
            return;
        };
        let (target, sc, tm) = (if is_break { lp.exit } else { lp.head }, lp.scopes, lp.temps);
        let at = self.span(s);
        let point = Point::Jump(self.icx.a(s));
        self.exit_path(sc, tm, true, at, point);
        self.goto(target);
    }

    fn return_stmt(&mut self, s: u32, e: Option<u32>) {
        let op = match e {
            Some(e) => {
                let v = self.expr(e);
                match self.operand(v, e) {
                    Some(o) => o,
                    None => return,
                }
            }
            None => self.const_op(s),
        };
        let at = self.span(s);
        let point = Point::Return(self.icx.a(s));
        self.leave(op, at, point);
    }

    // ---------- for ----------

    /// A `for` loop; the iterator it is given (its temporary) is dropped right after it, on
    /// every path out of it (as the lowering's loop slot).
    fn for_stmt(&mut self, f: u32) {
        self.push_scope();
        self.for_loop(f);
        let at = self.span(f);
        self.pop_scope(Some(at));
    }

    fn for_loop(&mut self, f: u32) {
        let icx = self.icx;
        let kids = icx.kids_vec(f);
        let Some(&pat) = kids.first() else { return };
        let Some(iter) = kids.iter().copied().find(|&c| icx.is_expr(c)) else { return };
        let Some(body) = kids.iter().copied().find(|&c| icx.kind(c) == Some(NodeKind::Block)) else { return };
        let tail = kids.iter().copied().find(|&c| icx.kind(c) == Some(NodeKind::TailClause));
        let bind_ty = kids.iter().copied().find(|&c| icx.kind(c) == Some(NodeKind::Type));
        let it_ty = self.nty(iter);
        // the annotated binding type, as the type checker recorded it on the annotation (a `_`
        // pattern binds no local to hold it)
        let bt = bind_ty.map_or(TypeId::NONE, |b| self.nty(b));
        if bind_ty.is_some() && self.tys.is_unknown(bt) {
            self.untyped();
        }
        let vt = match self.tys.kind(bt) {
            TypeKind::Ref { inner, .. } => inner,
            _ => bt,
        };
        // chunk loop or element loop: the type checker's answer, which the lowering reads too
        let chunk = self.tb.is_chunk_loop(f);
        if chunk && !matches!(self.tys.kind(vt), TypeKind::Vector { .. }) {
            self.untyped();
        }
        let chunk_ref = chunk && matches!(self.tys.kind(bt), TypeKind::Ref { .. });
        let chunk_mut = chunk && matches!(self.tys.kind(bt), TypeKind::Ref { mutable: true, .. });
        enum Src {
            Range,
            Elems(Place, Option<DerefKind>),
            Iter(Place, Flows, TypeId),
        }
        let iv = self.expr(iter);
        let src = match self.tb.for_kind(f) {
            // the range is read once, before the first iteration
            Some(ForKind::Range) => {
                self.read_here(iv, iter);
                Src::Range
            }
            // The source is read once, at the head, as the code does: the loop holds a reborrow
            // of the referent to its end (every iteration and the tail), whatever the body then
            // does to the place it was read from. The hold is `&mut` when the loop writes
            // through it (an element loop over a `&mut` source, `&mut` chunks); a loop that only
            // reads a `&mut` source holds a `&`. Of a reference to a Vec the loop holds the
            // elements, whose `ptr` and `len` the head read: the Vec they are inside stays
            // as read to the loop's end.
            Some(kind @ (ForKind::Seq { mutable } | ForKind::VecSeq { mutable })) => {
                let Some(p) = self.place_of(iv, iter) else { return };
                let k = if mutable { DerefKind::Mut } else { DerefKind::Shared };
                let inner = self.tys.deref(p.ty).map_or(TypeId::NONE, |x| x.0);
                let span = self.span(iter);
                let writes = mutable && (!chunk || chunk_mut);
                let seq = p.with(Proj::Deref(k), inner);
                let seq = self.elems_step(seq, matches!(kind, ForKind::VecSeq { .. }));
                let (rv, _) = self.borrow(seq, writes, false, span, iter);
                let V::P(h) = rv else { return };
                Src::Elems(h, Some(if writes { DerefKind::Mut } else { DerefKind::Shared }))
            }
            // an array value (a place is E0219): the loop's temporary
            Some(ForKind::Array) => {
                let Some(op) = self.operand(iv, iter) else { return };
                let V::P(p) = self.put_temp(Rvalue::Use(op), it_ty, iter) else { return };
                // The loop owns the array, as it owns an iterator: what it has not handed out
                // is dropped with the loop's scope, after the locals of a body that is left.
                if let Some(i) = self.temps.iter().rposition(|&t| t == p.local) {
                    self.temps.remove(i);
                    self.past_stmt(p.local);
                    if let Some(s) = self.scopes.last_mut() {
                        s.push(p.local);
                    }
                }
                Src::Elems(p, None)
            }
            // an iterator value or a `&mut` to one
            Some(ForKind::Iter | ForKind::IterMut) => {
                let Some(op) = self.operand(iv, iter) else { return };
                let t = self.temp(it_ty, iter);
                self.past_stmt(t);
                self.body.locals[t as usize].end = Some(TempEnd::Loop);
                self.body.locals[t as usize].mutable = true;
                let span = self.span(iter);
                self.push(
                    StmtKind::Assign { dest: Place::local(t, it_ty), rv: Rvalue::Use(op), init: true },
                    span,
                    iter,
                );
                if let Some(s) = self.scopes.last_mut() {
                    s.push(t);
                }
                let (flows, item) = self.next_of(f);
                // `&mut it` advances `it` through the reference: `next` borrows `*r`, as lowered,
                // so an item it returns borrows `it`, not the loop's reference
                let it = Place::local(t, it_ty);
                let it = match (self.tb.for_kind(f), self.tys.deref(it_ty)) {
                    (Some(ForKind::IterMut), Some((inner, DerefKind::Mut))) => {
                        it.with(Proj::Deref(DerefKind::Mut), inner)
                    }
                    _ => it,
                };
                match flows {
                    Some(fl) => Src::Iter(it, fl, item),
                    None => {
                        self.unsupported("`for` over a type without `next`");
                        return;
                    }
                }
            }
            // no source: the type checker reported it, and a body with an error is not built
            _ => {
                self.unsupported("`for` over a type that is not a `for` source");
                return;
            }
        };
        if !self.open() {
            return;
        }
        let head = self.new_block();
        let bb = self.new_block();
        let exit = self.new_block();
        self.goto(head);
        self.switch_to(head);
        // per-iteration item
        let item: Option<Place> = match &src {
            Src::Range => None,
            Src::Elems(p, dk) => {
                let base = match dk {
                    Some(k) => {
                        let inner = self.tys.deref(p.ty).map_or(TypeId::NONE, |x| x.0);
                        p.with(Proj::Deref(*k), inner)
                    }
                    None => p.clone(),
                };
                let et = self.tys.elem(base.ty);
                Some(base.with(Proj::Index, et))
            }
            Src::Iter(p, flows, item_ty) => {
                let span = self.span(iter);
                let (rv, _) = self.borrow(p.clone(), true, false, span, iter);
                let Some(rop) = self.operand(rv, iter) else { return };
                let opt_ty = self.option_of(*item_ty);
                let call = Rvalue::call(vec![rop], flows.clone(), icx.a(f));
                let res = self.put_temp(call, opt_ty, iter);
                let V::P(rp) = res else { return };
                // The `Option` is taken apart at the head, as the code does: a `Some` hands its
                // payload to the iteration's item (an owner of its own), a `None` holds nothing.
                // It is no owner, so it has no drop: one would drop the item a second time, under
                // the key of the source, which names the iterator.
                if let Some(i) = self.temps.iter().rposition(|&t| t == rp.local) {
                    self.temps.remove(i);
                }
                let Some(some) = self.adt_variant_index(self.tys.sigs.lang.option, "Some") else {
                    self.disagree("`Option` without a `Some` variant");
                    return;
                };
                Some(rp.with(Proj::EnumField(some, 0), *item_ty))
            }
        };
        self.terminate(Terminator::Branch(vec![bb, exit]));
        self.switch_to(bb);
        self.loops.push(LoopCx { head, exit, scopes: self.scopes.len(), temps: self.temp_mark() });
        self.push_scope();
        match (&src, item) {
            (Src::Range, _) => {
                let op = self.const_op(iter);
                let et = match self.tys.kind(it_ty) {
                    TypeKind::Range { elem, .. } => elem,
                    _ => TypeId::NONE,
                };
                if let V::P(p) = self.put_temp(Rvalue::Use(op), et, iter) {
                    self.destructure(pat, p, Mode::Move, iter);
                }
            }
            (Src::Elems(_, _), Some(ep)) if chunk_ref => {
                let span = self.span(pat);
                if let Some(v) = self.chunk_ref_bind(ep, chunk_mut, vt, span, iter) {
                    self.bind_pattern(pat, v, Mode::Move, iter);
                }
            }
            (Src::Elems(_, dk), Some(ep)) => {
                // an element of a reference source is borrowed, annotated or not
                if dk.is_some() && !chunk {
                    let m = matches!(dk, Some(DerefKind::Mut));
                    let span = self.span(iter);
                    let (rv, _) = self.borrow(ep, m, false, span, iter);
                    if let V::P(p) = rv {
                        self.destructure(pat, p, Mode::Move, iter);
                    }
                } else if chunk {
                    // a chunk by value: read the elements, bind a fresh vector
                    let span = self.span(iter);
                    let r = self.op_of_place(ep, span, iter, false);
                    self.push(StmtKind::Read(r), span, iter);
                    let op = self.const_op(iter);
                    if let V::P(p) = self.put_temp(Rvalue::Use(op), bt, iter) {
                        self.destructure(pat, p, Mode::Move, iter);
                    }
                } else {
                    // by value over an owned array (the loop's temporary)
                    let saved = self.owned_elems.replace(ep.local);
                    self.destructure(pat, ep.clone(), Mode::Move, iter);
                    self.owned_elems = saved;
                    if self.open()
                        && self.tys.needs_drop(ep.ty)
                        && !stave_sema::drops::pat_moves(self, pat, ep.ty, stave_sema::drops::Mode::Move)
                    {
                        // an element the pattern only reads is this iteration's value: it is
                        // dropped where the body ends or is left
                        let et = ep.ty;
                        let it = self.temp(et, iter);
                        self.body.locals[it as usize].made = Some(Made::tok(icx.a(f)));
                        let span = self.span(iter);
                        let op = Operand { kind: OpKind::Copy, place: ep, span, node: iter, site: u32::MAX };
                        self.push(
                            StmtKind::Assign { dest: Place::local(it, et), rv: Rvalue::Use(op), init: true },
                            span,
                            iter,
                        );
                        if let Some(s) = self.scopes.last_mut() {
                            s.push(it);
                        }
                    }
                }
            }
            (Src::Iter(..), Some(ip)) => {
                // the item `next` returned is a value of its own, taken out of its `Option`
                let it = self.temp(ip.ty, iter);
                // an iteration's item is named by the `for` token, the source by its expression
                self.body.locals[it as usize].made = Some(Made::tok(icx.a(f)));
                let span = self.span(iter);
                let op = Operand { kind: OpKind::Copy, place: ip.clone(), span, node: iter, site: u32::MAX };
                self.push(
                    StmtKind::Assign { dest: Place::local(it, ip.ty), rv: Rvalue::Use(op), init: true },
                    span,
                    iter,
                );
                self.own_item(pat, it, ip.ty);
                self.destructure(pat, Place::local(it, ip.ty), Mode::Move, iter);
            }
            _ => {}
        }
        self.block(body);
        let at = self.close_span(body);
        self.pop_scope(Some(at));
        self.goto(head);
        self.loops.pop();
        self.body.loops.push((head, exit, self.body.blocks.len() as BlockId));
        self.switch_to(exit);
        if let (Some(tc), Src::Elems(p, dk)) = (tail, &src)
            && self.open()
        {
            // the tail runs for the elements the chunks left over, which may be none: what
            // follows the loop is reached without it too, also when the tail never returns
            let (tail_b, after) = (self.new_block(), self.new_block());
            self.terminate(Terminator::Branch(vec![tail_b, after]));
            self.switch_to(tail_b);
            self.tail_clause(tc, p.clone(), *dk, iter);
            self.goto(after);
            self.switch_to(after);
        }
    }

    /// `tail masked (v, m) { }` (one pass over the remaining elements) / `tail scalar (x) { }`
    /// (a pass per remaining element).
    fn tail_clause(&mut self, tc: u32, src: Place, dk: Option<DerefKind>, iter: u32) {
        let icx = self.icx;
        let kids = icx.kids_vec(tc);
        let Some(b) = kids.iter().copied().find(|&c| icx.kind(c) == Some(NodeKind::Block)) else { return };
        let binds: Vec<u32> =
            kids.iter().copied().filter(|&c| icx.kind(c) == Some(NodeKind::TailBind)).collect();
        // `tail scalar` runs its body once per element left over: a loop, whose passes are
        // iterations (a borrow made in one pass is live in the next if used there). Its `break` /
        // `continue` belong to the enclosing loop.
        let scalar = icx.is(icx.a(tc) + 1, Term::KwScalar);
        let tail_loop = scalar.then(|| {
            let (head, pass, exit) = (self.new_block(), self.new_block(), self.new_block());
            self.goto(head);
            self.switch_to(head);
            self.terminate(Terminator::Branch(vec![pass, exit]));
            self.switch_to(pass);
            (head, exit)
        });
        self.push_scope();
        let base = match dk {
            Some(k) => {
                let inner = self.tys.deref(src.ty).map_or(TypeId::NONE, |x| x.0);
                src.with(Proj::Deref(k), inner)
            }
            None => src,
        };
        let et = self.tys.elem(base.ty);
        let ep = base.with(Proj::Index, et);
        for (i, &tb) in binds.iter().enumerate() {
            let l = self.binding_local(tb);
            let lt = self.body.locals[l as usize].ty;
            let span = self.span(tb);
            if i == 0
                && let TypeKind::Ref { mutable, inner } = self.tys.kind(lt)
            {
                let Some(v) = self.chunk_ref_bind(ep.clone(), mutable, inner, span, iter) else { continue };
                if let Some(op) = self.operand(V::P(v), iter) {
                    self.push(
                        StmtKind::Assign { dest: Place::local(l, lt), rv: Rvalue::Use(op), init: true },
                        span,
                        tb,
                    );
                }
            } else {
                if i == 0 {
                    let r = self.op_of_place(ep.clone(), span, iter, false);
                    self.push(StmtKind::Read(r), span, iter);
                }
                let op = self.const_op(tb);
                self.push(
                    StmtKind::Assign { dest: Place::local(l, lt), rv: Rvalue::Use(op), init: true },
                    span,
                    tb,
                );
            }
        }
        self.block(b);
        let at = self.close_span(b);
        self.pop_scope(Some(at));
        if let Some((head, exit)) = tail_loop {
            self.goto(head);
            self.body.loops.push((head, exit, self.body.blocks.len() as BlockId));
            self.switch_to(exit);
        }
    }

    /// A by-reference chunk binding over element place `ep` (`m`: `&mut`; `vt`: the vector
    /// type), in the binding's block (the innermost scope): the loop's code holds the chunk in a
    /// temporary of that block, loaded from the sequence and, under `&mut`, stored back wherever
    /// the block is left. So the binding borrows that temporary (it dies with the block: the
    /// binding cannot leave it), and the chunk of the sequence stays borrowed (`&mut` under
    /// `&mut`) until the store ([`Builder::end_local`]). Returns the binding's value.
    fn chunk_ref_bind(&mut self, ep: Place, m: bool, vt: TypeId, span: Span, n: u32) -> Option<Place> {
        let (rv, _) = self.borrow(ep, m, false, span, n);
        let V::P(src) = rv else { return None };
        let k = if m { DerefKind::Mut } else { DerefKind::Shared };
        let inner = self.tys.deref(src.ty).map_or(TypeId::NONE, |x| x.0);
        let chunk = src.with(Proj::Deref(k), inner);
        let c = self.new_local(vt, m, span, String::new(), None);
        if let Some(s) = self.scopes.last_mut() {
            s.push(c);
        }
        let op = self.op_of_place(chunk.clone(), span, n, false);
        self.push(StmtKind::Assign { dest: Place::local(c, vt), rv: Rvalue::Use(op), init: true }, span, n);
        self.chunk_temps.insert(c, ChunkWriteBack { chunk, m, node: n });
        let (bv, _) = self.borrow(Place::local(c, vt), m, false, span, n);
        let V::P(b) = bv else { return None };
        Some(b)
    }

    /// Where a reference chunk binding's block is left: a `&mut` chunk is stored back into the
    /// sequence, a `&` one is read there (its loan lasts the block).
    fn chunk_write_back(&mut self, w: ChunkWriteBack, at: Span) {
        if !self.open() {
            return;
        }
        if w.m {
            // the stored lanes hold no borrow: the store is a write through the chunk's loan; the
            // temporary's end (right after) is what conflicts with a binding kept past the block
            let op = self.const_op(w.node);
            self.push(StmtKind::Assign { dest: w.chunk, rv: Rvalue::Use(op), init: false }, at, w.node);
        } else {
            let r = self.op_of_place(w.chunk, at, w.node, false);
            self.push(StmtKind::Read(r), at, w.node);
        }
    }

    fn option_of(&mut self, t: TypeId) -> TypeId {
        let o = self.tys.sigs.lang.option;
        if o.is_none() {
            return TypeId::NONE;
        }
        self.tys.ov.intern(TypeKind::Adt { def: o, args: vec![GArg::Type(t)].into_boxed_slice() })
    }

    fn adt_variant_index(&self, adt: stave_sema::DeclId, name: &str) -> Option<u32> {
        self.tys
            .sigs
            .adt(adt)?
            .variants
            .iter()
            .position(|v| self.tys.prog.strings.get(v.name) == name)
            .map(|i| i as u32)
    }

    /// The flows and item type of the `next` the type checker resolved for `for` loop `f` (never
    /// a lookup by name here: it would see the impls of this body's package only).
    fn next_of(&mut self, f: u32) -> (Option<Flows>, TypeId) {
        let prog = self.tys.prog;
        let Some(Target::Method { method: m, args, .. }) = self.tb.implicit_at(self.icx.a(f)).cloned() else {
            return (None, TypeId::NONE);
        };
        let w = World { prog, sigs: self.tys.sigs };
        let Some((sig, _, self_ty)) = w.method_sig(&m) else { return (None, TypeId::NONE) };
        let ret = self.tys.subst(sig.ret, &args, self_ty);
        let item = self.tys.payload(ret);
        let flows =
            if self.tys.ref_like(ret) { call_flows(self.tys.prog, &self.tys.ov, sig) } else { Flows::None };
        (Some(flows), item)
    }

    // ---------- match ----------

    fn match_(&mut self, n: u32, kids: &[u32], is_expr: bool) -> V {
        let icx = self.icx;
        let Some(&scrut) = kids.first() else { return V::Never };
        let arms = &kids[1..];
        let sv = self.expr(scrut);
        let Some(sp) = self.place_of(sv, scrut) else { return V::Never };
        let touches = arms.iter().any(|&arm| {
            let ak = icx.kids_vec(arm);
            ak.len() >= 3
                || ak.first().is_some_and(|&ap| icx.kids_vec(ap).into_iter().any(|p| self.pat_touches(p)))
        });
        if !touches {
            let sspan = self.span(scrut);
            self.read_resolved(&sp, true, sspan, scrut);
        }
        let rty = if is_expr { self.nty(n) } else { TypeId::NONE };
        let result = if is_expr {
            let t = self.temp(rty, n);
            Some(t)
        } else {
            None
        };
        let join = self.new_block();
        let mut tests: Vec<BlockId> = Vec::new();
        for _ in arms {
            tests.push(self.new_block());
        }
        if tests.is_empty() {
            self.terminate(Terminator::Unreachable);
        } else {
            self.terminate(Terminator::Branch(tests.clone()));
        }
        let mut reached = false;
        for (k, &arm) in arms.iter().enumerate() {
            // [ArmPattern, guard?, body]
            let ak = icx.kids_vec(arm);
            let (Some(&ap), Some(&body)) = (ak.first(), ak.last()) else { continue };
            let alts = icx.kids_vec(ap);
            let guard = if ak.len() >= 3 { Some(ak[1]) } else { None };
            self.switch_to(tests[k]);
            self.push_scope();
            if let Some(g) = guard {
                // the arm's bindings are bound before the guard runs: the scrutinee stays
                // borrowed (shared) for the whole guard, and the bindings are read-only there
                let hold = self.guard_hold(&sp, scrut);
                let gmark = self.guard_binds.len();
                self.bind_alts(&alts, &sp, Mode::Peek, scrut);
                let mark = self.open_stmt(g);
                self.in_guard += 1;
                self.guard_scruts.push(sp.clone());
                let gv = self.expr(g);
                self.read_here(gv, g);
                self.guard_scruts.pop();
                self.in_guard -= 1;
                self.end_stmt_temps(mark);
                if let Some(h) = hold {
                    let span = self.span(g);
                    let r = self.op_of_place(h, span, u32::MAX, false);
                    self.push(StmtKind::Read(r), span, u32::MAX);
                }
                // the guard's view of the bindings ends with it; the arm binds them again. A
                // guard only reads (E0505), so nothing it made can hold a borrow of them
                for b in self.guard_binds.split_off(gmark) {
                    self.by_node.remove(&b);
                }
                let ok = self.new_block();
                let mut next: Vec<BlockId> = vec![ok];
                next.extend_from_slice(&tests[k + 1..]);
                self.terminate(Terminator::Branch(next));
                self.switch_to(ok);
            }
            self.arm_scrut = arms.len() > 1 || guard.is_some();
            self.bind_alts(&alts, &sp, Mode::Move, scrut);
            self.arm_scrut = false;
            if is_expr {
                let mark = self.open_stmt(body);
                let v = self.expr(body);
                if let (Some(op), Some(t)) = (self.operand(v, body), result) {
                    let span = self.span(body);
                    self.push(
                        StmtKind::Assign { dest: Place::local(t, rty), rv: Rvalue::Use(op), init: true },
                        span,
                        body,
                    );
                }
                self.end_stmt_temps(mark);
            } else {
                self.block(body);
            }
            let at = self.span(arm);
            self.pop_scope_or_truncate(at);
            if self.open() {
                reached = true;
            }
            self.goto(join);
        }
        self.switch_to(join);
        if !reached {
            self.terminate(Terminator::Unreachable);
            return V::Never;
        }
        match result {
            Some(t) => {
                if self.tys.needs_drop(rty) {
                    self.temps.push(t);
                }
                V::P(Place::local(t, rty))
            }
            None => V::Const,
        }
    }

    fn pop_scope_or_truncate(&mut self, at: Span) {
        if self.open() {
            self.pop_scope(Some(at));
        } else {
            self.scopes.pop();
        }
    }

    /// Binds the alternatives `alts` of an arm's pattern against `src`. An or-pattern is a
    /// branch to one block per alternative: each binds the arm's locals, then they meet again.
    fn bind_alts(&mut self, alts: &[u32], src: &Place, mode: Mode, n: u32) {
        if let [p] = alts {
            self.destructure(*p, src.clone(), mode, n);
            return;
        }
        if !self.open() {
            return;
        }
        let blocks: Vec<BlockId> = alts.iter().map(|_| self.new_block()).collect();
        let meet = self.new_block();
        self.terminate(Terminator::Branch(blocks.clone()));
        for (&p, &b) in alts.iter().zip(&blocks) {
            self.switch_to(b);
            self.destructure(p, src.clone(), mode, n);
            self.goto(meet);
        }
        self.switch_to(meet);
    }

    /// Whether matching pattern `p` reads or binds anything in MIR (guards, literals, variants,
    /// constants, or named bindings).
    fn pat_touches(&mut self, p: u32) -> bool {
        let mut stack = vec![p];
        let icx = self.icx;
        while let Some(q) = stack.pop() {
            let a = icx.a(q);
            if icx.is(a, Term::Underscore) {
                continue;
            }
            if icx.is(a, Term::KwMut) {
                return true;
            }
            let kids = icx.kids_vec(q);
            if kids.first().is_some_and(|&l0| icx.kind(l0) == Some(NodeKind::Literal)) {
                return true;
            }
            if icx.is(a, Term::LParen) {
                stack.extend(kids);
                continue;
            }
            if !icx.is(a, Term::Ident) {
                return true;
            }
            let e = icx.chain_end(a);
            let has_paren = icx.is(e + 1, Term::LParen);
            let has_rec = icx.is(e + 1, Term::DotLBrace);
            if e == a && !has_paren && !has_rec {
                return true;
            }
            if !matches!(
                pat_target(
                    &icx,
                    self.tys.sigs,
                    |t| match self.tys.kind(t) {
                        TypeKind::Adt { def, .. } => Some(*def),
                        _ => None,
                    },
                    q,
                ),
                Some(PatTarget::Struct(_))
            ) {
                return true;
            }
            if has_rec {
                for fp in kids {
                    if icx.kind(fp) != Some(NodeKind::FieldPat) {
                        continue;
                    }
                    match icx.child(fp, NodeKind::Pattern) {
                        Some(sub_p) => stack.push(sub_p),
                        None => return true,
                    }
                }
            } else if has_paren {
                stack.extend(kids);
            }
        }
        false
    }

    /// Binds a whole pattern `p` against place `src`. A pattern that binds a non-Copy part of
    /// `src` by value takes the whole value apart: its parts are read into the bindings, then
    /// `src` moves as one value (the parts it does not bind end there), so `src` itself must be
    /// a value that may move whole.
    fn destructure(&mut self, p: u32, src: Place, mode: Mode, n: u32) {
        // where a temporary scrutinee is on its statement's drop list
        let pos = if src.proj.is_empty() { self.temps.iter().rposition(|&t| t == src.local) } else { None };
        let saved = self.destr.replace((src.proj.len(), false));
        self.bind_pattern(p, src.clone(), mode, n);
        let took = self.destr.take().is_some_and(|(_, took)| took);
        self.destr = saved;
        if took && self.open() {
            let span = self.span(n);
            // the parts the pattern does not bind are dropped here, in the schedule's order
            if mode == Mode::Move {
                let parts = stave_sema::drops::ignored_parts(self, p, src.ty);
                for (k, path) in parts.into_iter().enumerate() {
                    let mut part = src.clone();
                    for st in path {
                        let pr = match st.variant {
                            Some(v) => Proj::EnumField(v, st.field),
                            None => Proj::Field(st.field),
                        };
                        part = part.with(pr, st.ty);
                    }
                    if self.tys.needs_drop(part.ty) {
                        let at = self.span(p);
                        self.drop_at(part, Point::Bind(p), Owner::Part(k as u32), at, p);
                    }
                }
            }
            let op = self.op_of_place(src.clone(), span, n, true);
            self.push(StmtKind::Read(op), span, n);
        }
        // A temporary scrutinee the pattern moved stays on the statement's drop list: another
        // arm may leave it whole (the drop of a moved value does nothing). One an arm's name
        // took whole has nothing left on this path: its storage ends here, so what it borrowed
        // is the binding's from here on, and the drop at the statement's end uses nothing.
        if let Some(i) = pos
            && !self.temps.contains(&src.local)
            && (took || self.arm_scrut)
        {
            self.temps.insert(i.min(self.temps.len()), src.local);
            if !took && self.open() {
                let span = self.span(n);
                self.push(StmtKind::StorageDead(src.local), span, u32::MAX);
            }
        }
    }

    /// The value a `for` iteration is given (`it`, of type `ty`) is the iteration's own: unless
    /// the loop's pattern moves it, it is dropped where the body ends or is left.
    fn own_item(&mut self, pat: u32, it: LocalId, ty: TypeId) {
        if self.tys.needs_drop(ty)
            && !stave_sema::drops::pat_moves(self, pat, ty, stave_sema::drops::Mode::Move)
            && let Some(s) = self.scopes.last_mut()
        {
            s.push(it);
        }
    }

    /// Binds pattern `p` against place `src` (by move, by reference after peeling references,
    /// or reads only); refutable sub-patterns read the tested place.
    fn bind_pattern(&mut self, p: u32, src: Place, mode: Mode, n: u32) {
        if !self.open() {
            return;
        }
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.unsupported("pattern nesting too deep");
            self.depth -= 1;
            return;
        }
        self.bind_pattern_in(p, src, mode, n);
        self.depth -= 1;
    }

    fn peel(&mut self, mut p: Place, mut mode: Mode) -> (Place, Mode) {
        for _ in 0..1000 {
            match self.tys.kind(p.ty) {
                TypeKind::Ref { mutable, inner } => {
                    let k = if mutable { DerefKind::Mut } else { DerefKind::Shared };
                    p = p.with(Proj::Deref(k), inner);
                    mode = match mode {
                        Mode::Move => Mode::Ref(mutable),
                        Mode::Ref(m) => Mode::Ref(m && mutable),
                        Mode::Peek => Mode::Peek,
                    };
                }
                _ => break,
            }
        }
        (p, mode)
    }

    fn test_read(&mut self, p: &Place, n: u32) {
        let span = self.span(n);
        let r = self.op_of_place(p.clone(), span, n, false);
        self.push(StmtKind::Read(r), span, n);
    }

    fn bind_pattern_in(&mut self, p: u32, src: Place, mode: Mode, n: u32) {
        let icx = self.icx;
        let a = icx.a(p);
        if icx.is(a, Term::Underscore) {
            return;
        }
        if icx.is(a, Term::KwMut) {
            self.bind_name(p, src, mode);
            return;
        }
        let kids = icx.kids_vec(p);
        if let Some(&l0) = kids.first()
            && icx.kind(l0) == Some(NodeKind::Literal)
        {
            let (dp, _) = self.peel(src, mode);
            self.test_read(&dp, p);
            return;
        }
        if icx.is(a, Term::LParen) {
            let close = icx.close(a);
            if kids.len() == 1 && !icx.is(close - 1, Term::Comma) {
                self.bind_pattern(kids[0], src, mode, n);
                return;
            }
            let (dp, pm) = self.peel(src, mode);
            for (i, &k) in kids.iter().enumerate() {
                let et = self.tys.field_ty(dp.ty, 0, i as u32);
                let sub = dp.with(Proj::Field(i as u32), et);
                self.bind_pattern(k, sub, pm, n);
            }
            return;
        }
        if !icx.is(a, Term::Ident) {
            self.disagree("a pattern of no known form");
            return;
        }
        let e = icx.chain_end(a);
        let has_paren = icx.is(e + 1, Term::LParen);
        let has_rec = icx.is(e + 1, Term::DotLBrace);
        if e == a && !has_paren && !has_rec {
            self.bind_name(p, src, mode);
            return;
        }
        let Some(target) = pat_target(
            &icx,
            self.tys.sigs,
            |t| match self.tys.kind(t) {
                TypeKind::Adt { def, .. } => Some(*def),
                _ => None,
            },
            p,
        ) else {
            self.disagree(if icx.uses(p).last().is_none() {
                "a pattern whose path names no declaration"
            } else {
                "a pattern whose declaration is no struct, variant, or constant"
            });
            return;
        };
        let (dp, pm) = self.peel(src, mode);
        match target {
            PatTarget::Variant { .. } | PatTarget::Struct(_) => {
                let is_variant = matches!(target, PatTarget::Variant { .. });
                let vi = match target {
                    PatTarget::Variant { index, .. } => index,
                    _ => 0,
                };
                if is_variant {
                    self.test_read(&dp, p);
                }
                let sub = |s: &mut Self, fi: u32| -> Place {
                    let ft = s.tys.field_ty(dp.ty, vi, fi);
                    if is_variant {
                        dp.with(Proj::EnumField(vi, fi), ft)
                    } else {
                        dp.with(Proj::Field(fi), ft)
                    }
                };
                if has_rec {
                    let TypeKind::Adt { def, .. } = self.tys.kind(dp.ty) else {
                        self.disagree("a struct pattern over a value of no struct or enum type");
                        return;
                    };
                    let names: Vec<String> = self
                        .tys
                        .sigs
                        .adt(def)
                        .and_then(|ad| ad.variants.get(vi as usize))
                        .map(|v| {
                            v.fields.iter().map(|f| self.tys.prog.strings.get(f.name).to_string()).collect()
                        })
                        .unwrap_or_default();
                    for fp in kids {
                        if icx.kind(fp) != Some(NodeKind::FieldPat) {
                            continue;
                        }
                        let name = icx.tok_str(icx.a(fp));
                        let Some(fi) = names.iter().position(|x| x == name) else {
                            self.disagree("a field pattern naming no field of its type");
                            continue;
                        };
                        let sp = sub(self, fi as u32);
                        match icx.child(fp, NodeKind::Pattern) {
                            Some(sub_p) => self.bind_pattern(sub_p, sp, pm, n),
                            None => self.bind_name(fp, sp, pm),
                        }
                    }
                } else if has_paren {
                    for (fi, &k) in kids.iter().enumerate() {
                        let sp = sub(self, fi as u32);
                        self.bind_pattern(k, sp, pm, n);
                    }
                }
            }
            PatTarget::Const(_) => self.test_read(&dp, p),
        }
    }

    /// A shared loan of the scrutinee `sp` for a guard, in a temporary (read at the guard's end).
    fn guard_hold(&mut self, sp: &Place, scrut: u32) -> Option<Place> {
        if !self.open() {
            return None;
        }
        let span = self.span(scrut);
        let ty = self.tys.ov.mk_ref(false, sp.ty);
        let loan = self.new_loan(sp, false, span, scrut, false);
        let t = self.new_local(ty, false, span, String::new(), Some(scrut));
        let rv = Rvalue::Ref { place: sp.clone(), mutable: false, loan };
        self.push(StmtKind::Assign { dest: Place::local(t, ty), rv, init: true }, span, u32::MAX);
        Some(Place::local(t, ty))
    }

    /// A guard's view of binding `b`: a read-only local (not in any scope: it is never dropped,
    /// and its storage ends with the guard) holding the bound value, or a shared borrow for a binding by reference. Every alternative
    /// of an or-pattern binds the one guard local of the first alternative's binding.
    fn bind_guard_name(&mut self, b: u32, src: Place) {
        let icx = self.icx;
        let span = match icx.res.binding(BindingRef { node: b }) {
            Some(x) => icx.tok_span(x.token),
            None => icx.node_span(b),
        };
        let first = icx.res.canonical(b);
        let ty = self.tb.local(BindingRef { node: first }).unwrap_or(TypeId::NONE);
        let g = match self.by_node.get(&first) {
            Some(&g) if first != b && self.guard_binds.contains(&first) => g,
            _ => {
                let g = self.new_local(ty, false, span, String::new(), None);
                self.body.locals[g as usize].guard = true;
                self.body.locals[g as usize].node = first;
                self.by_node.insert(first, g);
                self.guard_binds.push(first);
                g
            }
        };
        let by_ref = ty != src.ty && matches!(self.tys.kind(ty), TypeKind::Ref { .. });
        // The type checker's answer to "takes a non-Copy value by value", which the code reads
        // too: such a name is a copy of its part from before the guard. Only a `Frozen` type
        // keeps the copy and the part equal until the guard ends.
        if first == b
            && self.tb.binds_by_move(b)
            && let Some(why) = self.tys.not_frozen(ty)
        {
            self.body.guard_effects.push((span, GuardEffect::Bind(Place::local(g, ty), why)));
        }
        let rv = if by_ref {
            let loan = self.new_loan(&src, false, span, b, false);
            Rvalue::Ref { place: src, mutable: false, loan }
        } else {
            Rvalue::Use(self.op_of_place(src, span, b, false))
        };
        self.push(StmtKind::Assign { dest: Place::local(g, ty), rv, init: true }, span, b);
    }

    fn bind_name(&mut self, b: u32, src: Place, mode: Mode) {
        if mode == Mode::Peek {
            self.bind_guard_name(b, src);
            return;
        }
        let l = self.binding_local(b);
        let lt = self.body.locals[l as usize].ty;
        let span = match self.icx.res.alias(b).and(self.icx.res.binding(BindingRef { node: b })) {
            Some(x) => self.icx.tok_span(x.token),
            None => self.body.locals[l as usize].span,
        };
        match mode {
            Mode::Peek => {}
            Mode::Move => {
                let top = self.destr.as_ref().map(|d| d.0);
                let op = match top {
                    // a part of the value a pattern takes apart: read here, the whole value
                    // moves once the pattern is bound
                    Some(top) if src.proj.len() > top => {
                        // the type checker's answer, which the lowering reads too
                        let by_value = self.tb.binds_by_move(b);
                        if by_value == self.tys.is_copy(src.ty) {
                            self.body
                                .internal
                                .get_or_insert("a binding whose value is Copy for one stage only");
                        }
                        let why = if by_value { self.move_out(&src, true) } else { None };
                        match why {
                            Some(why) => self.body.bad_moves.push((src.clone(), span, why)),
                            // a pattern names each part once, so this binding is its one owner
                            None if by_value => {
                                if let Some(d) = self.destr.as_mut() {
                                    d.1 = true;
                                }
                            }
                            None => {}
                        }
                        Operand { kind: OpKind::Copy, place: src, span, node: b, site: u32::MAX }
                    }
                    _ => self.op_of_place(src, span, b, true),
                };
                self.push(
                    StmtKind::Assign { dest: Place::local(l, lt), rv: Rvalue::Use(op), init: true },
                    span,
                    b,
                );
            }
            Mode::Ref(m) => {
                let loan = self.new_loan(&src, m, span, b, false);
                self.push(
                    StmtKind::Assign {
                        dest: Place::local(l, lt),
                        rv: Rvalue::Ref { place: src, mutable: m, loan },
                        init: true,
                    },
                    span,
                    b,
                );
            }
        }
    }

    // ---------- closures and spawn ----------

    /// Builds a nested body over node range of `n` (params `params`, body block `blk`); returns the
    /// capture list (outer local, mutated).
    fn nested(&mut self, n: u32, blk: u32, params: Option<u32>, is_closure: bool) -> Vec<(LocalId, bool)> {
        let lo = self.icx.ast.descendants(n).start;
        let icx = self.icx;
        let tb = self.tb;
        let mut nb = Builder::new(icx, tb, self.tys, Some((lo, n)));
        nb.body.ret = if is_closure { RetCheck::LocalsOnly } else { RetCheck::None };
        nb.depth = self.depth;
        nb.closure_span = Some(icx.tok_span(icx.a(n)));
        nb.infos = self.infos.clone();
        nb.make_envs(self.infos.iter().position(|c| c.node == n).map(|i| i as u32), n);
        nb.guard_binds = self.guard_binds.clone();
        nb.in_guard = self.in_guard;
        nb.push_scope();
        if let Some(ps) = params {
            for (i, p) in icx.kids_vec(ps).into_iter().enumerate() {
                let ty = tb.local(BindingRef { node: p }).unwrap_or(TypeId::NONE);
                let l = nb.new_local(ty, false, icx.tok_span(icx.a(p)), String::new(), None);
                nb.body.locals[l as usize].param = Some(i as u32);
                nb.body.locals[l as usize].node = p;
                nb.by_node.insert(p, l);
                if let Some(s) = nb.scopes.last_mut() {
                    s.push(l);
                }
            }
        }
        nb.block(blk);
        nb.end_of_body(n);
        let caps = std::mem::take(&mut nb.captures);
        let mut inner = nb.finish();
        inner.at = Some(icx.tok_span(icx.a(n)));
        // the capture analysis (stave-sema) decides the list and the modes, which the thread rules
        // read too: a capture the CFG writes, mutably borrows, or activates while the analysis
        // holds it by `&`, or one the analysis does not list, means the two disagree, and the
        // body is not known to be checked
        let info = self.infos.iter().find(|c| c.node == n).cloned();
        let mut out = Vec::new();
        let mut seen: Vec<u32> = Vec::new();
        let mut disagree: Option<&'static str> = None;
        if let Some(info) = &info {
            for cap in &info.captures {
                let cl = caps.iter().find(|c| c.0 == cap.binding).map(|c| c.1);
                let mutated = cap.mode == stave_sema::closures::CaptureMode::RefMut;
                if let Some(cl) = cl {
                    if !mutated && mutates(&inner, cl) {
                        disagree.get_or_insert("a capture held by `&` is mutated");
                    }
                    inner.locals[cl as usize].capture_mut = mutated;
                }
                if let Some(ol) = self.local_of(Res::Local(BindingRef { node: cap.binding })) {
                    out.push((ol, mutated));
                    seen.push(cap.binding);
                }
            }
        }
        for (bnode, cl) in caps {
            if seen.contains(&bnode) {
                continue;
            }
            disagree.get_or_insert("a capture missing from the capture analysis");
            inner.locals[cl as usize].capture_mut = true;
            if let Some(ol) = self.local_of(Res::Local(BindingRef { node: bnode })) {
                out.push((ol, true));
            }
        }
        if let Some(why) = disagree.or(inner.internal) {
            self.body.internal.get_or_insert(why);
        }
        if inner.unsupported.is_some() {
            self.unsupported("nested body");
        }
        self.body.nested.push(inner);
        out
    }

    /// The capture loans of a closure or spawn at node `n`, aggregated into one temporary.
    fn capture_value(&mut self, caps: Vec<(LocalId, bool)>, ty: TypeId, n: u32) -> V {
        let ops = self.capture_ops(caps, n);
        self.put_temp(Rvalue::Agg(ops), ty, n)
    }

    /// One capture loan per captured local, created at node `n`.
    fn capture_ops(&mut self, caps: Vec<(LocalId, bool)>, n: u32) -> Vec<Operand> {
        let span = self.span(n);
        let mut ops = Vec::new();
        for (l, m) in caps {
            let lt = self.body.locals[l as usize].ty;
            // a capture's mutation is reported where the closure body makes it
            let effects = self.body.guard_effects.len();
            let (v, _) = self.borrow(Place::local(l, lt), m, false, span, n);
            if let Some(last) = self.body.loans.last_mut() {
                last.capture = true;
            }
            if let Some(op) = self.operand(v, n) {
                ops.push(op);
            }
            self.body.guard_effects.truncate(effects);
        }
        ops
    }

    fn closure(&mut self, n: u32) -> V {
        let icx = self.icx;
        let Some(blk) = icx.child(n, NodeKind::Block) else {
            return self.no_value("a closure without a block");
        };
        let caps = self.nested(n, blk, icx.child(n, NodeKind::Params), true);
        let ty = self.nty(n);
        let mut ops = self.capture_ops(caps, n);
        ops.extend(self.env_loan(n));
        self.put_temp(Rvalue::Agg(ops), ty, n)
    }

    /// The environments of the closure literals this body evaluates: those whose directly
    /// enclosing body is `parent` (the info index of this nested body, `None` for the fn) and
    /// that have captures, as the capture analysis lowering reads to make the slot lists them.
    /// All are made before the body is built, so every call in it knows every environment loan.
    /// The loans are made at the end of body `n`, where the frame holding the environment ends:
    /// after every other loan, so a returned value that also borrows a local or a capture is
    /// reported as that borrow (E0512 picks the first loan).
    fn make_envs(&mut self, parent: Option<u32>, n: u32) {
        let infos = self.infos.clone();
        let ty = self.tys.ov.intern(TypeKind::Tuple(Box::new([])));
        let end = self.body_end(n);
        for c in infos.iter() {
            if c.kind != stave_sema::closures::ClosureKind::Literal
                || c.parent != parent
                || c.captures.is_empty()
            {
                continue;
            }
            let fn_tok = self.icx.tok_span(c.token);
            let local = self.new_local(ty, false, fn_tok, String::new(), None);
            self.body.locals[local as usize].env = true;
            self.body.locals[local as usize].node = c.node;
            let place = Place::local(local, ty);
            let loan = self.new_loan(&place, false, end, c.node, false);
            let inner = place.with(Proj::Deref(DerefKind::Shared), ty);
            let passive = self.new_loan(&inner, false, end, c.node, false);
            self.envs.push(EnvSlot { node: c.node, local, loan, passive });
        }
    }

    /// The loan of the environment of closure literal `n` ([`Local::env`]) if it has one.
    fn env_loan(&mut self, n: u32) -> Option<Operand> {
        let e = *self.envs.iter().find(|e| e.node == n)?;
        if !self.open() {
            return None;
        }
        let place = Place::local(e.local, self.body.locals[e.local as usize].ty);
        let ty = self.tys.ov.mk_ref(false, place.ty);
        let span = self.span(n);
        let t = self.new_local(ty, false, span, String::new(), Some(n));
        let rv = Rvalue::Ref { place, mutable: false, loan: e.loan };
        self.push(StmtKind::Assign { dest: Place::local(t, ty), rv, init: true }, span, n);
        self.operand(V::P(Place::local(t, ty)), n)
    }

    /// Returned operand `op` without environment loans where its type cannot reach a fn value
    /// ([`Self::drop_env`]); a part of a local is copied out first, so the local keeps them.
    fn env_free(&mut self, op: Operand) -> Operand {
        let ty = op.place.ty;
        if op.kind == OpKind::Const
            || self.envs.is_empty()
            || !self.tys.ref_like(ty)
            || self.tys.may_hold_fn(ty)
        {
            return op;
        }
        if op.place.proj.is_empty() {
            self.drop_env(op.place.local, ty, op.span);
            return op;
        }
        let l = self.new_local(ty, false, op.span, String::new(), None);
        let dest = Place::local(l, ty);
        let span = op.span;
        self.push(StmtKind::Assign { dest: dest.clone(), rv: Rvalue::Use(op), init: true }, span, u32::MAX);
        self.drop_env(l, ty, span);
        Operand { kind: OpKind::Copy, place: dest, span, node: u32::MAX, site: u32::MAX }
    }

    /// Local `l` of type `ty` holds a value that cannot be or reach a fn value, so nothing in it
    /// points to a closure environment: only a fn value does, no expression names an
    /// environment, and what a body reaches through a capture is the captured place, which its
    /// capture loan borrows. Each environment loan in the origin set is swapped for that
    /// environment's passive loan (an activation), so a borrow made by a call of a closure of
    /// this body may leave the body as far as the capture loans it holds allow (E0512, E0513).
    fn drop_env(&mut self, l: LocalId, ty: TypeId, at: Span) {
        if self.envs.is_empty() || !self.tys.ref_like(ty) || self.tys.may_hold_fn(ty) {
            return;
        }
        for e in self.envs.clone() {
            self.push(StmtKind::Activate { local: l, reserved: e.loan, active: e.passive }, at, u32::MAX);
        }
    }

    fn scope_stmt(&mut self, s: u32, b: u32) {
        self.push_scope();
        // the join local starts empty on every entry; each spawn adds its capture loans
        let sspan = self.span(s);
        let j = self.new_local(TypeId::NONE, false, sspan, String::new(), Some(s));
        self.body.locals[j as usize].node = s;
        self.body.joins.push((j, sspan));
        let init =
            StmtKind::Assign { dest: Place::local(j, TypeId::NONE), rv: Rvalue::Agg(Vec::new()), init: true };
        self.push(init, sspan, u32::MAX);
        self.joins.push((self.scopes.len(), j));
        let (entry, first_block, first_loop) = (self.cur, self.body.blocks.len(), self.body.loops.len());
        for st in self.icx.kids_vec(b) {
            if !self.open() {
                break;
            }
            self.stmt(st);
        }
        self.joins.pop();
        let span = self.close_span(b);
        self.hold_spawns(j, sspan, entry, first_block, first_loop);
        // the join point: every spawn's captures stay borrowed until here
        self.join_read(j, span, s);
        self.pop_scope(Some(span));
    }

    /// The threads of a `scope` run until its join, so their capture loans stay live on every path
    /// through the body after the spawn, also on one that never reaches the join: a path that
    /// stops (a block closed by a `-> never` call, a trap, a `match` without a reachable arm) uses
    /// the join local where it stops, and a path that stays in the body for ever (a loop inside it
    /// whose head reaches no exit) uses it on each edge back to the loop's head. A path that leaves the body
    /// (its end, `break`, `continue`, `return`, `?`) joins there. The use is no join: a read of the
    /// join local is one ([`crate::locks`]), so the local is assigned to itself. The use is at
    /// `at`, the `scope` statement's span, which no join has: a conflict with it names the thread
    /// at its `spawn` (E0501 case `thread`). The body's blocks are `entry` and those from index
    /// `blocks` on; its loops, those from index `loops` on.
    fn hold_spawns(&mut self, j: LocalId, at: Span, entry: Option<BlockId>, blocks: usize, loops: usize) {
        // a loop whose exit its head reaches is left on some path, which then reaches a join or
        // another of these uses: only a loop that is never left needs one
        let heads: Vec<BlockId> = self.body.loops[loops..]
            .iter()
            .filter(|&&(head, exit, _)| !self.reaches(head, exit))
            .map(|l| l.0)
            .collect();
        let jp = Place::local(j, self.body.locals[j as usize].ty);
        let made = entry.into_iter().chain(blocks as BlockId..self.body.blocks.len() as BlockId);
        for b in made {
            if Some(b) == self.cur {
                continue;
            }
            let blk = &mut self.body.blocks[b as usize];
            let stops = matches!(blk.term, Terminator::Unreachable);
            if stops || blk.term.succs().iter().any(|s| heads.contains(s)) {
                let op = Operand {
                    kind: OpKind::Copy,
                    place: jp.clone(),
                    span: at,
                    node: u32::MAX,
                    site: u32::MAX,
                };
                let kind = StmtKind::Assign { dest: jp.clone(), rv: Rvalue::Use(op), init: true };
                blk.stmts.push(Stmt { kind, span: at, node: u32::MAX });
            }
        }
    }

    /// Whether block `to` is reachable from block `from` along CFG edges.
    fn reaches(&self, from: BlockId, to: BlockId) -> bool {
        let mut seen = vec![false; self.body.blocks.len()];
        let mut work = vec![from];
        while let Some(b) = work.pop() {
            if b == to {
                return true;
            }
            if std::mem::replace(&mut seen[b as usize], true) {
                continue;
            }
            work.extend_from_slice(self.body.blocks[b as usize].term.succs());
        }
        false
    }

    fn spawn(&mut self, s: u32, b: u32) {
        let caps = self.nested(s, b, None, false);
        let Some(&(_, j)) = self.joins.last() else {
            let _ = self.capture_value(caps, TypeId::NONE, s);
            return;
        };
        // a field write unions into the join local's origins: the threads of earlier spawns
        // (earlier iterations of a loop too) keep their loans
        let ops = self.capture_ops(caps, s);
        let dest = Place { local: j, proj: vec![Proj::Field(0)], ty: TypeId::NONE };
        let span = self.span(s);
        self.push(StmtKind::Assign { dest, rv: Rvalue::Agg(ops), init: true }, span, s);
    }

    // ---------- expressions ----------

    fn coercion_of(&self, n: u32) -> Option<Coercion> {
        self.tb.coercion(n).cloned()
    }

    fn expr(&mut self, n: u32) -> V {
        if !self.open() {
            return V::Never;
        }
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.depth -= 1;
            self.unsupported("expression nesting too deep");
            self.terminate(Terminator::Unreachable);
            return V::Never;
        }
        let v = self.expr_node(n);
        let v = match self.coercion_of(n) {
            Some(co) => self.coerce(v, &co, n),
            None => v,
        };
        self.depth -= 1;
        if self.open() && self.tys.is_never(self.nty(n)) {
            self.terminate(Terminator::Unreachable);
            return V::Never;
        }
        v
    }

    fn coerce(&mut self, v: V, c: &Coercion, n: u32) -> V {
        match c {
            Coercion::MutToShared
            | Coercion::Reborrow
            | Coercion::ArrayToSlice(_)
            | Coercion::Unalign(_)
            | Coercion::StringToStr(_) => {
                // The type checker says whether the reference is reborrowed, and how. One it
                // does not reborrow is the value as it stands: copied (`&`) or moved (`&mut`)
                // where the value is used.
                let Some(m) = c.reborrow() else { return v };
                let Some(p) = self.place_of(v, n) else { return V::Never };
                let Some((inner, k)) = self.tys.deref(p.ty) else { return V::P(p) };
                if k == DerefKind::Raw {
                    return V::P(p);
                }
                let span = self.span(n);
                // the value is a temporary just made by a borrow expression
                let whole = match self.cur.and_then(|b| self.body.blocks[b as usize].stmts.last()) {
                    Some(Stmt {
                        kind: StmtKind::Assign { dest, rv: Rvalue::Ref { loan, .. }, .. }, ..
                    }) if p.proj.is_empty()
                        && dest.proj.is_empty()
                        && dest.local == p.local
                        && self.body.locals[p.local as usize].temp =>
                    {
                        Some(*loan)
                    }
                    _ => None,
                };
                let before = self.body.loans.len();
                let v = self.borrow(p.with(Proj::Deref(k), inner), m, false, span, n).0;
                if let Some(l) = self.body.loans.get_mut(before) {
                    l.whole = whole;
                }
                v
            }
            Coercion::FmtToStr => {
                let Some(p) = self.place_of(v, n) else { return V::Never };
                let span = self.span(n);
                self.borrow(p, false, false, span, n).0
            }
            // a fn item is already a constant; a closure or fn value whose type changes keeps
            // what it borrows
            Coercion::FnItem | Coercion::NeverToAny => v,
        }
    }

    fn expr_node(&mut self, n: u32) -> V {
        let Some(k) = self.icx.kind(n) else { return self.no_value("an expression without a node") };
        match k {
            NodeKind::IfExpr => self.if_expr(n),
            NodeKind::MatchExpr => {
                let kids = self.icx.kids_vec(n);
                self.match_(n, &kids, true)
            }
            NodeKind::RangeExpr | NodeKind::CmpExpr => self.pure_kids(n),
            NodeKind::OrExpr | NodeKind::AndExpr => self.logic(n),
            NodeKind::BitOr
            | NodeKind::BitXor
            | NodeKind::BitAnd
            | NodeKind::Shift
            | NodeKind::Add
            | NodeKind::Mul => self.binary(n),
            NodeKind::Cast => {
                let kids = self.icx.kids_vec(n);
                let Some(&first) = kids.first() else { return V::Const };
                let v = self.expr(first);
                let ty = self.nty(n);
                let Some(&first_tn) = kids.get(1) else {
                    let Some(op) = self.operand(v, first) else { return V::Never };
                    return self.put_temp(Rvalue::Pure(vec![op]), ty, n);
                };
                let first_ty = self.nty(first_tn);
                if first_ty.is_none() {
                    return self.no_value("a cast step without a type");
                }
                let any_mut = kids[1..]
                    .iter()
                    .any(|&k| matches!(self.tys.kind(self.nty(k)), TypeKind::Ptr { mutable: true, .. }));
                // A non-temporary `&mut T` place whose first cast step targets a raw pointer is a
                // reborrow (`&mut *place` unless it reaches `&` with no `*mut` step, where it reads).
                if let V::P(p) = &v
                    && matches!(self.tys.kind(first_ty), TypeKind::Ptr { .. })
                    && let Some((inner, DerefKind::Mut)) = self.tys.deref(p.ty)
                    && !(p.proj.is_empty() && self.body.locals.get(p.local as usize).is_some_and(|l| l.temp))
                {
                    let target = p.clone().with(Proj::Deref(DerefKind::Mut), inner);
                    let shared_behind = matches!(
                        crate::check::mutability(&self.body, &target),
                        Err((crate::check::Fixed::Shared, _))
                    );
                    if any_mut || !shared_behind {
                        let span = self.span(n);
                        let (r, _) = self.borrow(target, true, false, span, n);
                        if let Some(l) = self.body.loans.last_mut() {
                            l.cast = true;
                        }
                        let Some(op) = self.read(r, first) else { return V::Never };
                        return self.put_temp(Rvalue::Pure(vec![op]), ty, n);
                    }
                    let Some(op) = self.read(v, first) else { return V::Never };
                    return self.put_temp(Rvalue::Pure(vec![op]), ty, n);
                }
                let Some(op) = self.operand(v, first) else { return V::Never };
                if self.tys.ref_like(ty) || !self.tys.is_copy(ty) {
                    return self.put_temp(Rvalue::Use(op), ty, n);
                }
                self.put_temp(Rvalue::Pure(vec![op]), ty, n)
            }
            NodeKind::Unary => self.unary(n),
            NodeKind::Postfix => self.postfix(n),
            // a bare name is a path with no steps
            NodeKind::Primary if self.icx.is_path_head(n) => self.postfix(n),
            NodeKind::Primary => self.primary(n),
            _ => self.no_value("an expression of no known kind"),
        }
    }

    /// Operands read left to right, each where it stands ([`Self::hold`]); a result without
    /// origins.
    fn pure_kids(&mut self, n: u32) -> V {
        let whole = self.span(n);
        let mut ops: Vec<Operand> = Vec::new();
        for c in self.icx.kids_vec(n) {
            if self.icx.kind(c) == Some(NodeKind::CmpOp) {
                continue;
            }
            if let Some(prev) = ops.pop() {
                let h = self.hold(prev, whole);
                ops.push(h);
            }
            let v = self.expr(c);
            match self.read(v, c) {
                Some(o) => ops.push(o),
                None => return V::Never,
            }
        }
        let ty = self.nty(n);
        self.put_temp(Rvalue::Pure(ops), ty, n)
    }

    /// A binary operator chain: operands are read left to right, each a copy (the type checker
    /// accepts an operator only on operands that are Copy where it is used, E0422), so none
    /// moves. The left one is read where it stands, before the right one is evaluated
    /// ([`Self::hold`]); from the second operator on it is the temporary of the one before.
    fn binary(&mut self, n: u32) -> V {
        let icx = self.icx;
        let kids = icx.kids_vec(n);
        let Some(&first) = kids.first() else { return V::Const };
        let v = self.expr(first);
        let Some(mut acc) = self.read(v, first) else { return V::Never };
        let ty = self.nty(n);
        let whole = self.span(n);
        for &c in &kids[1..] {
            let optok = icx.a(c).saturating_sub(1);
            acc = self.hold(acc, whole);
            let v = self.expr(c);
            let Some(r) = self.read(v, c) else { return V::Never };
            let rv = match self.tb.target(optok) {
                Some(Target::Op { .. }) => Rvalue::call(vec![acc, r], Flows::None, optok),
                None => Rvalue::Pure(vec![acc, r]),
                Some(_) => {
                    self.disagree("an operator with an unexpected target");
                    Rvalue::Pure(vec![acc, r])
                }
            };
            let V::P(p) = self.put_temp(rv, ty, n) else { return V::Never };
            let sp = self.span(n);
            acc = self.op_of_place(p, sp, n, false);
        }
        self.put_temp(Rvalue::Use(acc), ty, n)
    }

    fn logic(&mut self, n: u32) -> V {
        let kids = self.icx.kids_vec(n);
        let ty = self.nty(n);
        let join = self.new_block();
        for (i, &c) in kids.iter().enumerate() {
            // each operand decides a branch: it is read before the block ends
            let v = self.expr(c);
            self.read_here(v, c);
            if !self.open() {
                break;
            }
            if i + 1 < kids.len() {
                let next = self.new_block();
                self.terminate(Terminator::Branch(vec![next, join]));
                self.switch_to(next);
            } else {
                self.goto(join);
            }
        }
        self.switch_to(join);
        self.put_temp(Rvalue::Pure(Vec::new()), ty, n)
    }

    fn if_expr(&mut self, n: u32) -> V {
        let kids = self.icx.kids_vec(n);
        let (Some(&c), Some(&a), Some(&b)) = (kids.first(), kids.get(1), kids.get(2)) else {
            return V::Const;
        };
        let ty = self.nty(n);
        let cv = self.expr(c);
        self.read_here(cv, c);
        if !self.open() {
            return V::Never;
        }
        let t = self.temp(ty, n);
        let (then, els, join) = (self.new_block(), self.new_block(), self.new_block());
        self.terminate(Terminator::Branch(vec![then, els]));
        let mut reached = false;
        for (blk, e) in [(then, a), (els, b)] {
            self.switch_to(blk);
            let mark = self.open_stmt(e);
            let v = self.expr(e);
            if let Some(op) = self.operand(v, e) {
                let span = self.span(e);
                self.push(
                    StmtKind::Assign { dest: Place::local(t, ty), rv: Rvalue::Use(op), init: true },
                    span,
                    e,
                );
            }
            self.end_stmt_temps(mark);
            reached |= self.open();
            self.goto(join);
        }
        self.switch_to(join);
        if !reached {
            self.terminate(Terminator::Unreachable);
            return V::Never;
        }
        if self.tys.needs_drop(ty) {
            self.temps.push(t);
        }
        V::P(Place::local(t, ty))
    }

    fn unary(&mut self, n: u32) -> V {
        let icx = self.icx;
        let a = icx.a(n);
        let Some(c) = icx.last_child(n) else { return V::Const };
        if icx.is(a, Term::KwUnsafe) {
            return self.expr(c);
        }
        if icx.is(a, Term::Star) {
            let v = self.expr(c);
            let Some(p) = self.place_of(v, c) else { return V::Never };
            let Some((inner, k)) = self.tys.deref(p.ty) else { return V::P(p) };
            return V::P(p.with(Proj::Deref(k), inner));
        }
        if icx.is(a, Term::Amp) || icx.is(a, Term::AmpAmp) {
            let rt = self.nty(n);
            let mutable = match self.tys.kind(rt) {
                TypeKind::Ref { mutable, .. } => mutable,
                _ => icx.is(a + 1, Term::KwMut) && icx.is(a, Term::Amp),
            };
            let v = self.expr(c);
            let Some(p) = self.place_of(v, c) else { return V::Never };
            let span = self.span(n);
            return self.borrow(p, mutable, false, span, n).0;
        }
        // `-` `!` `~`: a value without origins; the operand is a copy (E0422)
        let v = self.expr(c);
        let Some(op) = self.read(v, c) else { return V::Never };
        let ty = self.nty(n);
        let rv = match self.tb.target(a) {
            Some(Target::Op { .. }) => Rvalue::call(vec![op], Flows::None, a),
            None => Rvalue::Pure(vec![op]),
            Some(_) => {
                self.disagree("an operator with an unexpected target");
                Rvalue::Pure(vec![op])
            }
        };
        self.put_temp(rv, ty, n)
    }

    fn primary(&mut self, n: u32) -> V {
        let icx = self.icx;
        let a = icx.a(n);
        let t = icx.tk(a);
        let is = |x: Term| t == x as u8;
        if is(Term::IntLit)
            || is(Term::FloatLit)
            || is(Term::KwTrue)
            || is(Term::KwFalse)
            || is(Term::CharLit)
            || is(Term::StrLit)
        {
            return V::Const;
        }
        if is(Term::FmtLit) {
            return self.fstring(n, a);
        }
        if is(Term::KwSelf) {
            return match icx.uses(n).first().map(|u| u.res) {
                Some(r @ (Res::SelfValue(_) | Res::Local(_))) => self.path_val(r, a, n, a),
                _ => self.no_value("`self` that names no parameter"),
            };
        }
        if is(Term::LParen) {
            let close = icx.close(a);
            let kids = icx.kids_vec(n);
            if kids.is_empty() {
                return V::Const;
            }
            if kids.len() == 1 && !icx.is(close - 1, Term::Comma) {
                return self.expr(kids[0]);
            }
            return self.agg(n, &kids);
        }
        if is(Term::LBracket) {
            let kids = icx.kids_vec(n);
            if kids.len() == 2 && icx.is(icx.end_tok(kids[0]) + 1, Term::Semi) {
                return self.agg(n, &kids[..1]);
            }
            return self.agg(n, &kids);
        }
        if is(Term::KwFn) {
            return self.closure(n);
        }
        match icx.use_at(n, a) {
            Some(u) => {
                let r = u.res;
                self.path_val(r, u.token, n, icx.end_tok(n))
            }
            None => self.no_value("a name with no resolution"),
        }
    }

    fn agg(&mut self, n: u32, kids: &[u32]) -> V {
        let whole = self.span(n);
        let Some(ops) = self.operands_in_order(kids, whole) else { return V::Never };
        let ty = self.nty(n);
        self.put_temp(Rvalue::Agg(ops), ty, n)
    }

    /// The value of the path resolved to `r` whose last segment is at token `tok`, in the chain
    /// of node `n`; `at`: the token where the type checker records the target of a path value
    /// that ends there. A constant is known by what the path names (a const, a fn item or
    /// method, a variant without drop glue, a const generic param), never by the builder having
    /// no place for it: a local or `self` without one is a gap in the builder, and the body is
    /// not checked. A `static` is a place, never a temporary: a local standing for its storage
    /// that no statement ends; an immutable one is never moved from ([`Local::static_root`]).
    fn path_val(&mut self, r: Res, tok: u32, n: u32, at: u32) -> V {
        if let Some(l) = self.local_of(r) {
            return V::P(Place::local(l, self.body.locals[l as usize].ty));
        }
        if !self.open() {
            return V::Never;
        }
        let d = match r {
            Res::Decl(d) => d,
            Res::Generic(g) if g.is_const => return V::Const,
            Res::Local(_) | Res::SelfValue(_) => {
                return self.no_value("a local the builder made no place for");
            }
            _ => return self.no_value("a path value that names no value"),
        };
        let Some(decl) = self.tys.prog.decl(d) else {
            return self.no_value("a path to no declaration");
        };
        match decl.kind {
            DeclKind::Const | DeclKind::Fn | DeclKind::Method => return V::Const,
            DeclKind::Variant => {
                // a variant without payload is a value of its enum: when the enum has drop glue
                // it is a temporary that ends with its statement, as a constructor's value is
                let ty = match self.tb.target(at) {
                    Some(Target::Variant { ty, .. }) => *ty,
                    _ => TypeId::NONE,
                };
                return self.unit_variant_val(ty, n, tok);
            }
            DeclKind::Static => {}
            _ => return self.no_value("a path value that names no value"),
        }
        let Some(ty) = self.tys.sigs.konst(d).map(|c| c.ty) else {
            return self.no_value("a static without a type");
        };
        let span = self.icx.tok_span(tok);
        let t = self.new_local(ty, false, span, String::new(), Some(u32::MAX));
        self.past_stmt(t);
        self.body.locals[t as usize].static_root = !decl.flags.has(stave_sema::DeclFlags::MUT);
        self.body.locals[t as usize].static_item = true;
        let c = Operand {
            kind: OpKind::Const,
            place: Place::local(0, TypeId::NONE),
            span,
            node: u32::MAX,
            site: u32::MAX,
        };
        self.push(
            StmtKind::Assign { dest: Place::local(t, ty), rv: Rvalue::Use(c), init: true },
            span,
            u32::MAX,
        );
        V::P(Place::local(t, ty))
    }

    /// An f-string: reads of its holes (names and field paths), an owned `String` result.
    fn fstring(&mut self, n: u32, tok: u32) -> V {
        let icx = self.icx;
        let text = icx.tok_str(tok);
        let base = icx.tok_span(tok).offset;
        let bytes = text.as_bytes();
        let mut j = 2usize;
        let mut holes: Vec<Vec<(u32, String)>> = Vec::new();
        while j < bytes.len() {
            match bytes[j] {
                b'\\' => j += 2,
                b'{' if bytes.get(j + 1) == Some(&b'{') => j += 2,
                b'{' => {
                    let start = j + 1;
                    let mut k = start;
                    while k < bytes.len() && bytes[k] != b'}' {
                        k += 1;
                    }
                    let inner = &text[start..k.min(text.len())];
                    let mut at = start;
                    let mut segs: Vec<(u32, String)> = Vec::new();
                    for piece in inner.split('.') {
                        let lead = piece.len() - piece.trim_start().len();
                        segs.push((base + (at + lead) as u32, piece.trim().to_string()));
                        at += piece.len() + 1;
                    }
                    holes.push(segs);
                    j = k + 1;
                }
                _ => j += 1,
            }
        }
        for segs in holes {
            let off = segs[0].0;
            let Some(u) = icx.use_at_offset(n, off) else {
                self.disagree("an f-string hole with no resolution");
                continue;
            };
            let mut r = u.res;
            // a const or static of another module is named through the modules: the item is
            // the first segment past them
            let mut first = 1usize;
            while first < segs.len() {
                let is_module = match r {
                    Res::Decl(d) => self.tys.prog.decl(d).is_some_and(|x| x.kind == DeclKind::Module),
                    _ => false,
                };
                match icx.use_at_offset(n, segs[first].0) {
                    Some(u2) if is_module => {
                        r = u2.res;
                        first += 1;
                    }
                    _ => break,
                }
            }
            let Some(l) = self.local_of(r) else {
                // a hole naming a const, a static, or a const generic param reads no local
                let global = match r {
                    Res::Decl(d) => self
                        .tys
                        .prog
                        .decl(d)
                        .is_some_and(|x| matches!(x.kind, DeclKind::Const | DeclKind::Static)),
                    Res::Generic(g) => g.is_const,
                    _ => false,
                };
                if !global {
                    self.disagree("an f-string hole the builder made no place for");
                }
                continue;
            };
            let mut p = Place::local(l, self.body.locals[l as usize].ty);
            for (_, s) in segs.iter().skip(first) {
                for _ in 0..64 {
                    match self.tys.deref(p.ty) {
                        Some((inner, k)) if k != DerefKind::Raw => p = p.with(Proj::Deref(k), inner),
                        _ => break,
                    }
                }
                match self.tys.field_by_name(p.ty, s) {
                    Some((i, ft)) => p = p.with(Proj::Field(i), ft),
                    None => break,
                }
            }
            let len = segs[0].1.len() as u32;
            let span = Span::new(icx.fid(), off, len);
            let r = Operand { kind: OpKind::Copy, place: p, span, node: n, site: u32::MAX };
            self.push(StmtKind::Read(r), span, n);
        }
        let ty = self.nty(n);
        self.put_temp(Rvalue::Pure(Vec::new()), ty, n)
    }

    // ---------- postfix chains ----------

    /// A postfix chain: a `Postfix`, or a bare `Primary` path (no steps).
    fn postfix(&mut self, n: u32) -> V {
        let icx = self.icx;
        let kids = icx.kids_vec(n);
        let Some(prim) = icx.chain_head(n) else { return V::Const };
        let pa = icx.a(prim);
        let pend = icx.postfix_end(n);
        let prim_end = icx.primary_end(prim);
        let mut kid = 1usize;
        let mut cur = if icx.is(pa, Term::Ident) {
            match icx.use_at(prim, pa) {
                Some(u) => Cur::Path(u.res, u.token),
                None => Cur::TypeRel,
            }
        } else if icx.is(pa, Term::KwSelfType) {
            Cur::Path(Res::SelfType, pa)
        } else {
            Cur::Val(self.expr(prim))
        };
        let mut p = prim_end + 1;
        // the value of the chain so far in the drop schedule: the head's (through parentheses),
        // then the chain up to the last token of the last step
        let head_key = stave_sema::drops::value_key(&icx, prim);
        let mut step_from: Option<usize> = None;
        for _ in 0..10_000_000 {
            if let Some(from) = step_from.take() {
                self.name_step_temps(from, n, p - 1);
            }
            if !self.open() {
                return V::Never;
            }
            let rk = if p == prim_end + 1 { head_key } else { Made::step(&icx, n, p - 1) };
            step_from = Some(self.body.locals.len());
            let t = icx.tk(p);
            if t == Term::Dot as u8 && icx.is(p + 1, Term::Ident) {
                let seg = p + 1;
                let mut q = p + 2;
                if icx.is(q, Term::ColonColon) {
                    kid += 1;
                    let (e, partial) = icx.angle_end(q + 1);
                    q = if partial { e - 1 } else { e };
                }
                if !matches!(cur, Cur::Val(_))
                    && let Some(u) = icx.use_at(prim, seg)
                {
                    cur = Cur::Path(u.res, u.token);
                    p = q;
                    continue;
                }
                if !matches!(cur, Cur::Val(_))
                    && let Some(d) = icx.deferred_at(prim, seg)
                    && d.kind == stave_sema::DeferKind::TypeRelative
                {
                    cur = Cur::TypeRel;
                    p = q;
                    continue;
                }
                let recv = self.step_recv(cur, n, rk, (prim, p == prim_end + 1, p));
                if matches!(recv, V::Never) {
                    return V::Never;
                }
                if icx.is(q, Term::LParen) {
                    let close = icx.close(q);
                    let args = if close == q + 1 {
                        stave_sema::itemcx::Kids::default()
                    } else {
                        let a = kids.get(kid).copied();
                        kid += 1;
                        a.map(|a| icx.kids_vec(a)).unwrap_or_default()
                    };
                    let last = close == pend;
                    cur = Cur::Val(self.method_call(n, recv, (seg, close, rk), &args, last));
                    p = close + 1;
                } else {
                    cur = Cur::Val(self.field_step(recv, seg, n));
                    p = q;
                }
                continue;
            }
            if t == Term::Dot as u8 && icx.is(p + 1, Term::IntLit) {
                let recv = self.step_recv(cur, n, rk, (prim, p == prim_end + 1, p));
                cur = Cur::Val(self.field_step(recv, p + 1, n));
                p += 2;
                continue;
            }
            if t == Term::DotLBrace as u8 {
                let close = icx.close(p);
                let sl = kids.get(kid).copied();
                kid += 1;
                let last = close == pend;
                let fields = sl.map(|s| icx.kids_vec(s)).unwrap_or_default();
                let ty = self.literal_ty(p);
                cur = Cur::Val(self.agg_ty(n, &fields, ty));
                // the value is named by the literal's text, not by the rest of the chain
                if !last && let Cur::Val(V::P(tp)) = &cur {
                    self.body.locals[tp.local as usize].span = icx.range_span(icx.a(n), close);
                }
                p = close + 1;
                continue;
            }
            if t == Term::LParen as u8 {
                let close = icx.close(p);
                let args = if close == p + 1 {
                    stave_sema::itemcx::Kids::default()
                } else {
                    let a = kids.get(kid).copied();
                    kid += 1;
                    a.map(|a| icx.kids_vec(a)).unwrap_or_default()
                };
                let last = close == pend;
                cur = Cur::Val(self.call(n, cur, p, &args, last, rk));
                p = close + 1;
                continue;
            }
            if t == Term::LBracket as u8 {
                let close = icx.close(p);
                let ie = kids.get(kid).copied();
                kid += 1;
                let base = self.step_recv(cur, n, rk, (prim, p == prim_end + 1, p));
                cur = Cur::Val(self.index_step(base, ie, p, n));
                p = close + 1;
                continue;
            }
            if t == Term::Question as u8 {
                let base = self.step_recv(cur, n, rk, (prim, p == prim_end + 1, p));
                let last = p == pend;
                cur = Cur::Val(self.try_step(n, base, p, last));
                p += 1;
                continue;
            }
            break;
        }
        if let Some(from) = step_from {
            self.name_step_temps(from, n, p - 1);
        }
        match cur {
            Cur::Val(v) => v,
            Cur::Path(r, tok) => self.path_val(r, tok, n, pend),
            Cur::TypeRel => self.type_rel_val(pend, n, pend),
        }
    }

    fn unit_variant_val(&mut self, ty: TypeId, n: u32, tok: u32) -> V {
        let ty = if ty == TypeId::NONE || self.tys.is_unknown(ty) { self.untyped() } else { ty };
        if !self.tys.needs_drop(ty) {
            return V::Const;
        }
        let v = self.put_temp(Rvalue::Agg(Vec::new()), ty, n);
        if let V::P(tp) = &v {
            self.body.locals[tp.local as usize].span = self.icx.range_span(self.icx.a(n), tok);
        }
        v
    }

    /// The temporaries from local `from` on that a step of the chain of node `n` made for its
    /// own values hold the chain up to the step's last token `end` in the drop schedule, as the
    /// lowering names the value a next step takes.
    fn name_step_temps(&mut self, from: usize, n: u32, end: u32) {
        let key = Made::step(&self.icx, n, end);
        for l in self.body.locals.get_mut(from..).unwrap_or(&mut []) {
            if l.temp && l.node == n && l.made.is_none() {
                l.made = Some(key);
            }
        }
    }

    /// The value of the chain of node `n` so far, used by its next step; `rk`: its value in the
    /// drop schedule.
    fn cur_value(&mut self, cur: Cur, n: u32, rk: Made, step_end: u32) -> V {
        match cur {
            Cur::Val(v) => v,
            Cur::Path(r, tok) => {
                let at = self.icx.chain_head(n).map_or(tok, |prim| self.icx.primary_end(prim));
                let from = self.body.locals.len();
                let v = self.path_val(r, tok, n, at);
                if let V::P(p) = &v
                    && p.local as usize >= from
                {
                    self.body.locals[p.local as usize].made = Some(rk);
                }
                v
            }
            Cur::TypeRel => {
                let at = self.icx.chain_head(n).map_or(u32::MAX, |prim| self.icx.primary_end(prim));
                let from = self.body.locals.len();
                let v = self.type_rel_val(at, n, step_end);
                if let V::P(p) = &v
                    && p.local as usize >= from
                {
                    self.body.locals[p.local as usize].made = Some(rk);
                }
                v
            }
        }
    }

    fn type_rel_val(&mut self, at: u32, n: u32, tok: u32) -> V {
        match self.tb.target(at) {
            Some(Target::Fn { .. }) => V::Const,
            Some(Target::Variant { ty, .. }) => self.unit_variant_val(*ty, n, tok),
            _ => self.type_rel_value(),
        }
    }

    /// The value of a chain head the resolver recorded no use for, or of a type-relative path
    /// that no step called and that holds no resolved fn-item target. Neither is a value in a
    /// body without a type error, so it is never taken for a constant: a name without a
    /// resolution would hide what it reads and moves.
    fn type_rel_value(&mut self) -> V {
        self.no_value("a name with no resolution, or a type-relative path, as a value")
    }

    /// The value a field, index, or method step of the chain of node `n` takes: `prim` is the
    /// chain's primary, `first` whether the step is the chain's first, `p` the step's first
    /// token. A constant taken there is put in a temporary of the type the type checker gave it
    /// (a const's declared type, a payload-free variant's enum, or the type of the primary that
    /// is the constant), so the step's dereferences and fields are those of its own type. It is
    /// named by the text before the step, in the drop schedule too (`rk`, the key the lowering
    /// gives the receiver), never by the step's value. A step makes no constant a later step
    /// takes (a type query's value is a temporary there), so any other constant is internal.
    fn step_recv(&mut self, cur: Cur, n: u32, rk: Made, (prim, first, p): (u32, bool, u32)) -> V {
        let path = match &cur {
            Cur::Path(r, _) => Some(Some(*r)),
            Cur::TypeRel => Some(None),
            Cur::Val(_) => None,
        };
        let v = self.cur_value(cur, n, rk, p - 1);
        if !matches!(v, V::Const) {
            return v;
        }
        let declared = match path {
            Some(Some(Res::Decl(d))) => match self.tys.prog.decl(d).map(|x| x.kind) {
                Some(DeclKind::Const) => Some(self.tys.sigs.konst(d).map_or(TypeId::NONE, |c| c.ty)),
                Some(DeclKind::Variant) => {
                    let at = self.icx.primary_end(prim);
                    Some(match self.tb.target(at) {
                        Some(Target::Variant { ty, .. }) => *ty,
                        _ => TypeId::NONE,
                    })
                }
                Some(DeclKind::Fn | DeclKind::Method) => {
                    let at = self.icx.primary_end(prim);
                    Some(self.tb.fn_item_ty(at).unwrap_or(TypeId::NONE))
                }
                _ => None,
            },
            Some(None) => {
                let at = self.icx.primary_end(prim);
                match self.tb.target(at) {
                    Some(Target::Fn { .. }) => Some(self.tb.fn_item_ty(at).unwrap_or(TypeId::NONE)),
                    Some(Target::Variant { ty, .. }) => Some(*ty),
                    _ => None,
                }
            }
            _ => None,
        };
        let ty = match declared {
            Some(t) => t,
            None if first => self.nty(prim),
            None => return self.no_value("a constant without a type of its own taken by a step"),
        };
        let ty = if ty == TypeId::NONE || self.tys.is_unknown(ty) { self.untyped() } else { ty };
        let op = self.const_op(n);
        let v = self.put_temp(Rvalue::Use(op), ty, n);
        if let V::P(tp) = &v {
            let l = &mut self.body.locals[tp.local as usize];
            l.span = self.icx.range_span(self.icx.a(n), p - 1);
            l.made = Some(rk);
        }
        v
    }

    /// The type of the struct literal or variant constructor whose target is at token `tok`:
    /// the one the type checker gave the value it makes (the chain's node has the type of the
    /// last step only). Nothing is inferred here: a second answer could differ from the first.
    fn literal_ty(&mut self, tok: u32) -> TypeId {
        match self.tb.target(tok) {
            Some(Target::Struct { ty, .. } | Target::Variant { ty, .. }) if !self.tys.is_unknown(*ty) => *ty,
            _ => self.untyped(),
        }
    }

    fn agg_ty(&mut self, n: u32, kids: &[u32], ty: TypeId) -> V {
        let whole = self.span(n);
        let Some(ops) = self.operands_in_order(kids, whole) else { return V::Never };
        self.put_temp(Rvalue::Agg(ops), ty, n)
    }

    /// `*` applied `k` times to `p`, the auto-derefs the type checker recorded, each of a place
    /// whose type is a reference. A constant a step takes has its own type here too
    /// ([`Self::step_recv`]).
    fn apply_derefs(&mut self, mut p: Place, k: u32) -> Place {
        for _ in 0..k {
            match self.tys.deref(p.ty) {
                Some((inner, dk)) => p = p.with(Proj::Deref(dk), inner),
                None => {
                    self.disagree("an auto-deref of a value that is not a reference");
                    p = p.with(Proj::Deref(DerefKind::Shared), TypeId::NONE);
                }
            }
        }
        p
    }

    fn field_step(&mut self, recv: V, tok: u32, n: u32) -> V {
        let (index, derefs) = match self.tb.target(tok) {
            Some(Target::Field { index, derefs, .. }) => (*index, *derefs),
            Some(Target::TupleField { index, derefs }) => (*index, *derefs),
            Some(Target::Column { index, derefs }) => {
                let (index, derefs) = (*index, *derefs);
                let Some(p) = self.place_of(recv, n) else { return V::Never };
                let p = self.apply_derefs(p, derefs);
                let row = match self.tys.kind(p.ty) {
                    TypeKind::Adt { args, .. } => match args.first() {
                        Some(GArg::Type(t)) => *t,
                        _ => TypeId::NONE,
                    },
                    _ => TypeId::NONE,
                };
                let et = self.tys.field_ty(row, 0, index);
                let st = self.tys.ov.intern(TypeKind::Slice { elem: et, align: 0 });
                return V::P(p.with(Proj::Column(index), st));
            }
            _ => return self.no_value("a field step without a target"),
        };
        let Some(p) = self.place_of(recv, n) else { return V::Never };
        let p = self.apply_derefs(p, derefs);
        let ft = self.tys.field_ty(p.ty, 0, index);
        V::P(p.with(Proj::Field(index), ft))
    }

    /// `p`, a `std.vec.Vec<T>` place when `vec`, stepped to its elements; any other `p` as is.
    fn elems_step(&mut self, p: Place, vec: bool) -> Place {
        if !vec {
            return p;
        }
        let st = self.tys.elems_ty(p.ty);
        p.with(Proj::Elems, st)
    }

    fn index_step(&mut self, base: V, ie: Option<u32>, tok: u32, n: u32) -> V {
        // the type checker's answer, read once: which kind of step this `[` is (the lowering
        // reads the same one)
        let (derefs, slice, vec) = match self.tb.target(tok) {
            Some(Target::Index { derefs }) => (*derefs, false, false),
            Some(Target::Slice { derefs }) => (*derefs, true, false),
            Some(Target::VecIndex { derefs }) => (*derefs, false, true),
            Some(Target::VecSlice { derefs }) => (*derefs, true, true),
            _ => return self.no_value("an index step without a target"),
        };
        let Some(p) = self.place_of(base, n) else { return V::Never };
        // the base, its dereferences applied, is evaluated before the index or range (of a Vec:
        // its `ptr` and `len` are read too): what it read to find its target stays as read
        // until the step is taken
        let holds = match ie {
            Some(ie) if self.may_write(ie) => {
                let dp = self.apply_derefs(p.clone(), derefs);
                let dp = self.elems_step(dp, vec);
                let icx = self.icx;
                let span = icx.range_span(icx.a(n), tok.saturating_sub(1));
                self.hold_resolved(&dp, span, n)
            }
            _ => Vec::new(),
        };
        if let Some(ie) = ie {
            let iv = self.expr(ie);
            if !self.read_here(iv, ie) {
                return V::Never;
            }
        }
        let at = self.icx.tok_span(self.icx.close(tok));
        self.release_resolved(holds, at);
        let p = self.apply_derefs(p, derefs);
        let p = self.elems_step(p, vec);
        let et = self.tys.elem(p.ty);
        // a sub-slice is any element (no range reasoning), typed as the slice: never Copy
        let t = if slice { self.tys.ov.intern(TypeKind::Slice { elem: et, align: 0 }) } else { et };
        V::P(p.with(Proj::Index, t))
    }

    fn try_err_info(&mut self, bt: TypeId) -> Option<Option<(u32, TypeId)>> {
        let sigs = self.tys.sigs;
        match self.tys.kind(bt) {
            TypeKind::Adt { def, .. } if def == sigs.lang.option => Some(None),
            TypeKind::Adt { def, args } if def == sigs.lang.result => {
                let Some(GArg::Type(et)) = args.get(1).copied() else {
                    self.disagree("a `?` result without an error type");
                    return None;
                };
                if et.is_none() || self.tys.is_unknown(et) {
                    self.disagree("a `?` result without an error type");
                    return None;
                }
                let Some(err_idx) = self.adt_variant_index(def, "Err") else {
                    self.disagree("`Result` without an `Err` variant");
                    return None;
                };
                Some(Some((err_idx, et)))
            }
            _ => {
                self.disagree("`?` over a type that is neither `Option` nor `Result`");
                None
            }
        }
    }

    fn try_step(&mut self, n: u32, base: V, tok: u32, last: bool) -> V {
        let Some(bp) = self.place_of(base, n) else { return V::Never };
        let bt = bp.ty;
        let span = self.icx.tok_span(tok);
        if self.in_guard > 0 {
            self.body.guard_effects.push((span, GuardEffect::Try));
        }
        let op = self.op_of_place(bp, span, n, true);
        let V::P(hold) = self.put_temp(Rvalue::Use(op), bt, n) else { return V::Never };
        // `?` splits `hold` into its success payload (`cont`) or early return (`err`), so `hold`
        // never keeps ownership past `?`.
        if self.temps.last() == Some(&hold.local) {
            self.temps.pop();
        }
        let Some(err_spec) = self.try_err_info(bt) else { return V::Never };
        let err_ref = err_spec.is_some_and(|(_, et)| self.tys.ref_like(et));
        let bt_ref = self.tys.ref_like(bt);
        let (err, cont) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Branch(vec![cont, err]));
        self.switch_to(err);
        if !err_ref {
            if bt_ref {
                self.push(StmtKind::StorageDead(hold.local), span, u32::MAX);
            }
            let rop = Operand {
                kind: OpKind::Const,
                place: Place::local(0, TypeId::NONE),
                span,
                node: n,
                site: u32::MAX,
            };
            self.leave(rop, span, Point::Try(tok));
        } else if let Some((err_idx, et)) = err_spec {
            let err_place = hold.clone().with(Proj::EnumField(err_idx, 0), et);
            let err_op = Operand { kind: OpKind::Copy, place: err_place, span, node: n, site: u32::MAX };
            if self.result.is_none() {
                let rop = self.env_free(err_op);
                let (rspan, rnode) = (rop.span, rop.node);
                self.push(StmtKind::Return(rop), rspan, rnode);
                self.push(StmtKind::StorageDead(hold.local), span, u32::MAX);
                self.exit_path(0, TempMark { drops: 0, made: 0, open: 0 }, false, span, Point::Try(tok));
                self.terminate(Terminator::Return);
            } else {
                let ev = self.new_local(et, false, span, String::new(), None);
                self.push(
                    StmtKind::Assign { dest: Place::local(ev, et), rv: Rvalue::Use(err_op), init: true },
                    span,
                    u32::MAX,
                );
                self.push(StmtKind::StorageDead(hold.local), span, u32::MAX);
                let rop = self.op_of_place(Place::local(ev, et), span, n, true);
                self.leave(rop, span, Point::Try(tok));
            }
        }
        self.switch_to(cont);
        let pt = if last { self.nty(n) } else { self.tys.payload(bt) };
        let op = self.op_of_place(hold, span, n, true);
        self.put_temp(Rvalue::Use(op), pt, n)
    }

    fn args(&mut self, args: &[u32], whole: Span) -> Option<Vec<Operand>> {
        self.operands_in_order(args, whole)
    }

    fn sig_flows(&mut self, ret: TypeId, sig: &stave_sema::sigs::FnSig) -> Flows {
        if self.tys.ref_like(ret) { call_flows(self.tys.prog, &self.tys.ov, sig) } else { Flows::None }
    }

    fn flows_if(&mut self, ret: TypeId, f: impl FnOnce() -> Flows) -> Flows {
        if self.tys.ref_like(ret) { f() } else { Flows::None }
    }

    /// The stores of a direct call of `sig` with operands `ops` (the receiver first): the
    /// entries of its params' `from` clauses that can carry an origin at this instance.
    fn sig_stores(&mut self, sig: &stave_sema::sigs::FnSig, ops: &[Operand]) -> Vec<Store> {
        let mut out = Vec::new();
        for o in &sig.param_origins {
            let (target, source) = (o.target, o.source);
            let (Some(t), Some(s)) = (ops.get(target as usize), ops.get(source as usize)) else {
                self.disagree("a call store whose parameter index is out of range");
                return Vec::new();
            };
            if t.kind == OpKind::Const || s.kind == OpKind::Const {
                continue;
            }
            let tt = t.place.ty;
            let into_view = match self.tys.deref(tt) {
                _ if self.tys.is_unknown(tt) => true,
                Some((inner, _)) => self.tys.ref_like(inner),
                None => false,
            };
            if self.tys.ref_like(s.place.ty) {
                out.push(Store { target, source, copy: o.copy, into_view });
            }
        }
        out
    }

    fn call(&mut self, n: u32, cur: Cur, paren: u32, args: &[u32], last: bool, rk: Made) -> V {
        let icx = self.icx;
        let tgt = self.tb.target(paren).cloned();
        let span = icx.range_span(icx.a(n), icx.close(paren));
        let node_ty = if last { self.nty(n) } else { TypeId::NONE };
        match tgt {
            Some(Target::Fn { decl, args: ga }) => {
                self.direct_call(decl, &ga, None, args, last, n, (span, paren))
            }
            Some(Target::Intrinsic { decl }) => {
                self.direct_call(decl, &[], None, args, last, n, (span, paren))
            }
            Some(Target::Variant { .. }) => {
                let Some(ops) = self.args(args, span) else { return V::Never };
                let ty = self.literal_ty(paren);
                let v = self.put_temp(Rvalue::Agg(ops), ty, n);
                if !last && let V::P(tp) = &v {
                    self.body.locals[tp.local as usize].span = span;
                }
                v
            }
            Some(Target::TraitMethod { method, self_ty, args: ga }) => {
                self.direct_call(method, &ga, Some(self_ty), args, last, n, (span, paren))
            }
            Some(Target::FnValue { .. }) => {
                let Some(prim) = icx.chain_head(n) else {
                    return self.no_value("a call without a chain head");
                };
                let first = paren == icx.primary_end(prim) + 1;
                let fv = self.step_recv(cur, n, rk, (prim, first, paren));
                let Some(fp) = self.place_of(fv, n) else { return V::Never };
                let ft = fp.ty;
                let TypeKind::Fn { params, ret: fr, .. } = self.tys.kind(ft) else {
                    return self.no_value("a call through a value of non-fn type");
                };
                let fop = self.op_of_place(fp, span, n, false);
                // the fn value is evaluated before the arguments
                let fop = if args.is_empty() {
                    fop
                } else {
                    let from = self.body.locals.len();
                    let h = self.hold(fop, span);
                    if h.place.local as usize >= from {
                        self.body.locals[h.place.local as usize].made = Some(rk);
                    }
                    h
                };
                let ret = if last { node_ty } else { fr };
                let Some(mut ops) = self.args(args, span) else { return V::Never };
                ops.insert(0, fop);
                // The result takes the origins of every ref/view argument, and of the fn
                // value itself (operand 0): a closure may return a borrow of what it captured
                let flows = if self.tys.ref_like(ret) {
                    let t = &*self.tys;
                    let mut v = match fn_value_flows(t.prog, &t.ov, &params, fr, t.env, 1) {
                        Flows::Named(v) => v,
                        Flows::AllArgs | Flows::None => Vec::new(),
                    };
                    v.insert(0, (0, false));
                    Flows::Named(v)
                } else {
                    Flows::None
                };
                self.call_result(Rvalue::call(ops, flows, paren), ret, n, span)
            }
            // a later step takes the value in a temporary of the query's type, named by the
            // chain up to the call as the lowering names it: the chain's node has the type of
            // the last step only
            Some(Target::TypeQuery { op, .. }) if !last => {
                let ty = op.query_ty(&self.tys.ov);
                let c = self.const_op(n);
                let v = self.put_temp(Rvalue::Use(c), ty, n);
                if let V::P(tp) = &v {
                    self.body.locals[tp.local as usize].span = span;
                }
                v
            }
            Some(Target::TypeQuery { .. }) => V::Const,
            Some(Target::Old) => match self.olds.get(&paren) {
                Some(&l) => V::P(Place::local(l, self.body.locals[l as usize].ty)),
                None => {
                    self.unsupported("`old` outside an `ensures` clause");
                    V::Never
                }
            },
            Some(Target::FenceStream) => {
                let Some(ops) = self.args(args, span) else { return V::Never };
                let ret = if last { node_ty } else { self.tys.ov.fixed_ty(stave_sema::types::ids::UNIT) };
                self.call_result(Rvalue::call(ops, Flows::None, paren), ret, n, span)
            }
            Some(Target::SoaRow { op, ty }) => {
                use stave_sema::prim::Builtin;
                let row_ret = match op {
                    Builtin::SoaRead => ty,
                    Builtin::SoaWrite => self.tys.ov.fixed_ty(stave_sema::types::ids::UNIT),
                    Builtin::SoaRowSize => self.tys.ov.fixed_ty(stave_sema::types::ids::USIZE),
                    _ => return self.no_value("a call with an unexpected Soa built-in"),
                };
                let Some(ops) = self.args(args, span) else { return V::Never };
                let ret = if last { node_ty } else { row_ret };
                let flows = self.flows_if(ret, || Flows::AllArgs);
                self.call_result(Rvalue::call(ops, flows, paren), ret, n, span)
            }
            None => match self.tb.callee(paren).and_then(|name| self.tb.target(name)).cloned() {
                // a type-relative built-in (`f32x4.splat(x)`) has its target at its name token
                Some(Target::Builtin { ret, .. }) => {
                    let Some(ops) = self.args(args, span) else { return V::Never };
                    let ty = if last { node_ty } else { ret };
                    let flows = self.flows_if(ty, || Flows::AllArgs);
                    self.call_result(Rvalue::call(ops, flows, paren), ty, n, span)
                }
                _ => self.no_value("a call without a target"),
            },
            Some(
                Target::Method { .. }
                | Target::Builtin { .. }
                | Target::Op { .. }
                | Target::Struct { .. }
                | Target::Field { .. }
                | Target::TupleField { .. }
                | Target::Column { .. }
                | Target::Global { .. }
                | Target::Index { .. }
                | Target::Slice { .. }
                | Target::VecIndex { .. }
                | Target::VecSlice { .. },
            ) => self.no_value("a call with an unexpected target"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn direct_call(
        &mut self,
        decl: stave_sema::DeclId,
        ga: &[GArg],
        self_ty: Option<TypeId>,
        args: &[u32],
        last: bool,
        n: u32,
        (span, tok): (Span, u32),
    ) -> V {
        let sigs = self.tys.sigs;
        let node_ty = if last { self.nty(n) } else { TypeId::NONE };
        let Some(ops) = self.args(args, span) else { return V::Never };
        let Some(sig) = sigs.fn_sig(decl) else {
            return self.no_value("a call to a fn without a signature");
        };
        let ret = if last { node_ty } else { self.tys.subst(sig.ret, ga, self_ty) };
        let flows = self.sig_flows(ret, sig);
        let stores = self.sig_stores(sig, &ops);
        self.call_result(Rvalue::Call { args: ops, flows, stores, tok }, ret, n, span)
    }

    fn call_result(&mut self, rv: Rvalue, ret: TypeId, n: u32, span: Span) -> V {
        if !self.open() {
            return V::Never;
        }
        let v = self.put_temp(rv, ret, n);
        if let Some(b) = self.cur
            && let Some(s) = self.body.blocks[b as usize].stmts.last_mut()
        {
            s.span = span;
        }
        // the result is named by the call's text, not by the rest of the chain it starts
        if let V::P(p) = &v {
            self.body.locals[p.local as usize].span = span;
            self.drop_env(p.local, ret, span);
        }
        if self.tys.is_never(ret) {
            self.terminate(Terminator::Unreachable);
            return V::Never;
        }
        v
    }

    /// The receiver operand after typeck's adjustment, and a two-phase activation. A constant
    /// receiver is in a temporary of its own type already ([`Self::step_recv`]).
    fn receiver(
        &mut self,
        recv: V,
        adj: Adjust,
        n: u32,
        rspan: Span,
    ) -> Option<(Operand, Option<Activation>)> {
        let p = match recv {
            V::P(p) => p,
            V::Const => {
                self.no_value("a constant receiver without a temporary of its own");
                return None;
            }
            V::Never => return None,
        };
        let p = self.apply_derefs(p, adj.derefs);
        match adj.autoref {
            Some(m) => {
                let (v, act) = self.borrow(p, m, m, rspan, n);
                let V::P(tp) = v else { return None };
                Some((self.op_of_place(tp, rspan, n, true), act))
            }
            None if adj.reborrow => match self.tys.deref(p.ty) {
                Some((inner, k)) if k == DerefKind::Mut => {
                    let (v, act) = self.borrow(p.with(Proj::Deref(k), inner), true, true, rspan, n);
                    let V::P(tp) = v else { return None };
                    Some((self.op_of_place(tp, rspan, n, true), act))
                }
                _ => Some((self.op_of_place(p, rspan, n, true), None)),
            },
            None => Some((self.op_of_place(p, rspan, n, true), None)),
        }
    }

    /// `rk`: the receiver's value in the drop schedule.
    fn method_call(
        &mut self,
        n: u32,
        recv: V,
        (seg, close, rk): (u32, u32, Made),
        args: &[u32],
        last: bool,
    ) -> V {
        let icx = self.icx;
        let rspan = icx.range_span(icx.a(n), seg.saturating_sub(2));
        let span = icx.range_span(icx.a(n), close);
        let node_ty = if last { self.nty(n) } else { TypeId::NONE };
        let tgt = self.tb.target(seg).cloned();
        let (adj, sig, ret) = match &tgt {
            Some(Target::Method { method, args: ga, adjust }) => {
                let w = World { prog: self.tys.prog, sigs: self.tys.sigs };
                let Some((sig, _, self_ty)) = w.method_sig(method) else {
                    return self.no_value("a method call without a signature");
                };
                let ret = if last { node_ty } else { self.tys.subst(sig.ret, ga, self_ty) };
                (*adjust, Some(sig), ret)
            }
            Some(Target::Builtin { adjust, ret, .. }) => (*adjust, None, if last { node_ty } else { *ret }),
            None => return self.no_value("a method call without a target"),
            Some(
                Target::Fn { .. }
                | Target::TraitMethod { .. }
                | Target::Op { .. }
                | Target::Variant { .. }
                | Target::Struct { .. }
                | Target::Field { .. }
                | Target::TupleField { .. }
                | Target::Column { .. }
                | Target::SoaRow { .. }
                | Target::Global { .. }
                | Target::TypeQuery { .. }
                | Target::FenceStream
                | Target::Intrinsic { .. }
                | Target::FnValue { .. }
                | Target::Index { .. }
                | Target::Slice { .. }
                | Target::VecIndex { .. }
                | Target::VecSlice { .. }
                | Target::Old,
            ) => return self.no_value("a method call with an unexpected target"),
        };
        let Some((rop, act)) = self.receiver(recv, adj, n, rspan) else { return V::Never };
        let rop = if args.is_empty() {
            rop
        } else {
            let from = self.body.locals.len();
            let h = self.hold(rop, span);
            if h.place.local as usize >= from {
                self.body.locals[h.place.local as usize].made = Some(rk);
            }
            h
        };
        let Some(mut ops) = self.args(args, span) else { return V::Never };
        if let Some((t, res, a)) = act {
            // The call starts once every argument has its value: the last one is read before
            // the receiver's `&mut` becomes active, as the ones before it were. A moved one
            // conflicts with the reservation as it does with the active loan.
            if let Some(last) = ops.pop() {
                let h = if last.kind == OpKind::Copy { self.hold(last, span) } else { last };
                ops.push(h);
            }
            self.push(StmtKind::Activate { local: t, reserved: res, active: a }, rspan, n);
        }
        ops.insert(0, rop);
        let (flows, stores) = match sig {
            Some(s) => (self.sig_flows(ret, s), self.sig_stores(s, &ops)),
            None => (self.flows_if(ret, || Flows::AllArgs), Vec::new()),
        };
        let select = matches!(tgt, Some(Target::Builtin { .. }))
            && args.len() == 2
            && icx.tok_str(seg) == "select"
            && self.tys.needs_drop(ret);
        let v = self.call_result(Rvalue::Call { args: ops, flows, stores, tok: seg }, ret, n, span);
        if select
            && self.open()
            && let V::P(rp) = &v
        {
            // `c.select(a, b)` evaluates both operands and moves the picked one out; the other
            // is a temporary of the statement from here on. Which one it is is known only when
            // the code runs: the temporary holds what either operand borrows.
            let u = self.temp(ret, n);
            self.body.locals[u as usize].span = span;
            // named by the method's name: the picked value is the call's
            self.body.locals[u as usize].made = Some(Made::tok(seg));
            let op = Operand { kind: OpKind::Copy, place: rp.clone(), span, node: n, site: u32::MAX };
            self.push(
                StmtKind::Assign { dest: Place::local(u, ret), rv: Rvalue::Use(op), init: true },
                span,
                n,
            );
            // made before the result becomes a temporary itself, if it does
            let at = self.temps.iter().rposition(|&t| t == rp.local).unwrap_or(self.temps.len());
            self.temps.insert(at, u);
        }
        v
    }
}

impl<'a> stave_sema::drops::PatCx<'a> for Builder<'a, '_> {
    fn icx(&self) -> ItemCx<'a> {
        self.icx
    }

    fn prog(&self) -> &'a stave_sema::Program {
        self.tys.prog
    }

    fn sigs(&self) -> &'a stave_sema::sigs::Sigs {
        self.tys.sigs
    }

    fn kind(&self, t: TypeId) -> TypeKind {
        self.tys.kind(t)
    }

    fn fields(&mut self, t: TypeId) -> Option<Vec<Vec<TypeId>>> {
        stave_sema::drops::adt_fields(self.tys.sigs, &mut self.tys.ov, t)
    }

    fn drop_impl(&mut self, t: TypeId) -> bool {
        self.tys.has_drop_impl(t)
    }

    fn by_move(&mut self, b: u32) -> bool {
        self.tb.binds_by_move(b)
    }

    /// A body with a rejected move (E0504) is reported for it; any other is a disagreement
    /// with the type checker.
    fn bug(&mut self, _: u32, why: &'static str) {
        if self.body.bad_moves.is_empty() {
            self.body.internal.get_or_insert(why);
        }
    }
}

/// Decides once, for every drop statement the entry reaches, whether it runs ([`Runs`]): the
/// init dataflow of the owners the drops are rooted at, forward, with a may-init and a
/// may-uninit bit per owner (union at joins; must-init is not may-uninit). A param (a capture
/// of a nested body too) is init at entry, every other local uninit. A write rooted at the
/// local inits it (a write of a part, or through it, needs it init: E0502); a move of the
/// whole local, its drop, and its storage-dead uninit it. A part a pattern moves out leaves the
/// owner as it is: the whole value moves where the pattern is committed, after the drops of the
/// parts it ignores. The answers go to the body's schedule ([`Schedule::set_runs`]), one per
/// row, joined over the statements of one row. Then the drops of overwritten values that never
/// run are removed: such a drop uses nothing the moved value borrowed.
fn decide_drops(body: &mut Body, drops: &[DropStmt]) {
    let root = |body: &Body, d: &DropStmt| -> Option<LocalId> {
        match body.blocks.get(d.block as usize)?.stmts.get(d.at).map(|s| &s.kind) {
            Some(StmtKind::Drop(p)) if !p.has_deref() => Some(p.local),
            _ => None,
        }
    };
    let mut locals: Vec<LocalId> = drops.iter().filter_map(|d| root(body, d)).collect();
    if locals.is_empty() {
        return;
    }
    locals.sort_unstable();
    locals.dedup();
    let idx = |l: LocalId| locals.binary_search(&l).ok();
    let n = locals.len();
    let mut init = InitBits { may: Bits::new(n), maybe_not: Bits::new(n) };
    for (k, &l) in locals.iter().enumerate() {
        if body.locals[l as usize].param.is_some() {
            init.may.insert(k);
        } else {
            init.maybe_not.insert(k);
        }
    }
    let step = |k: &StmtKind, st: &mut InitBits| {
        let moved = |o: &Operand, st: &mut InitBits| {
            if o.kind == OpKind::Move && o.place.proj.is_empty() {
                st.uninit(idx(o.place.local));
            }
        };
        match k {
            StmtKind::Assign { rv, .. } => crate::loans::for_each_op(rv, |o| moved(o, st)),
            StmtKind::Read(o) | StmtKind::ReadPrefix(o) | StmtKind::Return(o) => moved(o, st),
            StmtKind::Drop(p) if p.proj.is_empty() => st.uninit(idx(p.local)),
            StmtKind::StorageDead(l) => st.uninit(idx(*l)),
            _ => {}
        }
        if let StmtKind::Assign { dest, .. } = k
            && let Some(i) = idx(dest.local)
        {
            st.may.insert(i);
            st.maybe_not.remove(i);
        }
    };
    let mut entry: Vec<Option<InitBits>> = vec![None; body.blocks.len()];
    entry[0] = Some(init);
    let mut work: Vec<BlockId> = vec![0];
    while let Some(b) = work.pop() {
        let Some(mut st) = entry[b as usize].clone() else { continue };
        for s in &body.blocks[b as usize].stmts {
            step(&s.kind, &mut st);
        }
        for &succ in body.blocks[b as usize].term.succs() {
            let changed = match &mut entry[succ as usize] {
                Some(e) => {
                    let a = e.may.union_with(&st.may);
                    e.maybe_not.union_with(&st.maybe_not) || a
                }
                slot @ None => {
                    *slot = Some(st.clone());
                    true
                }
            };
            if changed {
                work.push(succ);
            }
        }
    }
    // the state before each drop: its block's statements are applied once, in order
    let mut order: Vec<&DropStmt> = drops.iter().collect();
    order.sort_unstable_by_key(|d| (d.block, d.at));
    let mut runs: Vec<(Point, Owner, Runs, Owner)> = Vec::new();
    let mut walk: Option<(BlockId, usize, InitBits)> = None;
    for d in order {
        let (Some(l), Some(e)) = (root(body, d), entry[d.block as usize].as_ref()) else { continue };
        let Some(k) = idx(l) else { continue };
        let (mut from, mut st) = match walk.take() {
            Some((b, at, st)) if b == d.block => (at, st),
            _ => (0, e.clone()),
        };
        for s in &body.blocks[d.block as usize].stmts[from..d.at] {
            step(&s.kind, &mut st);
        }
        from = d.at;
        runs.push((d.point, d.owner, Runs::of(st.may.contains(k), !st.maybe_not.contains(k)), d.holder));
        walk = Some((d.block, from, st));
    }
    runs.sort_unstable_by_key(|r| (r.0, r.1));
    // the old-value drops that never run
    let mut never: Vec<Point> = Vec::new();
    let mut i = 0;
    while i < runs.len() {
        let (point, owner, mut r, holder) = runs[i];
        let mut j = i + 1;
        while j < runs.len() && runs[j].0 == point && runs[j].1 == owner {
            r = r.join(runs[j].2);
            j += 1;
        }
        body.schedule.set_runs(point, owner, r, holder);
        if owner == Owner::Old && r == Runs::Never {
            never.push(point);
        }
        i = j;
    }
    let whole = |body: &Body, d: &DropStmt| {
        let s = body.blocks[d.block as usize].stmts.get(d.at);
        s.is_some_and(|s| matches!(&s.kind, StmtKind::Drop(p) if p.proj.is_empty()))
    };
    let mut dead: Vec<(BlockId, usize)> = drops
        .iter()
        .filter(|d| d.owner == Owner::Old && never.binary_search(&d.point).is_ok() && whole(body, d))
        .map(|d| (d.block, d.at))
        .collect();
    dead.sort_unstable();
    for &(b, i) in dead.iter().rev() {
        body.blocks[b as usize].stmts.remove(i);
    }
}

/// A drop statement ([`Builder::drop_at`]): where it is, its row, and the owner whose value it
/// drops (an assignment's old value: the local assigned).
#[derive(Clone, Copy, Debug)]
struct DropStmt {
    block: BlockId,
    at: usize,
    point: Point,
    owner: Owner,
    holder: Owner,
}

/// The init bits of [`decide_drops`].
#[derive(Clone)]
struct InitBits {
    may: Bits,
    maybe_not: Bits,
}

impl InitBits {
    fn uninit(&mut self, i: Option<usize>) {
        if let Some(i) = i {
            self.may.remove(i);
            self.maybe_not.insert(i);
        }
    }
}

/// Whether a nested body writes, mutably borrows, or moves (a place rooted at) local `l`.
fn mutates(b: &Body, l: LocalId) -> bool {
    for blk in &b.blocks {
        for s in &blk.stmts {
            match &s.kind {
                StmtKind::Assign { dest, rv, init } => {
                    if dest.local == l && !*init {
                        return true;
                    }
                    let ops: &[Operand] = match rv {
                        Rvalue::Use(o) => std::slice::from_ref(o),
                        Rvalue::Agg(v) | Rvalue::Call { args: v, .. } | Rvalue::Pure(v) => v,
                        Rvalue::Ref { place, mutable, .. } => {
                            if place.local == l && *mutable {
                                return true;
                            }
                            &[]
                        }
                    };
                    if ops.iter().any(|o| o.kind == OpKind::Move && o.place.local == l) {
                        return true;
                    }
                }
                StmtKind::Activate { reserved, .. }
                    if b.loans.get(*reserved as usize).is_some_and(|x| x.place.local == l) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

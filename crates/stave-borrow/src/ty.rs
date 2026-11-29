//! Type queries of one body (Copy, drop glue, ref-likeness, field types) and the adapter to the
//! signature origins (`from` / `from copy`) of a callee.
//!
//! **Origins** ([`call_flows`], [`fn_value_flows`]): stave-sema's `origins::of_sig` /
//! `of_fn_type`: a callee without a `from` clause declares the empty origin set, so its
//! result holds no loan; `from x` (`Arg`) passes the argument value's origins, `from copy x`
//! (`Pointee`) the origins of the view it points to. A call through a fn value takes every
//! ref/view argument as `from` (the weakening of a fn item's `from copy` is covered by that).
//!
//! **Ref-likeness** ([`Tys::ref_like`]): a type whose values carry an origin set: references, fn
//! values, view ADTs, and anything containing one (`Option<&T>`, tuples, arrays), plus generic
//! params bounded `T: view`: `stave_sema::kinds::is_view_in` answers it (an exact walk, each
//! distinct component type once).

use rustc_hash::FxHashMap;
use stave_sema::sigs::{FnSig, GenericParam, Sigs};
use stave_sema::traits::{Derived, FlatWitness, World};
use stave_sema::types::{GArg, Interner, Overlay, TypeId, TypeKind, TypeTable};
use stave_sema::{DeclId, Program};

/// How a dereference reaches its pointee.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DerefKind {
    Shared,
    Mut,
    Raw,
}

/// How a call result's origin set is formed from the argument values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Flows {
    /// The result carries no origins (its type is not ref-like).
    None,
    /// Per named parameter: (argument index, `from copy`).
    Named(Vec<(u32, bool)>),
    /// The union of every argument's origins (calls through fn values, built-ins, and callees
    /// without a usable `from` clause).
    AllArgs,
}

/// The flows of a direct call of `sig` (the result type is ref-like).
pub fn call_flows<I: Interner + ?Sized>(prog: &Program, tys: &I, sig: &FnSig) -> Flows {
    let o = stave_sema::origins::of_sig(prog, tys, sig);
    named(&o, 0)
}

/// The flows of a call through a fn value of type `fn(params) -> ret`; `shift`: the index of the
/// first argument among the call's operands.
pub fn fn_value_flows<I: Interner + ?Sized>(
    prog: &Program,
    tys: &I,
    params: &[TypeId],
    ret: TypeId,
    generics: &[GenericParam],
    shift: u32,
) -> Flows {
    let o = stave_sema::origins::of_fn_type(prog, tys, params, ret, generics);
    named(&o, shift)
}

fn named(o: &stave_sema::origins::SigOrigins, shift: u32) -> Flows {
    if o.origins.is_empty() {
        return Flows::None;
    }
    let v =
        o.origins.iter().map(|r| (r.param + shift, r.flow == stave_sema::origins::Flow::Pointee)).collect();
    Flows::Named(v)
}

/// Type names for diagnostics: an ADT by its declared name, a param by the body's generics.
struct Names<'a> {
    prog: &'a Program,
    env: &'a [GenericParam],
}

impl stave_sema::types::Names for Names<'_> {
    fn adt_name(&self, d: DeclId) -> String {
        self.prog.decl(d).map_or_else(|| "_".to_string(), |x| self.prog.strings.get(x.name).to_string())
    }

    fn param_name(&self, i: u32) -> String {
        match self.env.get(i as usize) {
            Some(g) => self.prog.strings.get(g.name).to_string(),
            None => format!("T{i}"),
        }
    }
}

/// Per-body type queries over an overlay of the canonical table.
pub struct Tys<'a> {
    pub prog: &'a Program,
    pub sigs: &'a Sigs,
    pub ov: Overlay<'a>,
    pub env: &'a [GenericParam],
    /// Answers for local (overlay) types of this body.
    local: Memo,
    /// Answers for canonical types, shared by the non-generic bodies a thread checks in one run.
    shared: Memo,
    share: Option<u64>,
    /// The last Copy and drop-glue answers, by the low bits of the type id: the builder asks for
    /// every operand and temporary, and a body uses a handful of types.
    hot_copy: [(TypeId, bool); HOT],
    hot_drop: [(TypeId, bool); HOT],
}

/// Slots of the per-body answer caches of [`Tys`].
const HOT: usize = 8;

/// Memoized type answers.
#[derive(Default)]
struct Memo {
    copy: FxHashMap<TypeId, bool>,
    drop: FxHashMap<TypeId, bool>,
    view: FxHashMap<TypeId, bool>,
    deep: FxHashMap<TypeId, bool>,
    /// [`Tys::may_hold_fn`].
    fns: FxHashMap<TypeId, bool>,
    /// [`Tys::reaches_mut`], by (type, below a reference).
    muts: FxHashMap<(TypeId, bool), bool>,
}

/// The answer of a reachability search ([`Tys::reaches_mut`], [`Tys::may_hold_fn`]) for every
/// state it settled: a hit and the states on the path to it reach one; when there is no hit,
/// every state visited reaches none (all it reaches was visited). So each state is searched
/// once per run, whichever state asks first.
fn settle_search<S: Copy + Eq + std::hash::Hash>(
    root: S,
    hit: Option<S>,
    parent: &FxHashMap<S, S>,
    seen: &rustc_hash::FxHashSet<S>,
    mut put: impl FnMut(S, bool),
) -> bool {
    match hit {
        Some(mut x) => {
            put(x, true);
            while x != root {
                match parent.get(&x) {
                    Some(&p) => {
                        x = p;
                        put(x, true);
                    }
                    None => break,
                }
            }
            put(root, true);
            true
        }
        None => {
            for &x in seen {
                put(x, false);
            }
            put(root, false);
            false
        }
    }
}

thread_local! {
    static SHARED: std::cell::RefCell<(u64, Memo)> = std::cell::RefCell::new((u64::MAX, Memo::default()));
}

impl Drop for Tys<'_> {
    fn drop(&mut self) {
        if let Some(run) = self.share {
            let m = std::mem::take(&mut self.shared);
            SHARED.with(|c| *c.borrow_mut() = (run, m));
        }
    }
}

impl<'a> Tys<'a> {
    /// `run`: an id of this borrow-check run (answers for canonical types of non-generic bodies
    /// are reused across the bodies one thread checks in that run).
    pub fn new(
        prog: &'a Program,
        sigs: &'a Sigs,
        types: &'a TypeTable,
        env: &'a [GenericParam],
        run: u64,
    ) -> Tys<'a> {
        let share = env.is_empty().then_some(run);
        let shared = match share {
            Some(r) => SHARED.with(|c| {
                let mut c = c.borrow_mut();
                if c.0 == r { std::mem::take(&mut c.1) } else { Memo::default() }
            }),
            None => Memo::default(),
        };
        Tys {
            prog,
            sigs,
            ov: Overlay::new(types),
            env,
            local: Memo::default(),
            shared,
            share,
            hot_copy: [(TypeId::NONE, false); HOT],
            hot_drop: [(TypeId::NONE, false); HOT],
        }
    }

    fn memo(&mut self, t: TypeId) -> &mut Memo {
        if t.is_local() || self.share.is_none() { &mut self.local } else { &mut self.shared }
    }

    pub fn kind(&self, t: TypeId) -> TypeKind {
        self.ov.kind(t).clone()
    }

    pub fn is_unknown(&self, t: TypeId) -> bool {
        t.is_none() || self.ov.is_error_ty(t)
    }

    /// Whether values of `t` carry an origin set (unknown types: yes).
    pub fn ref_like(&mut self, t: TypeId) -> bool {
        if self.is_unknown(t) {
            return true;
        }
        if let Some(&b) = self.memo(t).view.get(&t) {
            return b;
        }
        let r = stave_sema::kinds::is_view_in(self.prog, &self.ov, t, self.env);
        self.memo(t).view.insert(t, r);
        r
    }

    /// Whether a value of `t` can reach, through at least one reference, a `&mut` to a ref-like
    /// type: a pointer a store can go through that is not one of the value's own (unknown types
    /// and view-bounded generic params: yes). A fn value counts as its result, which carries the
    /// fn value's origins. A raw pointer to a ref-like type, as a type argument or a field of a
    /// view ADT, counts as a `&mut` to it and as a reference on the way: a view that reaches
    /// another view object through a raw pointer hands out `&mut`s to it. The fields of other
    /// ADTs are not looked at: what they point to is their own storage.
    pub fn holds_inner_mut(&mut self, t: TypeId) -> bool {
        self.reaches_mut(t, false)
    }

    /// Whether a value of `t` is, or holds at any depth, a `&mut` to a ref-like type: the only
    /// pointers a ref-like value is stored through (unknown types and view-bounded generic
    /// params: yes). A `&mut` to a ref-like object is made by borrowing it, by reborrowing
    /// through another such `&mut`, or by copying one out of a value that holds it, so a value
    /// of a type without one never leads to a place a store can reach.
    pub fn holds_mut(&mut self, t: TypeId) -> bool {
        self.reaches_mut(t, true)
    }

    /// `below`: whether `t` itself counts as found below a reference.
    fn reaches_mut(&mut self, t: TypeId, below: bool) -> bool {
        let root = (t, below);
        if let Some(&b) = self.memo(t).muts.get(&root) {
            return b;
        }
        let sigs = self.sigs;
        let env = self.env;
        // states (type, below a reference), each searched once
        let mut stack = vec![root];
        let mut seen: rustc_hash::FxHashSet<(TypeId, bool)> = rustc_hash::FxHashSet::default();
        let mut parent: FxHashMap<(TypeId, bool), (TypeId, bool)> = FxHashMap::default();
        let mut kids = Vec::new();
        let mut next: Vec<(TypeId, bool)> = Vec::new();
        let mut hit = None;
        while let Some(st) = stack.pop() {
            let (x, below) = st;
            if self.is_unknown(x) {
                hit = Some(st);
                break;
            }
            if st != root
                && let Some(&b) = self.memo(x).muts.get(&st)
            {
                if b {
                    hit = Some(st);
                    break;
                }
                continue;
            }
            if !seen.insert(st) {
                continue;
            }
            next.clear();
            if let TypeKind::Ptr { inner, .. } = self.kind(x)
                && self.ref_like(inner)
            {
                // unsafe code makes a `&mut` from it: it stands for one
                if below {
                    hit = Some(st);
                    break;
                }
                next.push((inner, true));
            } else if self.ref_like(x) {
                match self.kind(x) {
                    TypeKind::Ref { mutable, inner } => {
                        if below && mutable && self.ref_like(inner) {
                            hit = Some(st);
                            break;
                        }
                        next.push((inner, true));
                    }
                    TypeKind::Ptr { .. } => {}
                    TypeKind::Param(i) => {
                        if env.get(i as usize).is_some_and(|g| g.view) {
                            hit = Some(st);
                            break;
                        }
                    }
                    TypeKind::Fn { ret, .. } => next.push((ret, below)),
                    TypeKind::Adt { def, args } => {
                        for a in args.iter() {
                            if let GArg::Type(a) = a {
                                next.push((*a, below));
                            }
                        }
                        if let Some(a) = sigs.adt(def).filter(|a| a.is_view) {
                            for f in a.variants.iter().flat_map(|v| v.fields.iter()) {
                                let ft = self.ov.subst(f.ty, &args, None);
                                next.push((ft, below));
                            }
                        }
                    }
                    k => {
                        kids.clear();
                        k.children(&mut kids);
                        next.extend(kids.iter().map(|&c| (c, below)));
                    }
                }
            }
            for &c in &next {
                if c != root {
                    parent.entry(c).or_insert(st);
                }
                stack.push(c);
            }
        }
        let mut answers = Vec::new();
        let r = settle_search(root, hit, &parent, &seen, |s, b| answers.push((s, b)));
        for (s, b) in answers {
            self.memo(s.0).muts.insert(s, b);
        }
        r
    }

    /// Whether a value of `t` can be or reach a fn value: through references, raw pointers,
    /// elements, fields, and type arguments (unknown types and generic params: yes). Only a
    /// fn value points to a closure environment ([`crate::cfg::Local::env`]).
    pub fn may_hold_fn(&mut self, t: TypeId) -> bool {
        if let Some(&b) = self.memo(t).fns.get(&t) {
            return b;
        }
        let sigs = self.sigs;
        let mut stack = vec![t];
        let mut seen = rustc_hash::FxHashSet::default();
        let mut parent: FxHashMap<TypeId, TypeId> = FxHashMap::default();
        let mut kids = Vec::new();
        let mut next = Vec::new();
        let mut hit = None;
        while let Some(x) = stack.pop() {
            if self.is_unknown(x) {
                hit = Some(x);
                break;
            }
            if x != t
                && let Some(&b) = self.memo(x).fns.get(&x)
            {
                if b {
                    hit = Some(x);
                    break;
                }
                continue;
            }
            if !seen.insert(x) {
                continue;
            }
            next.clear();
            match self.kind(x) {
                TypeKind::Fn { .. } | TypeKind::Param(_) => {
                    hit = Some(x);
                    break;
                }
                TypeKind::Adt { def, args } => {
                    for a in args.iter() {
                        if let GArg::Type(a) = a {
                            next.push(*a);
                        }
                    }
                    if let Some(a) = sigs.adt(def) {
                        for f in a.variants.iter().flat_map(|v| v.fields.iter()) {
                            next.push(self.ov.subst(f.ty, &args, None));
                        }
                    }
                }
                k => {
                    kids.clear();
                    k.children(&mut kids);
                    next.extend_from_slice(&kids);
                }
            }
            for &c in &next {
                if c != t {
                    parent.entry(c).or_insert(x);
                }
                stack.push(c);
            }
        }
        let mut answers = Vec::new();
        let r = settle_search(t, hit, &parent, &seen, |s, b| answers.push((s, b)));
        for (s, b) in answers {
            self.memo(s).fns.insert(s, b);
        }
        r
    }

    /// Whether `t` is Copy (unknown types: yes, so nothing is reported for them).
    pub fn is_copy(&mut self, t: TypeId) -> bool {
        if self.is_unknown(t) {
            return true;
        }
        let h = t.0 as usize % HOT;
        if self.hot_copy[h].0 == t {
            return self.hot_copy[h].1;
        }
        let b = match self.memo(t).copy.get(&t) {
            Some(&b) => b,
            None => {
                let w = World { prog: self.prog, sigs: self.sigs };
                let b = w.is_copy(&mut self.ov, t, self.env);
                self.memo(t).copy.insert(t, b);
                b
            }
        };
        self.hot_copy[h] = (t, b);
        b
    }

    /// Why `t` is not `Frozen` under the body's generic params: its first component that is
    /// `UnsafeCell`, a fn value, or a param without the bound ([`World::derived_witness`]).
    /// `None`: it is Frozen, or unknown (nothing is reported for an unknown type), or the
    /// program has no `Frozen` trait (then it has no `UnsafeCell` either: both are items of the
    /// built-in packages).
    pub fn not_frozen(&mut self, t: TypeId) -> Option<FlatWitness> {
        if self.is_unknown(t) {
            return None;
        }
        let w = World { prog: self.prog, sigs: self.sigs };
        w.derived_witness(&mut self.ov, t, self.env, Derived::Frozen)
    }

    /// The spelling of `t` in a diagnostic ([`stave_sema::types::display`]).
    pub fn show(&self, t: TypeId) -> String {
        stave_sema::types::display(&self.ov, &Names { prog: self.prog, env: self.env }, t)
    }

    /// Whether dropping a value of `t` runs code ([`stave_sema::mono::needs_drop`] under the
    /// body's generic params: exact for a concrete type, "some instance may" otherwise).
    pub fn needs_drop(&mut self, t: TypeId) -> bool {
        if self.is_unknown(t) {
            return false;
        }
        let h = t.0 as usize % HOT;
        if self.hot_drop[h].0 == t {
            return self.hot_drop[h].1;
        }
        let w = World { prog: self.prog, sigs: self.sigs };
        let env = self.env;
        let mut memo = std::mem::take(&mut self.memo(t).drop);
        let r = stave_sema::mono::needs_drop(&w, &mut self.ov, t, env, &mut memo);
        self.memo(t).drop = memo;
        self.hot_drop[h] = (t, r);
        r
    }

    /// Whether dropping a value of `t` may run a `drop(&mut self)` on a value that holds
    /// references: an ADT with a `Drop` impl that is ref-like, reached through fields, enum
    /// payloads, tuple and array elements, and type arguments (as fields), or a generic param that
    /// may be both a view and not Copy. Such a destructor can read and write what the references
    /// point to, so the drop is an access of everything the value reaches, not only of its own
    /// storage. A value that holds no reference reaches nothing borrowed through its destructor;
    /// fn values and references have no drop glue. Unknown types: yes.
    pub fn drop_reaches_refs(&mut self, t: TypeId) -> bool {
        if let Some(&b) = self.memo(t).deep.get(&t) {
            return b;
        }
        let mut met = false;
        let r = self.drop_reaches_d(t, &mut Vec::new(), &mut met);
        self.memo(t).deep.insert(t, r);
        r
    }

    /// `on`: the types being walked (a type met again reaches nothing new); `met`: set when one
    /// was met. The answer of a type whose walk met none is final and kept, so each type is
    /// walked once; the outermost answer is kept by the caller. Fields are walked by value, so
    /// the recursion is as deep as the type.
    fn drop_reaches_d(&mut self, t: TypeId, on: &mut Vec<TypeId>, met: &mut bool) -> bool {
        if self.is_unknown(t) {
            return true;
        }
        if on.contains(&t) {
            *met = true;
            return false;
        }
        if !self.ref_like(t) || !self.needs_drop(t) {
            return false;
        }
        if let Some(&b) = self.memo(t).deep.get(&t) {
            return b;
        }
        let outer_met = std::mem::replace(met, false);
        on.push(t);
        let r = match self.kind(t) {
            TypeKind::Adt { def, args } => {
                self.has_drop_impl(t) || {
                    let fields: Vec<TypeId> = self
                        .sigs
                        .adt(def)
                        .map(|a| a.variants.iter().flat_map(|v| v.fields.iter().map(|f| f.ty)).collect())
                        .unwrap_or_default();
                    fields.into_iter().any(|f| {
                        let ft = self.ov.subst(f, &args, None);
                        self.drop_reaches_d(ft, on, met)
                    })
                }
            }
            TypeKind::Tuple(ts) => ts.iter().any(|&x| self.drop_reaches_d(x, on, met)),
            TypeKind::Array { elem, .. } => self.drop_reaches_d(elem, on, met),
            // ref-like and with drop glue: a view-bounded param that is not Copy, or a type
            // this walk does not take apart
            _ => true,
        };
        on.pop();
        if !*met {
            self.memo(t).deep.insert(t, r);
        }
        *met |= outer_met;
        r
    }

    /// Whether `t` is an ADT with an `impl Drop` of its own (not only drop glue of its fields):
    /// [`stave_sema::mono::drop_impl`].
    pub fn has_drop_impl(&mut self, t: TypeId) -> bool {
        let w = World { prog: self.prog, sigs: self.sigs };
        stave_sema::mono::drop_impl(&w, &mut self.ov, t)
    }

    /// The pointee of a reference or raw pointer.
    pub fn deref(&self, t: TypeId) -> Option<(TypeId, DerefKind)> {
        match self.ov.kind(t) {
            TypeKind::Ref { mutable, inner } => {
                Some((*inner, if *mutable { DerefKind::Mut } else { DerefKind::Shared }))
            }
            TypeKind::Ptr { inner, .. } => Some((*inner, DerefKind::Raw)),
            _ => None,
        }
    }

    /// The element type of an array or slice (`NONE` otherwise).
    pub fn elem(&self, t: TypeId) -> TypeId {
        match self.ov.kind(t) {
            TypeKind::Array { elem, .. } | TypeKind::Slice { elem, .. } => *elem,
            _ => TypeId::NONE,
        }
    }

    /// The `[T]` of the elements of a `std.vec.Vec<T>` type `t` (`NONE` for a type without a
    /// first type argument).
    pub fn elems_ty(&mut self, t: TypeId) -> TypeId {
        let elem = match self.ov.kind(t) {
            TypeKind::Adt { args, .. } => match args.first() {
                Some(GArg::Type(e)) => *e,
                _ => return TypeId::NONE,
            },
            _ => return TypeId::NONE,
        };
        self.ov.intern(TypeKind::Slice { elem, align: 0 })
    }

    /// Field `index` of variant `variant` of `t` (struct: variant 0; tuple element; range end).
    pub fn field_ty(&mut self, t: TypeId, variant: u32, index: u32) -> TypeId {
        match self.kind(t) {
            TypeKind::Tuple(ts) => ts.get(index as usize).copied().unwrap_or(TypeId::NONE),
            TypeKind::Range { elem, .. } => elem,
            TypeKind::Adt { def, args } => {
                let f = self
                    .sigs
                    .adt(def)
                    .and_then(|a| a.variants.get(variant as usize))
                    .and_then(|v| v.fields.get(index as usize))
                    .map(|f| f.ty);
                match f {
                    Some(f) => self.ov.subst(f, &args, None),
                    None => TypeId::NONE,
                }
            }
            _ => TypeId::NONE,
        }
    }

    /// The index of the field named `name` (text) of struct type `t`, with its type.
    pub fn field_by_name(&mut self, t: TypeId, name: &str) -> Option<(u32, TypeId)> {
        let TypeKind::Adt { def, .. } = self.kind(t) else { return None };
        let i = self
            .sigs
            .adt(def)?
            .variants
            .first()?
            .fields
            .iter()
            .position(|f| self.prog.strings.get(f.name) == name)?;
        Some((i as u32, self.field_ty(t, 0, i as u32)))
    }

    /// The name of field `index` of variant `variant` of `t` (`None`: a tuple element).
    pub fn field_name(&self, t: TypeId, variant: u32, index: u32) -> Option<String> {
        let TypeKind::Adt { def, .. } = self.ov.kind(t) else { return None };
        let f = self.sigs.adt(*def)?.variants.get(variant as usize)?.fields.get(index as usize)?;
        if f.name.is_none() {
            return None;
        }
        Some(self.prog.strings.get(f.name).to_string())
    }

    pub fn subst(&mut self, t: TypeId, args: &[GArg], self_ty: Option<TypeId>) -> TypeId {
        if t.is_none() {
            return t;
        }
        self.ov.subst(t, args, self_ty)
    }

    /// The payload type of `Option<T>` / `Result<T, E>` (`NONE` otherwise).
    pub fn payload(&self, t: TypeId) -> TypeId {
        match self.ov.kind(t) {
            TypeKind::Adt { def, args } if *def == self.sigs.lang.option || *def == self.sigs.lang.result => {
                match args.first() {
                    Some(GArg::Type(x)) => *x,
                    _ => TypeId::NONE,
                }
            }
            _ => TypeId::NONE,
        }
    }

    pub fn is_never(&self, t: TypeId) -> bool {
        matches!(self.ov.kind(t), TypeKind::Never)
    }
}

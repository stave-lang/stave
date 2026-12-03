//! The locks a body holds at its calls, joins, and drops, for the rank check
//! ([`stave_sema::ranks`]).
//!
//! Each local tracks initialization (`live`) separately from which lock-holding parts of its static
//! type it may actually contain: forward dataflow over the CFG, union at joins. Constructing an
//! aggregate or pure value (`Option.None`, `Result.Ok(0u32)`, or a multi-variant enum arm holding
//! only one variant's guard) propagates only the parts held by its operands, while calls, derefs,
//! untracked places, partial writes, and `&mut` borrows fail closed on the affected parts. A
//! local stops holding locks and being initialized when moved out, dropped as a whole, or dead.
//! At a call, the locals the call's arguments move out as a whole are not counted: the callee
//! holds them, and its own calls are checked in its body. A drop runs the type's drop glue: it is
//! checked like a call, without the local it drops, and, when the dropped value itself may hold a
//! lock, against the guards inside it ([`HeldAt::own`]). The drops are the CFG's drop
//! statements, which are the body's drop schedule ([`stave_sema::drops`]): a scope or statement
//! end, an exit, a part a pattern ignores, the old value of an assignment (behind a dereference
//! the assignment itself stands for it). The types a body really drops (a drop of a value that may
//! be initialized) are reported for every body: the call graph's drop edges (every type a body
//! makes or owns) narrowed to them, a constructor that returns its value drops nothing.

use stave_sema::ranks::{At, Held, HeldAt, Part};

use crate::bits::Bits;
use crate::cfg::{Body, LocalId, OpKind, Operand, Rvalue, StmtKind};
use crate::loans::for_each_op;
use crate::ty::Tys;

/// The locks of one body (nested bodies are scanned separately).
#[derive(Default)]
pub struct Scan {
    pub sites: Vec<HeldAt>,
    pub any: Vec<Held>,
    pub calls: Vec<u32>,
    /// Whether any local of the body may hold a lock.
    pub holds: bool,
    /// The local types of the body's type overlay (the [`At::Drop`] types index them).
    pub types: Vec<stave_sema::types::TypeKind>,
    /// The types of the values the body may drop (typeck's table); `None`: one is a type of the
    /// body's overlay only.
    pub drops: Option<Vec<stave_sema::TypeId>>,
}

/// Whether two [`Part`] entries denote the same guard type or view type parameter (ignoring
/// overlay-vs-canonical `TypeId` differences in `Part::Guard::ty`).
fn same_part(a: &Part, b: &Part) -> bool {
    match (a, b) {
        (Part::Guard { rank: ra, text: ta, .. }, Part::Guard { rank: rb, text: tb, .. }) => {
            ra == rb && ta == tb
        }
        (Part::Param(i), Part::Param(j)) => i == j,
        _ => false,
    }
}

/// The locals a statement moves out or ends as a whole.
fn ended(k: &StmtKind, mut f: impl FnMut(LocalId)) {
    let whole = |o: &Operand| (o.kind == OpKind::Move && o.place.proj.is_empty()).then_some(o.place.local);
    match k {
        StmtKind::Assign { rv, .. } => for_each_op(rv, |o| {
            if let Some(l) = whole(o) {
                f(l);
            }
        }),
        StmtKind::Read(o) | StmtKind::ReadPrefix(o) | StmtKind::Return(o) => {
            if let Some(l) = whole(o) {
                f(l);
            }
        }
        StmtKind::Drop(p) if p.proj.is_empty() => f(p.local),
        StmtKind::StorageDead(l) => f(*l),
        _ => {}
    }
}

/// For the drop of part `p` of a value: when the statements after it (`rest`) are drops of other
/// parts of the same local and then the move of that whole local, `p` is a part a pattern ignores
/// (stave-borrow `cfg`, `destructure`): the types of the parts dropped after it.
fn later_parts(rest: &[crate::cfg::Stmt], p: &crate::cfg::Place) -> Option<Vec<stave_sema::TypeId>> {
    let mut out = Vec::new();
    for s in rest {
        match &s.kind {
            StmtKind::Drop(q) if q.local == p.local && !q.proj.is_empty() => out.push(q.ty),
            StmtKind::Read(o) if o.place.local == p.local && o.place.proj.is_empty() => {
                return Some(out);
            }
            _ => return None,
        }
    }
    None
}

/// Per-body state layout for [`scan`].
///
/// Bit layout of a state `Bits(n + 2 * nparts)`:
/// - `0..n`: `live` (local may be initialized)
/// - `n .. n + nparts`: local held part `(i, k)` (`i < ncand`, `k < parts[i].len()`)
/// - `n + nparts .. n + 2 * nparts`: return-slot held part `(i, k)`
struct Cx {
    idx: Vec<u32>,
    parts: Vec<Vec<Part>>,
    local_of: Vec<LocalId>,
    base: Vec<usize>,
    ncand: usize,
    n: usize,
    nparts: usize,
    memo: Vec<(stave_sema::TypeId, Vec<Part>)>,
}

impl Cx {
    fn own_idx(&mut self, tys: &mut Tys<'_>, t: stave_sema::TypeId) -> Option<usize> {
        if t.is_none() || tys.is_unknown(t) {
            return None;
        }
        if let Some(k) = self.memo.iter().position(|m| m.0 == t) {
            return Some(k);
        }
        let ps = stave_sema::ranks::lock_parts(&mut tys.ov, tys.prog, tys.sigs, tys.env, t);
        self.memo.push((t, ps));
        Some(self.memo.len() - 1)
    }

    fn own(&mut self, tys: &mut Tys<'_>, t: stave_sema::TypeId) -> &[Part] {
        match self.own_idx(tys, t) {
            Some(k) => &self.memo[k].1,
            None => &[],
        }
    }

    fn cand(&self, l: LocalId) -> Option<usize> {
        self.idx.get(l as usize).copied().filter(|&i| (i as usize) < self.ncand).map(|i| i as usize)
    }

    fn clear_held(&self, st: &mut Bits, i: usize) {
        for k in 0..self.parts[i].len() {
            st.remove(self.n + self.base[i] + k);
        }
    }

    fn end_local(&self, st: &mut Bits, l: LocalId) {
        if let Some(&i) = self.idx.get(l as usize)
            && i != u32::MAX
        {
            st.remove(i as usize);
            if (i as usize) < self.ncand {
                self.clear_held(st, i as usize);
            }
        }
    }

    fn set_mask(&self, st: &mut Bits, offset: usize, i: usize, mask: &[bool]) {
        for (d, &set) in mask.iter().enumerate() {
            if set {
                st.insert(offset + self.base[i] + d);
            }
        }
    }

    /// Marks indices in `out` (parallel to `self.parts[dest_cand]`) matching `ty` (or all when
    /// `ty` is `None` or unknown).
    fn mark_mask(
        &mut self,
        dest_cand: usize,
        ty: Option<stave_sema::TypeId>,
        out: &mut [bool],
        tys: &mut Tys<'_>,
    ) {
        match ty.map(|t| self.own_idx(tys, t)) {
            None | Some(None) => out.fill(true),
            Some(Some(m)) => {
                for (d, dp) in self.parts[dest_cand].iter().enumerate() {
                    if self.memo[m].1.iter().any(|q| same_part(dp, q)) {
                        out[d] = true;
                    }
                }
            }
        }
    }

    /// Marks part bits of candidate `i` at `offset` (`self.n` or `self.n + self.nparts`) matching
    /// `ty` (or all parts when `ty` is `None` or unknown).
    fn mark_ty(
        &mut self,
        st: &mut Bits,
        offset: usize,
        i: usize,
        ty: Option<stave_sema::TypeId>,
        tys: &mut Tys<'_>,
    ) {
        let mut mask = vec![false; self.parts[i].len()];
        self.mark_mask(i, ty, &mut mask, tys);
        self.set_mask(st, offset, i, &mask);
    }

    /// Marks `out` (parallel to `self.parts[dest_cand]`) for any lock parts `o` may hold under `st`.
    fn mark_from_op(
        &mut self,
        st: &Bits,
        o: &Operand,
        dest_cand: usize,
        out: &mut [bool],
        tys: &mut Tys<'_>,
    ) {
        if o.kind == OpKind::Const {
            return;
        }
        if !o.place.has_deref()
            && let Some(j) = self.cand(o.place.local)
        {
            let sub = (!o.place.proj.is_empty()).then(|| self.own_idx(tys, o.place.ty));
            for k in 0..self.parts[j].len() {
                if !st.contains(self.n + self.base[j] + k) {
                    continue;
                }
                let p = &self.parts[j][k];
                let keep = match sub {
                    None | Some(None) => true,
                    Some(Some(m)) => self.memo[m].1.iter().any(|q| same_part(p, q)),
                };
                if keep {
                    for (d, dp) in self.parts[dest_cand].iter().enumerate() {
                        if same_part(dp, p) {
                            out[d] = true;
                        }
                    }
                }
            }
            return;
        }
        self.mark_mask(dest_cand, Some(o.place.ty), out, tys);
    }

    fn step(&mut self, k: &StmtKind, st: &mut Bits, tys: &mut Tys<'_>) {
        // A returned lock-holding local leaves its local slot (`Drop` in `exit_path` does not run
        // on it), while its held lock parts stay held in the return slot (`n + nparts + ..`) across
        // the exit's joins and other drops.
        if let StmtKind::Return(o) = k
            && o.kind != OpKind::Const
            && !o.place.has_deref()
            && let Some(i) = self.cand(o.place.local)
        {
            let mut mask = vec![false; self.parts[i].len()];
            self.mark_from_op(st, o, i, &mut mask, tys);
            self.set_mask(st, self.n + self.nparts, i, &mask);
        }
        let assign = match k {
            StmtKind::Assign { dest, rv, .. } => {
                let mask = self.cand(dest.local).map(|i| {
                    let mut mask = vec![false; self.parts[i].len()];
                    match rv {
                        Rvalue::Use(o) => self.mark_from_op(st, o, i, &mut mask, tys),
                        Rvalue::Agg(ops) | Rvalue::Pure(ops) => {
                            for o in ops {
                                self.mark_from_op(st, o, i, &mut mask, tys);
                            }
                        }
                        Rvalue::Call { .. } | Rvalue::Ref { .. } => {
                            let ty = (!dest.proj.is_empty()).then_some(dest.ty);
                            self.mark_mask(i, ty, &mut mask, tys);
                        }
                    }
                    mask
                });
                Some((dest, rv, mask))
            }
            _ => None,
        };
        ended(k, |l| self.end_local(st, l));
        if let Some((dest, rv, mask)) = assign {
            if let Some(&i) = self.idx.get(dest.local as usize)
                && i != u32::MAX
            {
                st.insert(i as usize);
                if let Some(mask) = mask {
                    let i = i as usize;
                    if dest.proj.is_empty() && !dest.has_deref() {
                        self.clear_held(st, i);
                    }
                    self.set_mask(st, self.n, i, &mask);
                }
            }
            // A `&mut` borrow of a candidate local may store guards through the reference later.
            if let Rvalue::Ref { place, mutable: true, .. } = rv
                && let Some(j) = self.cand(place.local)
            {
                let ty = (!place.proj.is_empty()).then_some(place.ty);
                self.mark_ty(st, self.n, j, ty, tys);
            }
        }
    }

    fn holding(&self, st: &Bits) -> bool {
        st.iter().any(|i| i >= self.n)
    }

    fn live(&self, st: &Bits, l: LocalId) -> bool {
        match self.idx.get(l as usize) {
            Some(&i) if i != u32::MAX => st.contains(i as usize),
            _ => true,
        }
    }

    fn held(&self, body: &Body, st: &Bits) -> Vec<Held> {
        let mut out = Vec::new();
        for i in 0..self.ncand {
            let ps: Vec<Part> = self.parts[i]
                .iter()
                .enumerate()
                .filter(|&(k, _)| {
                    st.contains(self.n + self.base[i] + k)
                        || st.contains(self.n + self.nparts + self.base[i] + k)
                })
                .map(|(_, p)| p.clone())
                .collect();
            if !ps.is_empty() {
                out.push(Held { parts: ps, span: body.locals[self.local_of[i] as usize].span });
            }
        }
        out
    }
}

/// Scans `body`: `rpo` is the reverse postorder of its reachable blocks, `ref_like` whether a
/// type of one of its locals is ref-like.
pub fn scan(
    body: &Body,
    rpo: &[u32],
    ref_like: &dyn Fn(stave_sema::TypeId) -> bool,
    tys: &mut Tys<'_>,
) -> Scan {
    let mut out = Scan { drops: Some(Vec::new()), ..Scan::default() };
    let mut drops_any = false;
    for b in &body.blocks {
        for s in &b.stmts {
            if let StmtKind::Assign { rv: Rvalue::Call { tok, .. }, .. } = &s.kind {
                out.calls.push(*tok);
            }
            drops_any |= matches!(&s.kind, StmtKind::Drop(_) | StmtKind::Assign { init: false, .. });
        }
    }
    // the locals that may hold a lock, with their parts (each type walked once), first
    let mut parts: Vec<Vec<Part>> = Vec::new();
    let mut idx: Vec<u32> = vec![u32::MAX; body.locals.len()];
    let mut memo: Vec<(stave_sema::TypeId, Vec<Part>)> = Vec::new();
    for (i, l) in body.locals.iter().enumerate() {
        if l.ty.is_none() || !ref_like(l.ty) {
            continue;
        }
        let ps = match memo.iter().find(|m| m.0 == l.ty) {
            Some(m) => m.1.clone(),
            None => {
                let ps = stave_sema::ranks::lock_parts(&mut tys.ov, tys.prog, tys.sigs, tys.env, l.ty);
                memo.push((l.ty, ps.clone()));
                ps
            }
        };
        if !ps.is_empty() {
            idx[i] = parts.len() as u32;
            parts.push(ps);
        }
    }
    let ncand = parts.len();
    out.holds = ncand > 0;
    if !out.holds && !drops_any {
        return out;
    }
    // then the locals with drop glue: a drop runs only on a value that may be initialized
    for (i, l) in body.locals.iter().enumerate() {
        if idx[i] == u32::MAX && !l.ty.is_none() && tys.needs_drop(l.ty) {
            idx[i] = parts.len() as u32;
            parts.push(Vec::new());
        }
    }
    // tracked index -> local (candidates were numbered first, the locals with drop glue after)
    let n = parts.len();
    let mut local_of: Vec<LocalId> = vec![0; n];
    for (l, &i) in idx.iter().enumerate() {
        if i != u32::MAX {
            local_of[i as usize] = l as LocalId;
        }
    }
    let mut base = Vec::with_capacity(ncand);
    let mut nparts = 0usize;
    for ps in &parts[..ncand] {
        base.push(nparts);
        nparts += ps.len();
    }
    let mut cx = Cx { idx, parts, local_of, base, ncand, n, nparts, memo };
    let mut entry: Vec<Option<Bits>> = vec![None; body.blocks.len()];
    let mut init = Bits::new(cx.n + 2 * cx.nparts);
    for (i, l) in body.locals.iter().enumerate() {
        if l.param.is_some() && cx.idx[i] != u32::MAX {
            let ti = cx.idx[i] as usize;
            init.insert(ti);
            if ti < cx.ncand {
                cx.mark_ty(&mut init, cx.n, ti, None, tys);
            }
        }
    }
    if !body.blocks.is_empty() {
        entry[0] = Some(init);
    }
    loop {
        let mut changed = false;
        for &b in rpo {
            let Some(mut st) = entry[b as usize].clone() else { continue };
            for s in &body.blocks[b as usize].stmts {
                cx.step(&s.kind, &mut st, tys);
            }
            for &succ in body.blocks[b as usize].term.succs() {
                match &mut entry[succ as usize] {
                    Some(e) => changed |= e.union_with(&st),
                    slot @ None => {
                        *slot = Some(st.clone());
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut dropped: Vec<stave_sema::TypeId> = Vec::new();
    let mut any = Bits::new(cx.n + 2 * cx.nparts);
    for &b in rpo {
        let Some(mut st) = entry[b as usize].clone() else { continue };
        let stmts = &body.blocks[b as usize].stmts;
        for (si, s) in stmts.iter().enumerate() {
            any.union_with(&st);
            // the drops that may run, and what they drop (an assignment through a dereference
            // drops the old value; any other has a drop statement before it)
            let drop = match &s.kind {
                StmtKind::Drop(p) if cx.live(&st, p.local) => Some((p.ty, Some(p))),
                StmtKind::Assign { dest, init: false, .. }
                    if dest.has_deref() && cx.live(&st, dest.local) && tys.needs_drop(dest.ty) =>
                {
                    Some((dest.ty, None))
                }
                _ => None,
            };
            if let Some((t, _)) = drop {
                dropped.push(t);
            }
            match &s.kind {
                StmtKind::Assign { rv: Rvalue::Call { tok, args, .. }, .. } if cx.holding(&st) => {
                    let mut at = st.clone();
                    for a in args {
                        if a.kind == OpKind::Move
                            && a.place.proj.is_empty()
                            && let Some(i) = cx.cand(a.place.local)
                        {
                            cx.clear_held(&mut at, i);
                        }
                    }
                    if cx.holding(&at) {
                        out.sites.push(HeldAt {
                            at: At::Call(*tok),
                            span: s.span,
                            held: cx.held(body, &at),
                            own: None,
                        });
                    }
                }
                StmtKind::Read(o) if cx.holding(&st) => {
                    if let Some(&(_, scope)) = body.joins.iter().find(|j| j.0 == o.place.local) {
                        out.sites.push(HeldAt {
                            at: At::Join(scope),
                            span: s.span,
                            held: cx.held(body, &st),
                            own: None,
                        });
                    }
                }
                _ => {}
            }
            // a drop runs the type's drop glue: a call, holding all but what it drops, and
            // what the dropped value holds itself until the glue reaches it
            if let Some((t, whole)) = drop {
                let inner = !cx.own(tys, t).is_empty();
                let mut at = st.clone();
                // A part a pattern ignores is dropped where the pattern binds, before the value
                // it takes apart moves. Of that value, the parts bound are the bindings' by
                // then, the ignored parts before this one are gone, and the ones after it are
                // still inside: those are held, the value as a whole is not.
                let later =
                    whole.filter(|p| !p.proj.is_empty()).and_then(|p| later_parts(&stmts[si + 1..], p));
                let mut more: Vec<Held> = Vec::new();
                if let Some(p) = whole
                    && (p.proj.is_empty() || later.is_some())
                    && let Some(i) = cx.cand(p.local)
                {
                    cx.clear_held(&mut at, i);
                }
                if let (Some(p), Some(ts)) = (whole, later) {
                    let cand = cx.cand(p.local);
                    for q in ts {
                        let Some(m) = cx.own_idx(tys, q) else { continue };
                        let ps: Vec<Part> = match cand {
                            Some(i) => cx.memo[m]
                                .1
                                .iter()
                                .filter(|qp| {
                                    cx.parts[i].iter().enumerate().any(|(k, lp)| {
                                        st.contains(cx.n + cx.base[i] + k) && same_part(lp, qp)
                                    })
                                })
                                .cloned()
                                .collect(),
                            None => cx.memo[m].1.clone(),
                        };
                        if !ps.is_empty() {
                            more.push(Held { parts: ps, span: body.locals[p.local as usize].span });
                        }
                    }
                }
                if cx.holding(&at) || inner || !more.is_empty() {
                    let own = inner.then(|| match whole {
                        Some(p) => body.locals[p.local as usize].span,
                        None => s.span,
                    });
                    let mut held = cx.held(body, &at);
                    held.extend(more);
                    out.sites.push(HeldAt { at: At::Drop(t), span: s.span, held, own });
                    out.holds = true;
                }
            }
            cx.step(&s.kind, &mut st, tys);
        }
    }
    dropped.sort_unstable();
    dropped.dedup();
    out.drops = if dropped.iter().any(|t| t.is_local()) { None } else { Some(dropped) };
    out.any = cx.held(body, &any);
    out
}

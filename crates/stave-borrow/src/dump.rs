//! The `mir` dump (stage-gates.md): each borrow-checkable body's CFG as the builder leaves it,
//! one section per body. The `flow` dump ([`Trace`]) names blocks, locals, and loans by the
//! numbers fixed here.
//!
//! Every id the text shows is the rank of a key the printed text itself fixes, never a creation
//! or recursion order of the builder, so a second builder with other data structures prints the
//! same bytes for the same CFG:
//! - blocks: the preorder of a depth-first walk from the entry that takes the successors in
//!   order, then the blocks the entry does not reach (their calls, loans, and moves are read by
//!   the lock-rank scan, the liveness, and the reports) by further walks, each from the block
//!   with the least key among those left that no block left leads to (among all, when only
//!   cycles are left); the key of a block: its statement nodes, then its successors' numbers;
//! - locals: the params by index, then the captures by binding node, then every other local in
//!   the order the printed lines first name it (blocks, then findings); a local no line names
//!   is not printed;
//! - loans: in the order the printed lines first name them;
//! - types: the rank of the key among the types the section names and the components of their
//!   keys, in the canonical type-key order (as `types`);
//! - nested bodies (closures, `spawn`) by `k`, the index of their `fn` / `spawn` token among
//!   the fn's closure bodies (stave-sema `closures`, the `@<inst>.<k>` of the IR text).

use std::fmt::Write;

use rustc_hash::{FxHashMap, FxHashSet};
use stave_diag::Span;
use stave_sema::DeclId;
use stave_sema::drops::{Head, Made, Owner, Point, Runs};
use stave_sema::itemcx::ItemCx;
use stave_sema::temps::Bound;
use stave_sema::types::{Interner, Overlay, TypeId};

use crate::cfg::{
    Body, GuardEffect, LoanId, LocalId, MoveOut, OpKind, Operand, PartFix, Place, Proj, Rvalue, StmtKind,
    TempEnd, Terminator,
};
use crate::set::Set;
use crate::ty::{DerefKind, Flows};

/// What a section's header says of its body.
#[derive(Clone, Copy, Debug)]
pub enum State {
    Ok,
    /// A type error: the body is not borrow checked.
    Error,
    Unsupported(&'static str),
    Internal(&'static str),
}

/// `body d<D>[.<k>] I N STATE`.
pub fn header(out: &mut String, decl: DeclId, k: Option<u32>, item: u32, node: u32, state: State) {
    let _ = write!(out, "body d{}", decl.0);
    if let Some(k) = k {
        let _ = write!(out, ".{k}");
    }
    let _ = write!(out, " {item} {node} ");
    let _ = match state {
        State::Ok => writeln!(out, "ok"),
        State::Error => writeln!(out, "error"),
        State::Unsupported(why) => writeln!(out, "unsupported \"{why}\""),
        State::Internal(why) => writeln!(out, "internal \"{why}\""),
    };
}

/// The sections of top body `body` of decl `decl` (fn node `fn_node`): its own, then, when it is
/// checked, those of the bodies nested in it in `k` order. A body that is not checked has only
/// its header: what the builder made of it is partial.
pub fn sections(
    out: &mut String,
    icx: &ItemCx<'_>,
    ov: &Overlay<'_>,
    decl: DeclId,
    fn_node: u32,
    body: &Body,
) {
    let item = icx.item.0;
    if let Some(why) = body.internal {
        return header(out, decl, None, item, fn_node, State::Internal(why));
    }
    if let Some(why) = body.unsupported {
        return header(out, decl, None, item, fn_node, State::Unsupported(why));
    }
    header(out, decl, None, item, fn_node, State::Ok);
    body_text(out, ov, body);
    for (k, node, b) in nested_by_k(icx, fn_node, body) {
        header(out, decl, Some(k), item, node, State::Ok);
        body_text(out, ov, b);
    }
}

/// Canonical numbers of one body's blocks, locals, loans, and types: the ids of its `mir`
/// section, which the `borrow` and `flow` dumps print too.
pub(crate) struct Num {
    /// By block, local, loan of the body: its number (`u32::MAX`: none).
    pub(crate) block: Vec<u32>,
    blocks: Vec<u32>,
    pub(crate) local: Vec<u32>,
    locals: Vec<LocalId>,
    pub(crate) loan: Vec<u32>,
    loans: Vec<LoanId>,
    /// By local: its type.
    lty: Vec<TypeId>,
    /// The types of the places that print one ([`Num::shows_ty`]).
    place_tys: Vec<TypeId>,
    /// The type table, once it is made: places print their types from then on.
    tnum: Option<FxHashMap<TypeId, u32>>,
}

impl Num {
    /// Whether place `p` prints its type: a projection, or a type other than its local's.
    fn shows_ty(&self, p: &Place) -> bool {
        !p.proj.is_empty() || self.lty.get(p.local as usize) != Some(&p.ty)
    }

    fn place(&mut self, p: &Place) {
        self.local(p.local);
        if self.shows_ty(p) {
            self.place_tys.push(p.ty);
        }
    }

    fn local(&mut self, l: LocalId) {
        if let Some(x) = self.local.get_mut(l as usize)
            && *x == u32::MAX
        {
            *x = self.locals.len() as u32;
            self.locals.push(l);
        }
    }

    fn loan(&mut self, body: &Body, mut l: LoanId) {
        while let Some(x) = self.loan.get_mut(l as usize) {
            if *x != u32::MAX {
                return;
            }
            *x = self.loans.len() as u32;
            self.loans.push(l);
            let loan = &body.loans[l as usize];
            self.place(&loan.place);
            match loan.whole {
                Some(w) => l = w,
                None => return,
            }
        }
    }

    fn op(&mut self, o: &Operand) {
        if o.kind != OpKind::Const {
            self.place(&o.place);
        }
    }

    fn stmt(&mut self, body: &Body, k: &StmtKind) {
        match k {
            StmtKind::Assign { dest, rv, .. } => {
                self.place(dest);
                match rv {
                    Rvalue::Use(o) => self.op(o),
                    Rvalue::Ref { place, loan, .. } => {
                        self.place(place);
                        self.loan(body, *loan);
                    }
                    Rvalue::Agg(os) | Rvalue::Pure(os) | Rvalue::Call { args: os, .. } => {
                        os.iter().for_each(|o| self.op(o))
                    }
                }
            }
            StmtKind::Activate { local, reserved, active } => {
                self.local(*local);
                self.loan(body, *reserved);
                self.loan(body, *active);
            }
            StmtKind::Read(o) | StmtKind::ReadPrefix(o) | StmtKind::Return(o) => self.op(o),
            StmtKind::Drop(p) => self.place(p),
            StmtKind::StorageDead(l) => self.local(*l),
        }
    }
}

/// One builder finding, with its sort key (kind, file, offset).
enum Find<'b> {
    Move(&'b Place, Span, &'b MoveOut),
    Guard(Span, &'b GuardEffect),
    TempWrite(Span),
}

impl Find<'_> {
    fn key(&self) -> (u8, u32, u32) {
        match self {
            Find::Move(_, s, _) => (0, s.file.0, s.offset),
            Find::Guard(s, _) => (1, s.file.0, s.offset),
            Find::TempWrite(s) => (2, s.file.0, s.offset),
        }
    }

    fn places(&self) -> [Option<&Place>; 2] {
        match self {
            Find::Move(p, _, why) => match why {
                MoveOut::Drop(q) | MoveOut::Part(q, _) => [Some(*p), Some(q)],
                _ => [Some(*p), None],
            },
            Find::Guard(_, e) => match e {
                GuardEffect::Move(p)
                | GuardEffect::Assign(p)
                | GuardEffect::MutBorrow(p)
                | GuardEffect::Bind(p, _) => [Some(p), None],
                GuardEffect::Try => [None, None],
            },
            Find::TempWrite(_) => [None, None],
        }
    }
}

/// Numbers every block: the preorder of the walk from the entry, then the blocks it does not
/// reach by walks from the least-keyed block left, one no block left leads to if there is one.
/// The key: the block's statement nodes, then its successors' numbers (`u32::MAX`: none yet).
fn number_blocks(b: &Body, num: &mut Num) {
    let walk = |num: &mut Num, from: u32| {
        let mut stack: Vec<u32> = vec![from];
        while let Some(x) = stack.pop() {
            match num.block.get_mut(x as usize) {
                Some(n) if *n == u32::MAX => *n = num.blocks.len() as u32,
                _ => continue,
            }
            num.blocks.push(x);
            stack.extend(b.blocks[x as usize].term.succs().iter().rev());
        }
    };
    walk(num, 0);
    let n = b.blocks.len();
    while num.blocks.len() < n {
        let left: Vec<usize> = (0..n).filter(|&x| num.block[x] == u32::MAX).collect();
        let mut led = vec![false; n];
        for &x in &left {
            for &s in b.blocks[x].term.succs() {
                led[s as usize] = true;
            }
        }
        let key = |x: usize| -> (Vec<u32>, Vec<u32>) {
            let blk = &b.blocks[x];
            (
                blk.stmts.iter().map(|s| s.node).collect(),
                blk.term.succs().iter().map(|&s| num.block[s as usize]).collect(),
            )
        };
        let roots: Vec<usize> = left.iter().copied().filter(|&x| !led[x]).collect();
        let pool = if roots.is_empty() { &left } else { &roots };
        let start = pool.iter().copied().min_by_key(|&x| key(x)).unwrap_or(left[0]);
        walk(num, start as u32);
    }
}

/// What an assignment's set part leaves out (the `flow` dump's default): the set of its own loan
/// alone, the empty set, or nothing (`activate`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum LeftOut {
    Loan(LoanId),
    Empty,
    None,
}

/// The `flow` lines of one body (stage-gates.md), written by the checker's own walk
/// ([`crate::check`]) as it goes, in the ids of the body's `mir` section.
pub(crate) struct Trace {
    num: Num,
    /// By param index: the number of the param's local (a capture's, in a nested body).
    param_local: Vec<u32>,
    nloans: usize,
    /// By block number: the block's lines.
    blocks: Vec<String>,
    /// By loan: 0, or 1 plus whether it was live before the statement being stepped, once its
    /// count reached or left zero in it.
    pub(crate) was: Vec<u8>,
    /// The loans `was` marks, in order.
    pub(crate) changed: Vec<LoanId>,
    keys: Vec<(u32, u32, bool)>,
}

impl Trace {
    pub(crate) fn new(b: &Body) -> Trace {
        let (num, _) = Num::of(b);
        let mut param_local = vec![u32::MAX; b.n_params()];
        for (i, l) in b.locals.iter().enumerate() {
            if let Some(x) = l.param.and_then(|p| param_local.get_mut(p as usize)) {
                *x = num.local[i];
            }
        }
        Trace {
            param_local,
            nloans: b.loans.len(),
            blocks: vec![String::new(); b.blocks.len()],
            was: vec![0; b.loans.len()],
            changed: Vec::new(),
            keys: Vec::new(),
            num,
        }
    }

    /// `{A A ..}`: the loans by number, then per local by number its `p` and then its `c`.
    fn set(&mut self, out: &mut String, s: &Set) {
        self.keys.clear();
        for a in s.iter() {
            if a < self.nloans {
                self.keys.push((0, self.num.loan[a], false));
            } else {
                let k = a - self.nloans;
                let l = self.param_local.get(k / 2).copied().unwrap_or(u32::MAX);
                self.keys.push((1, l, k % 2 == 1));
            }
        }
        self.keys.sort_unstable();
        out.push('{');
        for (i, &(kind, n, copy)) in self.keys.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            out.push(match (kind, copy) {
                (0, _) => 'L',
                (_, false) => 'p',
                (_, true) => 'c',
            });
            opt_or(out, n, '?');
        }
        out.push('}');
    }

    /// Whether `s` is what local `l` holds where nothing borrowed into it: `{p<own>}` for a
    /// param or capture, `{}` for any other local.
    fn entry_default(&self, body: &Body, l: LocalId, s: &Set) -> bool {
        match body.locals[l as usize].param {
            Some(p) => s.len() == 1 && s.contains(self.nloans + 2 * p as usize),
            None => s.is_empty(),
        }
    }

    /// The `in` line of block `b`: `items` are the tracked locals live or counted at its entry,
    /// each with its set there.
    pub(crate) fn entry(&mut self, body: &Body, b: usize, items: &mut [(LocalId, &Set)]) {
        items.sort_by_key(|x| self.num.local[x.0 as usize]);
        let mut line = String::new();
        for &(l, s) in items.iter() {
            if self.entry_default(body, l, s) {
                continue;
            }
            line.push_str(" l");
            opt_or(&mut line, self.num.local[l as usize], '?');
            self.set(&mut line, s);
        }
        if line.is_empty() {
            return;
        }
        let j = self.num.block[b];
        let out = &mut self.blocks[j as usize];
        let _ = write!(out, "in b{j}");
        out.push_str(&line);
        out.push('\n');
    }

    /// The line of statement `i` of block `b`: the set it writes (`set`: the local, its set
    /// after the statement, what is left out), then the loans `changed` whose liveness the
    /// statement changed, by `holders` after it. Clears `changed`.
    pub(crate) fn stmt(
        &mut self,
        b: usize,
        i: usize,
        set: Option<(LocalId, &Set, LeftOut)>,
        holders: &[u32],
    ) {
        let mut line = String::new();
        if let Some((l, s, d)) = set {
            let left_out = match d {
                LeftOut::Loan(own) => s.len() == 1 && s.contains(own as usize),
                LeftOut::Empty => s.is_empty(),
                LeftOut::None => false,
            };
            if !left_out {
                line.push_str(" l");
                opt_or(&mut line, self.num.local[l as usize], '?');
                self.set(&mut line, s);
            }
        }
        let mut plus: Vec<u32> = Vec::new();
        let mut minus: Vec<u32> = Vec::new();
        for &l in &self.changed {
            let (was, now) = (self.was[l as usize] == 2, holders[l as usize] > 0);
            self.was[l as usize] = 0;
            match (was, now) {
                (false, true) => plus.push(self.num.loan[l as usize]),
                (true, false) => minus.push(self.num.loan[l as usize]),
                _ => {}
            }
        }
        self.changed.clear();
        plus.sort_unstable();
        minus.sort_unstable();
        for (sign, v) in [('+', &plus), ('-', &minus)] {
            for &n in v {
                line.push(' ');
                line.push(sign);
                line.push('L');
                opt_or(&mut line, n, '?');
            }
        }
        if line.is_empty() {
            return;
        }
        let j = self.num.block[b];
        let out = &mut self.blocks[j as usize];
        let _ = write!(out, "b{j}.{i}");
        out.push_str(&line);
        out.push('\n');
    }

    /// The section's lines: the `loan` lines of the loans with `contents`, then the blocks'.
    pub(crate) fn finish(mut self, contents: &[Set]) -> String {
        let mut out = String::new();
        let mut ls: Vec<(u32, usize)> =
            (0..self.nloans).filter(|&l| !contents[l].is_empty()).map(|l| (self.num.loan[l], l)).collect();
        ls.sort_unstable();
        for (n, l) in ls {
            out.push_str("loan L");
            opt_or(&mut out, n, '?');
            out.push(' ');
            self.set(&mut out, &contents[l]);
            out.push('\n');
        }
        for b in &self.blocks {
            out.push_str(b);
        }
        out
    }
}

/// `flow d<D>[.<k>] STATE`.
fn flow_header(out: &mut String, decl: DeclId, k: Option<u32>, state: &str) {
    let _ = write!(out, "flow d{}", decl.0);
    if let Some(k) = k {
        let _ = write!(out, ".{k}");
    }
    let _ = writeln!(out, " {state}");
}

/// The `flow` sections of top body `body` of decl `decl`, whose `mir` section is `ok`: its own,
/// then those of the bodies nested in it by `k`. `lines` holds per body checked whether a store
/// grew a local (state `grown`, no more lines) and its lines. `failed`: the fn is internal after
/// its CFG was built (its dataflow reached no fixpoint): only the fn's header, with the reason.
pub(crate) fn flow_sections(
    out: &mut String,
    icx: &ItemCx<'_>,
    decl: DeclId,
    fn_node: u32,
    body: &Body,
    lines: &[(&Body, bool, String)],
    failed: Option<&str>,
) {
    if let Some(why) = failed {
        return flow_header(out, decl, None, &format!("internal \"{why}\""));
    }
    let section = |out: &mut String, k: Option<u32>, b: &Body| {
        match lines.iter().find(|x| std::ptr::eq(x.0, b)) {
            Some((_, false, text)) => {
                flow_header(out, decl, k, "ok");
                out.push_str(text);
            }
            Some((_, true, _)) => flow_header(out, decl, k, "grown"),
            // every body of a fn that is not internal is checked
            None => flow_header(out, decl, k, "internal \"a body the checker did not walk\""),
        }
    };
    section(out, None, body);
    for (k, _, b) in nested_by_k(icx, fn_node, body) {
        section(out, Some(k), b);
    }
}

/// The bodies nested in top body `body` (fn node `fn_node`), with their `k` and node, by `k`.
fn nested_by_k<'b>(icx: &ItemCx<'_>, fn_node: u32, body: &'b Body) -> Vec<(u32, u32, &'b Body)> {
    if body.nested.is_empty() {
        return Vec::new();
    }
    // k: the closure body's index by its first token; a body nested in a nested body is
    // numbered among the fn's closure bodies too
    let nodes = stave_sema::closures::closure_nodes(icx, fn_node);
    let at: Vec<Span> = nodes.iter().map(|&(n, _)| icx.tok_span(icx.a(n))).collect();
    let mut all: Vec<(u32, u32, &Body)> = Vec::new();
    let mut todo: Vec<&Body> = body.nested.iter().rev().collect();
    while let Some(b) = todo.pop() {
        let k = b.at.and_then(|s| at.iter().position(|x| *x == s)).map_or(u32::MAX, |k| k as u32);
        let node = nodes.get(k as usize).map_or(u32::MAX, |x| x.0);
        all.push((k, node, b));
        todo.extend(b.nested.iter().rev());
    }
    all.sort_by_key(|x| x.0);
    all
}

/// The builder findings of `b`, in the order the `find` indices of [`Num::of`] refer to.
fn finds(b: &Body) -> Vec<Find<'_>> {
    let mut finds: Vec<Find<'_>> = Vec::new();
    finds.extend(b.bad_moves.iter().map(|(p, s, w)| Find::Move(p, *s, w)));
    finds.extend(b.guard_effects.iter().map(|(s, e)| Find::Guard(*s, e)));
    finds.extend(b.temp_writes.iter().map(|(s, _)| Find::TempWrite(*s)));
    finds
}

impl Num {
    /// The numbers of body `b`'s blocks, locals, and loans; the order of its `find` lines.
    pub(crate) fn of(b: &Body) -> (Num, Vec<usize>) {
        let mut num = Num {
            block: vec![u32::MAX; b.blocks.len()],
            blocks: Vec::new(),
            local: vec![u32::MAX; b.locals.len()],
            locals: Vec::new(),
            loan: vec![u32::MAX; b.loans.len()],
            loans: Vec::new(),
            lty: b.locals.iter().map(|l| l.ty).collect(),
            place_tys: Vec::new(),
            tnum: None,
        };
        number_blocks(b, &mut num);
        let mut params: Vec<(u32, LocalId)> = Vec::new();
        let mut caps: Vec<(u32, LocalId)> = Vec::new();
        for (i, l) in b.locals.iter().enumerate() {
            match (l.param, l.capture) {
                (Some(_), Some(_)) => caps.push((l.node, i as LocalId)),
                (Some(p), None) => params.push((p, i as LocalId)),
                _ => {}
            }
        }
        params.sort_unstable();
        caps.sort_unstable();
        for &(_, l) in params.iter().chain(&caps) {
            num.local(l);
        }
        for k in 0..num.blocks.len() {
            let blk = &b.blocks[num.blocks[k] as usize];
            for s in &blk.stmts {
                num.stmt(b, &s.kind);
            }
        }
        let finds = finds(b);
        // by (kind, file, offset), then by the text with every local not yet numbered as `l?`
        let mut keyed: Vec<((u8, u32, u32), String, usize)> =
            finds.iter().enumerate().map(|(i, f)| (f.key(), find_text(f, &num), i)).collect();
        keyed.sort();
        let find_order: Vec<usize> = keyed.into_iter().map(|x| x.2).collect();
        for &i in &find_order {
            for p in finds[i].places().into_iter().flatten() {
                num.place(p);
            }
        }
        (num, find_order)
    }
}

/// The lines of one body after its header.
fn body_text(out: &mut String, ov: &Overlay<'_>, b: &Body) {
    let (mut num, find_order) = Num::of(b);
    let finds = finds(b);

    // the type table: what the local lines and the `deep` line name, closed over key components
    let mut deep: Vec<TypeId> = b.deep_drops.iter().copied().collect();
    let mut roots: Vec<TypeId> = num.locals.iter().map(|&l| b.locals[l as usize].ty).collect();
    roots.extend_from_slice(&deep);
    roots.extend_from_slice(&num.place_tys);
    let mut table: Vec<TypeId> = Vec::new();
    let mut seen: FxHashSet<TypeId> = FxHashSet::default();
    let mut kids = Vec::new();
    while let Some(t) = roots.pop() {
        if t.is_none() || ov.is_error_ty(t) || !seen.insert(t) {
            continue;
        }
        table.push(t);
        kids.clear();
        ov.kind(t).children(&mut kids);
        roots.extend_from_slice(&kids);
    }
    table.sort_by(|&x, &y| stave_sema::types::cmp_type_keys(ov, x, y));
    let tnum: FxHashMap<TypeId, u32> = table.iter().enumerate().map(|(j, &t)| (t, j as u32)).collect();
    let next = table.len() as u32;
    let tn = |t: TypeId| tnum.get(&t).copied().unwrap_or(next);
    for (j, &t) in table.iter().enumerate() {
        let _ = writeln!(out, "t{j} {}", stave_sema::types::type_key_text_as(ov, t, &tn));
    }
    let ty = |out: &mut String, t: TypeId| match tnum.get(&t) {
        Some(j) => {
            let _ = write!(out, "t{j}");
        }
        None => out.push('-'),
    };
    num.tnum = Some(tnum.clone());

    for (j, &l) in num.locals.iter().enumerate() {
        let loc = &b.locals[l as usize];
        let _ = write!(out, "local l{j} ");
        match (loc.param, loc.capture) {
            (Some(_), Some(_)) => out.push_str("capture"),
            (Some(p), None) => {
                let _ = write!(out, "param{p}");
            }
            _ if loc.env => out.push_str("env"),
            _ if loc.temp && loc.static_item => out.push_str("static"),
            _ if loc.temp && b.joins.iter().any(|j| j.0 == l) => out.push_str("join"),
            _ if loc.temp => out.push_str("temp"),
            _ if loc.name == "result" => out.push_str("result"),
            _ if loc.node == u32::MAX => out.push_str("anon"),
            _ => out.push_str("bind"),
        }
        out.push(' ');
        opt(out, loc.node);
        out.push(' ');
        ty(out, loc.ty);
        if loc.temp {
            out.push(' ');
            opt(out, loc.stmt);
            out.push_str(match loc.end {
                None => " -",
                Some(TempEnd::Loop) => " loop",
                Some(TempEnd::Stmt(Bound::Stmt)) => " stmt",
                Some(TempEnd::Stmt(Bound::Cond)) => " cond",
                Some(TempEnd::Stmt(Bound::Guard)) => " guard",
                Some(TempEnd::Stmt(Bound::Branch)) => " branch",
                Some(TempEnd::Stmt(Bound::Arm)) => " arm",
                Some(TempEnd::Stmt(Bound::Clause)) => " clause",
                Some(TempEnd::Stmt(Bound::Old)) => " old",
            });
            out.push(' ');
            match loc.made {
                Some(m) => made(out, m),
                None => out.push('-'),
            }
        } else {
            out.push_str(" - - -");
        }
        flags(
            out,
            &[
                (loc.mutable, "mut"),
                (loc.capture_mut, "capture-mut"),
                (loc.guard, "guard"),
                (loc.matched, "matched"),
                (loc.static_root, "static-root"),
            ],
        );
        out.push('\n');
    }

    for (j, &l) in num.loans.iter().enumerate() {
        let loan = &b.loans[l as usize];
        let _ = write!(out, "loan L{j} ");
        opt(out, loan.node);
        out.push(' ');
        place(out, &num, &loan.place);
        out.push(' ');
        match loan.whole {
            Some(w) => {
                let _ = write!(out, "L{}", num.loan[w as usize]);
            }
            None => out.push('-'),
        }
        flags(
            out,
            &[
                (loan.mutable, "mut"),
                (loan.reserved, "reserved"),
                (loan.capture, "capture"),
                (loan.cast, "cast"),
                (loan.resolved, "resolved"),
            ],
        );
        out.push('\n');
    }

    for (j, &x) in num.blocks.iter().enumerate() {
        let blk = &b.blocks[x as usize];
        let _ = write!(out, "block b{j} ");
        match &blk.term {
            Terminator::Goto(s) => {
                let _ = write!(out, "goto b{}", num.block[*s as usize]);
            }
            Terminator::Branch(ss) => {
                out.push_str("branch");
                for s in ss {
                    let _ = write!(out, " b{}", num.block[*s as usize]);
                }
            }
            Terminator::Return => out.push_str("return"),
            Terminator::Unreachable => out.push_str("unreachable"),
        }
        out.push('\n');
        for s in &blk.stmts {
            out.push_str("  ");
            opt(out, s.node);
            stmt(out, &num, &s.kind);
            out.push('\n');
        }
    }

    let mut loops: Vec<(u32, u32, Vec<u32>)> = Vec::new();
    for &(head, exit, end) in &b.loops {
        let mut inside: Vec<u32> =
            (head..end).filter(|&x| x != exit).map(|x| num.block[x as usize]).collect();
        inside.sort_unstable();
        loops.push((num.block[head as usize], num.block[exit as usize], inside));
    }
    loops.sort();
    for (h, e, inside) in loops {
        let _ = write!(out, "loop b{h} b{e} [");
        for (i, x) in inside.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            let _ = write!(out, "b{x}");
        }
        out.push_str("]\n");
    }

    let mut sched = b.schedule.clone();
    sched.seal();
    let owner = |out: &mut String, o: Owner| match o {
        Owner::Local(n) => tagged(out, "local", n),
        Owner::Temp(s, m) => {
            tagged(out, "temp", s);
            out.push(' ');
            made(out, m);
        }
        Owner::Part(i) => tagged(out, "part", i),
        Owner::Old => out.push_str("old"),
    };
    for r in sched.rows() {
        out.push_str("drop ");
        match r.point {
            Point::End => out.push_str("end"),
            Point::Return(t) => tagged(out, "return", t),
            Point::Try(t) => tagged(out, "try", t),
            Point::Jump(t) => tagged(out, "jump", t),
            Point::Bind(n) => tagged(out, "bind", n),
            Point::Assign(n) => tagged(out, "assign", n),
        }
        out.push(' ');
        owner(out, r.owner);
        let _ = match r.head {
            Head::Any => write!(out, " any"),
            Head::Adt(d) => write!(out, " d{}", d.0),
            Head::Tuple(n) => write!(out, " tuple{n}"),
            Head::Array => write!(out, " array"),
        };
        let runs = sched.runs(r.point, r.owner);
        out.push_str(match runs {
            Some(Runs::Always) => " always",
            Some(Runs::Never) => " never",
            Some(Runs::Flag) => " flag",
            None => " -",
        });
        // due: the code must decide the drop; mostly the rows with an answer
        match (sched.due().binary_search(&(r.point, r.owner)).is_ok(), runs.is_some()) {
            (true, false) => out.push_str(" due"),
            (false, true) => out.push_str(" undue"),
            _ => {}
        }
        if let Some(h) = sched.holder(r.point, r.owner).filter(|h| *h != r.owner) {
            out.push_str(" holder ");
            owner(out, h);
        }
        out.push('\n');
    }

    for &i in &find_order {
        out.push_str(&find_text(&finds[i], &num));
        out.push('\n');
    }

    if !deep.is_empty() {
        deep.sort_by_key(|&t| tnum.get(&t).copied().unwrap_or(u32::MAX));
        out.push_str("deep");
        for t in deep {
            out.push(' ');
            ty(out, t);
        }
        out.push('\n');
    }
}

/// The `find` line of `f` (without its newline).
fn find_text(f: &Find<'_>, num: &Num) -> String {
    let mut s = String::new();
    let (kind, file, off) = f.key();
    let _ = write!(s, "find {} {file} {off}", ["move", "guard", "temp-write"][kind as usize]);
    match f {
        Find::Move(p, _, why) => {
            s.push(' ');
            place(&mut s, num, p);
            match why {
                MoveOut::Behind => s.push_str(" behind"),
                MoveOut::Capture(c) => {
                    let _ = write!(s, " capture {} {}", c.file.0, c.offset);
                }
                MoveOut::Drop(q) => {
                    s.push_str(" drop ");
                    place(&mut s, num, q);
                }
                MoveOut::Static => s.push_str(" static"),
                MoveOut::Part(q, fix) => {
                    s.push_str(" part ");
                    place(&mut s, num, q);
                    s.push_str(match fix {
                        PartFix::Reborrow => " reborrow",
                        PartFix::Pattern(_) => " pattern",
                        PartFix::Replace => " replace",
                    });
                }
            }
        }
        Find::Guard(_, e) => match e {
            GuardEffect::Move(p) => {
                s.push_str(" move ");
                place(&mut s, num, p);
            }
            GuardEffect::Assign(p) => {
                s.push_str(" assign ");
                place(&mut s, num, p);
            }
            GuardEffect::MutBorrow(p) => {
                s.push_str(" mut-borrow ");
                place(&mut s, num, p);
            }
            GuardEffect::Bind(p, _) => {
                s.push_str(" bind ");
                place(&mut s, num, p);
            }
            GuardEffect::Try => s.push_str(" try"),
        },
        Find::TempWrite(_) => {}
    }
    s
}

/// A number, or `-` for none.
fn opt(out: &mut String, n: u32) {
    opt_or(out, n, '-');
}

/// A number, or `none` for `u32::MAX`.
fn opt_or(out: &mut String, n: u32, none: char) {
    if n == u32::MAX {
        out.push(none);
    } else {
        let _ = write!(out, "{n}");
    }
}

fn tagged(out: &mut String, tag: &str, n: u32) {
    out.push_str(tag);
    out.push(' ');
    opt(out, n);
}

fn made(out: &mut String, m: Made) {
    opt(out, m.from);
    out.push(':');
    opt(out, m.to);
}

/// ` FLAG,FLAG` of the flags that hold, or ` -`.
fn flags(out: &mut String, fs: &[(bool, &str)]) {
    let mut any = false;
    for &(on, name) in fs {
        if on {
            out.push(if any { ',' } else { ' ' });
            out.push_str(name);
            any = true;
        }
    }
    if !any {
        out.push_str(" -");
    }
}

fn place(out: &mut String, num: &Num, p: &Place) {
    out.push('l');
    opt_or(out, num.local.get(p.local as usize).copied().unwrap_or(u32::MAX), '?');
    for pr in &p.proj {
        let _ = match pr {
            Proj::Deref(DerefKind::Shared) => write!(out, ".*"),
            Proj::Deref(DerefKind::Mut) => write!(out, ".*m"),
            Proj::Deref(DerefKind::Raw) => write!(out, ".*r"),
            Proj::Field(f) => write!(out, ".f{f}"),
            Proj::EnumField(v, f) => write!(out, ".v{v}:{f}"),
            Proj::Index => write!(out, ".[]"),
            Proj::Column(c) => write!(out, ".c{c}"),
            Proj::Elems => write!(out, ".e"),
        };
    }
    if let Some(tnum) = &num.tnum
        && num.shows_ty(p)
    {
        match tnum.get(&p.ty) {
            Some(t) => {
                let _ = write!(out, ":t{t}");
            }
            None => out.push_str(":-"),
        }
    }
}

fn operand(out: &mut String, num: &Num, o: &Operand) {
    match o.kind {
        OpKind::Const => out.push_str("const "),
        OpKind::Copy | OpKind::Move => {
            out.push_str(if o.kind == OpKind::Copy { "copy " } else { "move " });
            place(out, num, &o.place);
            out.push(' ');
        }
    }
    opt(out, o.node);
}

fn operands(out: &mut String, num: &Num, os: &[Operand]) {
    out.push('[');
    for (i, o) in os.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        operand(out, num, o);
    }
    out.push(']');
}

fn stmt(out: &mut String, num: &Num, k: &StmtKind) {
    match k {
        StmtKind::Assign { dest, rv, init } => {
            out.push_str(" assign ");
            place(out, num, dest);
            out.push_str(if *init { " init " } else { " set " });
            match rv {
                Rvalue::Use(o) => {
                    out.push_str("use ");
                    operand(out, num, o);
                }
                Rvalue::Ref { place: p, mutable, loan } => {
                    out.push_str(if *mutable { "ref-mut " } else { "ref " });
                    place(out, num, p);
                    let _ = write!(out, " L{}", num.loan[*loan as usize]);
                }
                Rvalue::Agg(os) => {
                    out.push_str("agg");
                    operands(out, num, os);
                }
                Rvalue::Pure(os) => {
                    out.push_str("pure");
                    operands(out, num, os);
                }
                Rvalue::Call { args, flows, stores, tok } => {
                    out.push_str("call");
                    operands(out, num, args);
                    out.push_str(" tok ");
                    opt(out, *tok);
                    out.push_str(" flows ");
                    match flows {
                        Flows::None => out.push('-'),
                        Flows::AllArgs => out.push_str("all"),
                        Flows::Named(v) => {
                            out.push('[');
                            for (i, (a, copy)) in v.iter().enumerate() {
                                if i > 0 {
                                    out.push_str(", ");
                                }
                                let _ = write!(out, "{}{a}", if *copy { "copy " } else { "" });
                            }
                            out.push(']');
                        }
                    }
                    out.push_str(" stores[");
                    for (i, s) in stores.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        let _ = write!(
                            out,
                            "{}<{}{}{}",
                            s.target,
                            if s.copy { "copy " } else { "" },
                            s.source,
                            if s.into_view { " view" } else { "" }
                        );
                    }
                    out.push(']');
                }
            }
        }
        StmtKind::Activate { local, reserved, active } => {
            let _ = write!(
                out,
                " activate l{} L{} L{}",
                num.local[*local as usize], num.loan[*reserved as usize], num.loan[*active as usize]
            );
        }
        StmtKind::Read(o) | StmtKind::ReadPrefix(o) => {
            out.push_str(" read ");
            operand(out, num, o);
        }
        StmtKind::Drop(p) => {
            out.push_str(" drop ");
            place(out, num, p);
        }
        StmtKind::StorageDead(l) => {
            let _ = write!(out, " dead l{}", num.local[*l as usize]);
        }
        StmtKind::Return(o) => {
            out.push_str(" return ");
            operand(out, num, o);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn header_states() {
        let mut s = String::new();
        header(&mut s, DeclId(7), None, 3, 40, State::Ok);
        header(&mut s, DeclId(7), Some(2), 3, 31, State::Ok);
        header(&mut s, DeclId(8), None, 4, 9, State::Error);
        header(&mut s, DeclId(9), None, 5, 12, State::Unsupported("nested body"));
        header(&mut s, DeclId(10), None, 6, 15, State::Internal("a value without a type"));
        let want = [
            "body d7 3 40 ok",
            "body d7.2 3 31 ok",
            "body d8 4 9 error",
            "body d9 5 12 unsupported \"nested body\"",
            "body d10 6 15 internal \"a value without a type\"",
        ];
        assert_eq!(s, want.map(|l| format!("{l}\n")).concat());
    }
}

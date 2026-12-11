//! Expression lowering: operators (trapping ones at their operator token's site),
//! casts, literals, paths, calls, methods (receiver adjustments of typeck), fields, indexing, `?`,
//! struct and variant literals, closures, f-strings (`String.new`, `push_str`,
//! `Display.fmt`), value `if`, ranges, and the implicit coercions typeck recorded.

use stave_ir::intrinsics::Kind as IntrKind;
use stave_ir::{CastKind, Op, Operand, PanicKind};
use stave_syntax::{NodeKind, Term};

use crate::drops::Made;
use crate::lower_fn::{Base, E, Ends, FnCx, Home, Place, Proj, Ty};
use crate::mono::{InstKey, Req, Resolved};
use crate::resolve::{DeferKind, Res};
use crate::sigs::TraitRef;
use crate::traits::{Adjust, MethodRef};
use crate::typeck::{Coercion, Taken, Target};
use crate::types::{ConstArg, FloatBits, GArg, Interner, TypeId, TypeKind};

/// The longest array repeat `[e; n]` lowered as one `make` of `n` operands; a longer one is
/// filled by a loop ([`FnCx::repeat_fill`]).
const REPEAT_MAKE_MAX: u64 = 16;

/// A postfix chain's state between steps.
enum Cur {
    Path(Res, u32),
    /// A type-relative step (`T.m`); the call's target says what it is.
    TypeRel,
    Val(E),
}

/// Built-in binary operator of a token.
pub(crate) fn bin_op(t: u8) -> Option<(Op, bool)> {
    let m = |x: Term| x as u8 == t;
    Some(if m(Term::Plus) {
        (Op::Add, true)
    } else if m(Term::Minus) {
        (Op::Sub, true)
    } else if m(Term::Star) {
        (Op::Mul, true)
    } else if m(Term::Slash) {
        (Op::Div, true)
    } else if m(Term::Percent) {
        (Op::Rem, true)
    } else if m(Term::PlusPercent) {
        (Op::AddWrap, false)
    } else if m(Term::MinusPercent) {
        (Op::SubWrap, false)
    } else if m(Term::StarPercent) {
        (Op::MulWrap, false)
    } else if m(Term::PlusPipe) {
        (Op::AddSat, false)
    } else if m(Term::MinusPipe) {
        (Op::SubSat, false)
    } else if m(Term::StarPipe) {
        (Op::MulSat, false)
    } else if m(Term::LtLt) {
        (Op::Shl, true)
    } else if m(Term::GtGt) {
        (Op::Shr, true)
    } else if m(Term::LtLtPercent) {
        (Op::ShlWrap, false)
    } else if m(Term::Amp) {
        (Op::And, false)
    } else if m(Term::Pipe) {
        (Op::Or, false)
    } else if m(Term::Caret) {
        (Op::Xor, false)
    } else {
        return None;
    })
}

/// The built-in op of an operator trait name.
fn trait_op(name: &str) -> Option<(Op, bool)> {
    Some(match name {
        "Add" => (Op::Add, true),
        "Sub" => (Op::Sub, true),
        "Mul" => (Op::Mul, true),
        "Div" => (Op::Div, true),
        "Rem" => (Op::Rem, true),
        "WrapAdd" => (Op::AddWrap, false),
        "WrapSub" => (Op::SubWrap, false),
        "WrapMul" => (Op::MulWrap, false),
        "SatAdd" => (Op::AddSat, false),
        "SatSub" => (Op::SubSat, false),
        "SatMul" => (Op::MulSat, false),
        "Shl" => (Op::Shl, true),
        "WrapShl" => (Op::ShlWrap, false),
        "Shr" => (Op::Shr, true),
        "BitAnd" => (Op::And, false),
        "BitOr" => (Op::Or, false),
        "BitXor" => (Op::Xor, false),
        "Neg" => (Op::Neg, true),
        "Not" => (Op::Not, false),
        _ => return None,
    })
}

/// Splits an f-string token into literal segments and holes `(byte offset, name)*`.
pub(crate) enum FmtPart {
    Lit(Vec<u8>),
    Hole(Vec<(u32, String)>),
}

pub(crate) fn fmt_parts(text: &[u8], base: u32) -> Option<Vec<FmtPart>> {
    let mut out = Vec::new();
    let mut raw: Vec<u8> = Vec::new();
    let mut j = 2;
    let flush = |raw: &mut Vec<u8>, out: &mut Vec<FmtPart>| -> Option<()> {
        if !raw.is_empty() {
            let mut q = Vec::with_capacity(raw.len() + 2);
            q.push(b'"');
            q.extend_from_slice(raw);
            q.push(b'"');
            let s = std::str::from_utf8(&q).ok()?;
            out.push(FmtPart::Lit(crate::literals::parse_str(s)?));
            raw.clear();
        }
        Some(())
    };
    while j < text.len() {
        match text[j] {
            b'"' => break,
            b'\\' => {
                raw.extend_from_slice(text.get(j..j + 2)?);
                j += 2;
            }
            b'{' => {
                flush(&mut raw, &mut out)?;
                let mut k = j + 1;
                let mut segs = Vec::new();
                loop {
                    let s = k;
                    while k < text.len() && (text[k].is_ascii_alphanumeric() || text[k] == b'_') {
                        k += 1;
                    }
                    if k == s {
                        return None;
                    }
                    segs.push((base + s as u32, String::from_utf8_lossy(&text[s..k]).into_owned()));
                    match text.get(k) {
                        Some(b'.') => k += 1,
                        Some(b'}') => {
                            k += 1;
                            break;
                        }
                        _ => return None,
                    }
                }
                out.push(FmtPart::Hole(segs));
                j = k;
            }
            c => {
                raw.push(c);
                j += 1;
            }
        }
    }
    flush(&mut raw, &mut out)?;
    Some(out)
}

impl<'a> FnCx<'a> {
    fn coercion_of(&self, n: u32) -> Option<&'a Coercion> {
        self.tb().coercion(n)
    }

    /// Lowers expression `n`; `want` is the expected type of a coercion site.
    pub fn expr(&mut self, n: u32, want: Option<Ty>) -> E {
        self.expr_mode(n, want, false)
    }

    fn expr_mode(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        if !self.open() {
            return E::Never;
        }
        self.depth += 1;
        // The type checker's limit: a deeper body is E0005 and never reaches lowering.
        if self.depth > crate::typeck::MAX_DEPTH {
            self.depth -= 1;
            return self.fail(n, "expression nesting too deep");
        }
        let outer = std::mem::replace(&mut self.f.cur, n);
        let e = self.expr_node(n, want, mut_slice);
        let e = match self.coercion_of(n) {
            Some(co) => self.coerce(e, co, want),
            None => e,
        };
        self.f.cur = outer;
        self.depth -= 1;
        e
    }

    /// The value of expression `n`.
    pub fn val(&mut self, n: u32, want: Option<Ty>) -> Option<Operand> {
        let e = self.expr(n, want);
        self.operand_of(e)
    }

    pub fn operand_of(&mut self, e: E) -> Option<Operand> {
        match e {
            E::V(o, _) => Some(o),
            E::Unit => Some(self.unit_val()),
            E::Never => None,
            E::P(p) => self.read(&p),
        }
    }

    /// The value of a reference expression that is dereferenced or reborrowed: a place is
    /// read, never moved out of.
    pub fn ref_operand(&mut self, e: E) -> Option<Operand> {
        match e {
            E::P(p) => self.peek(&p),
            e => self.operand_of(e),
        }
    }

    pub fn e_ty(&mut self, e: &E) -> Ty {
        match e {
            E::V(_, t) => *t,
            E::P(p) => p.ty,
            E::Unit => self.t_unit(),
            E::Never => TypeId::NONE,
        }
    }

    pub fn place_of(&mut self, e: E) -> Option<Place> {
        match e {
            E::P(p) => Some(p),
            E::V(o, t) => {
                Some(Place { base: Base::Val(o, t), proj: Vec::new(), ty: t, root: None, shared: false })
            }
            E::Unit => {
                let u = self.unit_val();
                let t = self.t_unit();
                Some(Place { base: Base::Val(u, t), proj: Vec::new(), ty: t, root: None, shared: false })
            }
            E::Never => None,
        }
    }

    /// An rvalue base of a droppable type becomes a statement temporary (so its unmoved parts
    /// are dropped at the end of the statement). `made`: the value in the drop schedule
    /// ([`crate::drops::Owner::Temp`]).
    fn own_temp(&mut self, p: Place, made: Made) -> Place {
        if let Base::Val(v, t) = p.base
            && p.proj.is_empty()
            && p.root.is_none()
        {
            if self.needs_drop(t) {
                return self.slot_temp(v, t, made);
            }
            self.no_temp(made);
        }
        p
    }

    fn coerce(&mut self, e: E, c: &Coercion, want: Option<Ty>) -> E {
        match c {
            Coercion::MutToShared => {
                let t = self.e_ty(&e);
                let Some(v) = self.ref_operand(e) else { return E::Never };
                let Some((inner, _, raw)) = self.pointee(t) else { return E::V(v, t) };
                let w = match want {
                    Some(w) => w,
                    None if raw => self.t_ptr(false, inner),
                    None => self.t_ref(false, inner),
                };
                let r = self.convert_ptr(v, t, w);
                E::V(self.borrowed(r, w), w)
            }
            Coercion::ArrayToSlice(taken) => {
                let t = self.e_ty(&e);
                let Some(v) = self.ref_operand(e) else { return E::Never };
                let Some((inner, m, _)) = self.pointee(t) else { return E::V(v, t) };
                let TypeKind::Array { elem, len } = self.kind(inner) else { return E::V(v, t) };
                let n = len.value().unwrap_or(0);
                let w = self.slice_coerce_target(want, elem, m, *taken);
                let ep = self.t_ref(m, elem);
                let z = self.int(0);
                let p = self.op2(Op::ElemAddr, ep, v, z);
                let n = self.int(n as i128);
                let r = self.op2(Op::SliceMake, w, p, n);
                E::V(self.reborrowed(r, c, w), w)
            }
            Coercion::Unalign(taken) => {
                let t = self.e_ty(&e);
                let Some(v) = self.ref_operand(e) else { return E::Never };
                let Some((inner, m, _)) = self.pointee(t) else { return E::V(v, t) };
                let TypeKind::Slice { elem, .. } = self.kind(inner) else { return E::V(v, t) };
                let w = self.slice_coerce_target(want, elem, m, *taken);
                let r = self.convert_ptr(v, t, w);
                E::V(self.reborrowed(r, c, w), w)
            }
            Coercion::StringToStr(_) => {
                let t = self.e_ty(&e);
                let Some(v) = self.ref_operand(e) else { return E::Never };
                let s = self.string_ty();
                let want_ref = self.t_ref(false, s);
                let v = self.convert_ptr(v, t, want_ref);
                let v = self.reborrowed(v, c, want_ref);
                self.as_str(v)
            }
            Coercion::FmtToStr => {
                let Some(p) = self.place_of(e) else { return E::Never };
                let s = self.string_ty();
                let ptr = match (&p.base, p.proj.is_empty()) {
                    // the f-string's own temporary
                    (Base::Mem(m, _), true) if p.root.is_some_and(|l| self.locals[l].temp.is_some()) => {
                        let r = self.t_ref(false, s);
                        let mt = self.t_ref(true, s);
                        self.convert_ptr(*m, mt, r)
                    }
                    _ => {
                        let Some(v) = self.read(&p) else { return E::Never };
                        let made = crate::drops::value_key(&self.icx, self.f.cur);
                        let (m, mt, _) = self.slot_temp_at(v, s, made);
                        let r = self.t_ref(false, s);
                        self.convert_ptr(m, mt, r)
                    }
                };
                self.as_str(ptr)
            }
            Coercion::Reborrow => {
                // The type checker saw no change of pointee type here. A wanted type of another
                // form all the same (`&mut [T]` for a `&mut [T; N]`) is met as that coercion
                // would meet it.
                let t = self.e_ty(&e);
                let to_slice = want.is_some_and(|w| w != t)
                    && self
                        .pointee(t)
                        .is_some_and(|(i, _, _)| matches!(self.kind(i), TypeKind::Array { .. }))
                    && want
                        .and_then(|w| self.pointee(w))
                        .is_some_and(|(i, _, _)| matches!(self.kind(i), TypeKind::Slice { .. }));
                // and `&mut [T align A]` for a `&mut [T]` param
                let unalign = want.is_some_and(|w| w != t)
                    && self.pointee(t).is_some_and(
                        |(i, _, _)| matches!(self.kind(i), TypeKind::Slice { align, .. } if align != 0),
                    );
                if to_slice {
                    self.coerce(e, &Coercion::ArrayToSlice(Taken::Mut), want)
                } else if unalign {
                    self.coerce(e, &Coercion::Unalign(Taken::Mut), want)
                } else if self.g.borrows && matches!(self.kind(t), TypeKind::Ref { .. }) {
                    // an implicit reborrow is a borrow through the reference given (M6)
                    let Some(v) = self.ref_operand(e) else { return E::Never };
                    E::V(self.borrowed(v, t), t)
                } else {
                    e
                }
            }
            Coercion::NeverToAny | Coercion::FnItem => e,
        }
    }

    pub fn string_ty(&mut self) -> Ty {
        let s = self.g.sigs.lang.string;
        self.tys.mk_adt(s, Vec::new())
    }

    fn as_str(&mut self, p: Operand) -> E {
        let Some(m) = self.g.lang.string_as_str else {
            return self.fail_at(None, "std.string.String.as_str not found");
        };
        let tok = self.cur_tok;
        self.call_inst(InstKey { decl: m, args: Vec::new() }, &[p], tok)
    }

    fn expr_node(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        let Some(k) = self.nkind(n) else { return self.fail(n, "bad node") };
        match k {
            NodeKind::IfExpr => self.if_expr(n),
            NodeKind::MatchExpr => self.match_expr(n),
            NodeKind::RangeExpr => self.range_expr(n),
            NodeKind::OrExpr | NodeKind::AndExpr => self.logic(n),
            NodeKind::CmpExpr => self.compare(n),
            NodeKind::BitOr
            | NodeKind::BitXor
            | NodeKind::BitAnd
            | NodeKind::Shift
            | NodeKind::Add
            | NodeKind::Mul => self.binary_chain(n),
            NodeKind::Cast => self.cast_chain(n),
            NodeKind::Unary => self.unary(n, want, mut_slice),
            NodeKind::Postfix => self.postfix(n, want, mut_slice),
            // a bare name is a path with no steps
            NodeKind::Primary if self.icx.is_path_head(n) => self.postfix(n, want, mut_slice),
            NodeKind::Primary => self.primary(n, want, mut_slice),
            _ => self.fail(n, "unexpected expression node"),
        }
    }

    // ---------- operators ----------

    fn logic(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let is_or = self.nkind(n) == Some(NodeKind::OrExpr);
        let bt = self.t_bool();
        let Some(&first) = kids.first() else { return self.fail(n, "empty") };
        // blocks of the operators, outermost (last) first: right, join
        let mut blocks = Vec::new();
        for _ in 1..kids.len() {
            let right = self.f.b.create_block();
            let j = self.join(n, &[bt]);
            blocks.push((right, j));
        }
        blocks.reverse();
        let Some(mut acc) = self.val(first, Some(bt)) else { return E::Never };
        for (k, &c) in kids.iter().enumerate().skip(1) {
            let (right, j) = blocks[k - 1];
            let short = self.int(if is_or { 1 } else { 0 });
            let args = self.edge(j, &[short]);
            let jb = self.f.joins[j].block;
            if is_or {
                self.f.b.cbr(acc, jb, &args, right, &[]);
            } else {
                self.f.b.cbr(acc, right, &[], jb, &args);
            }
            self.f.b.switch_to(right);
            if let Some(r) = self.val(c, Some(bt)) {
                self.br_join(j, &[r]);
            }
            self.enter(j);
            acc = Operand::Value(self.f.joins[j].prefix[0]);
        }
        E::V(acc, bt)
    }

    fn compare(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let (Some(&l), Some(&opn), Some(&r)) = (kids.first(), kids.get(1), kids.get(2)) else {
            return self.fail(n, "bad comparison");
        };
        let icx = self.icx;
        let op = icx.tk(icx.a(opn));
        let mut held = Vec::new();
        let Some((a, _)) = self.operand_held(l, None, &[r], &mut held) else { return E::Never };
        let Some(b) = self.val(r, None) else { return E::Never };
        self.release(&held);
        let o = if op == Term::EqEq as u8 {
            Op::Eq
        } else if op == Term::BangEq as u8 {
            Op::Ne
        } else if op == Term::Lt as u8 {
            Op::Lt
        } else if op == Term::LtEq as u8 {
            Op::Le
        } else if op == Term::Gt as u8 {
            Op::Gt
        } else {
            Op::Ge
        };
        let rt = self.nty(n);
        if !matches!(self.kind(rt), TypeKind::Bool) {
            let ot = self.nty(l);
            return self.vec_compare(icx.a(opn), o, a, b, ot, rt);
        }
        E::V(self.op2(o, rt, a, b), rt)
    }

    fn binary_chain(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let ty = self.nty(n);
        let Some(&first) = kids.first() else { return self.fail(n, "empty") };
        let fe = self.expr(first, None);
        let Some(mut acc) = self.operand_of(fe) else { return E::Never };
        for &c in &kids[1..] {
            let icx = self.icx;
            let optok = icx.a(c).saturating_sub(1);
            let op = icx.tk(optok);
            // operands are Copy (E0422): a `?` in a later operand leaves nothing to drop
            let Some(r) = self.val(c, None) else { return E::Never };
            match self.binop(optok, op, acc, r, ty) {
                Some(v) => acc = v,
                None => return E::Never,
            }
        }
        E::V(acc, ty)
    }

    /// `a op b` of type `ty` at operator token `tok`.
    pub fn binop(&mut self, tok: u32, op: u8, a: Operand, b: Operand, ty: Ty) -> Option<Operand> {
        if let Some(Target::Op { method, args }) = self.target(tok) {
            match self.resolve_method(method, args) {
                Some(Resolved::Inst(k)) => {
                    let e = self.call_inst(k, &[a, b], tok);
                    return self.operand_of(e);
                }
                Some(Resolved::BuiltinOp(name)) => {
                    let (o, trap) = trait_op(name)?;
                    return if trap {
                        self.trapping(tok, o, Some(ty), &[a, b])
                    } else {
                        Some(self.op2(o, ty, a, b))
                    };
                }
                None => {
                    self.fail_at(Some(tok), "unresolved operator method");
                    return None;
                }
            }
        }
        let Some((o, trap)) = bin_op(op) else {
            self.fail_at(Some(tok), "unknown operator");
            return None;
        };
        if self.is_simd(ty) {
            return self.vec_binop(tok, o, a, b, ty);
        }
        let float = matches!(self.kind(ty), TypeKind::Float(_));
        if trap && !float { self.trapping(tok, o, Some(ty), &[a, b]) } else { Some(self.op2(o, ty, a, b)) }
    }

    fn unary(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        let icx = self.icx;
        let a = icx.a(n);
        let t = icx.tk(a);
        let Some(c) = icx.last_child(n) else { return self.fail(n, "bad unary") };
        if t == Term::KwUnsafe as u8 {
            return self.expr_mode(c, want, mut_slice);
        }
        if t == Term::Minus as u8 {
            if let Some(p) = self.down_to_primary(c)
                && icx.a(p) == a + 1
                && (icx.is(a + 1, Term::IntLit) || icx.is(a + 1, Term::FloatLit))
            {
                let ty = self.nty(n);
                return self.literal(a + 1, true, ty);
            }
            let ty = self.nty(n);
            let Some(v) = self.val(c, None) else { return E::Never };
            return self.unop(a, "Neg", Op::Neg, v, ty);
        }
        if t == Term::Bang as u8 {
            let bt = self.t_bool();
            let Some(v) = self.val(c, Some(bt)) else { return E::Never };
            return E::V(self.op1(Op::Not, bt, v), bt);
        }
        if t == Term::Tilde as u8 {
            let ty = self.nty(n);
            let Some(v) = self.val(c, None) else { return E::Never };
            return self.unop(a, "Not", Op::Not, v, ty);
        }
        if t == Term::Star as u8 {
            let e = self.expr(c, None);
            let pt = self.e_ty(&e);
            let was_shared = matches!(&e, E::P(p) if p.shared);
            let Some(v) = self.ref_operand(e) else { return E::Never };
            return E::P(self.deref_from(v, pt, was_shared));
        }
        if t == Term::Amp as u8 || t == Term::AmpAmp as u8 {
            let rt = self.nty(n);
            let ms = matches!(self.kind(rt), TypeKind::Ref { mutable: true, .. });
            let e = self.expr_mode(c, None, ms);
            let Some(p) = self.place_of(e) else { return E::Never };
            let p = match p.base {
                Base::Val(..) => self.own_temp(p, crate::drops::value_key(&self.icx, c)),
                _ => p,
            };
            let Some(v) = self.addr(&p, Some(rt)) else { return E::Never };
            return E::V(self.borrowed(v, rt), rt);
        }
        self.expr_mode(c, want, mut_slice)
    }

    /// The reference `v` of type `rt` a borrow expression made. With the borrow side table on,
    /// the reference becomes the result of an instruction of its own (an identity cast; a fat
    /// reference is made again from its parts), so that the borrow is a value, and gets its row.
    pub(crate) fn borrowed(&mut self, v: Operand, rt: Ty) -> Operand {
        if !self.g.borrows {
            return v;
        }
        let TypeKind::Ref { mutable, inner } = self.kind(rt) else { return v };
        let elem_ptr = match self.kind(inner) {
            TypeKind::Slice { elem, .. } => Some(self.t_ref(mutable, elem)),
            TypeKind::Str => {
                let u8t = self.t_int(false, crate::types::IntBits::B8);
                Some(self.t_ref(mutable, u8t))
            }
            _ => None,
        };
        let c = match elem_ptr {
            Some(ep) => {
                let us = self.t_usize();
                let p = self.op1(Op::SlicePtr, ep, v);
                let n = self.op1(Op::SliceLen, us, v);
                self.op2(Op::SliceMake, rt, p, n)
            }
            None => self.op1(Op::Cast(CastKind::Exact), rt, v),
        };
        if let Operand::Value(value) = c {
            self.f.borrows.push(stave_ir::BorrowMark { value, mutable });
        }
        c
    }

    fn slice_coerce_target(&mut self, want: Option<Ty>, elem: Ty, m: bool, taken: Taken) -> Ty {
        match want {
            Some(w) => w,
            None => {
                let s = self.tys.intern(TypeKind::Slice { elem, align: 0 });
                self.t_ref(m && taken != Taken::Shared, s)
            }
        }
    }

    /// The reference `r` a coercion that changes the pointee type made, as a borrow of its own
    /// where the type checker says the coercion reborrows the reference it is given
    /// ([`Coercion::reborrow`], M6).
    fn reborrowed(&mut self, r: Operand, c: &Coercion, w: Ty) -> Operand {
        match c.reborrow() {
            Some(_) => self.borrowed(r, w),
            None => r,
        }
    }

    fn unop(&mut self, tok: u32, trait_name: &str, op: Op, v: Operand, ty: Ty) -> E {
        if let Some(Target::Op { method, args }) = self.target(tok) {
            return match self.resolve_method(method, args) {
                Some(Resolved::Inst(k)) => self.call_inst(k, &[v], tok),
                Some(Resolved::BuiltinOp(_)) => self.builtin_unop(tok, op, v, ty),
                None => self.fail_at(Some(tok), "unresolved operator method"),
            };
        }
        let _ = trait_name;
        self.builtin_unop(tok, op, v, ty)
    }

    fn builtin_unop(&mut self, tok: u32, op: Op, v: Operand, ty: Ty) -> E {
        if self.is_simd(ty) {
            return self.vec_unop(tok, op, v, ty);
        }
        let r = if op == Op::Neg && matches!(self.kind(ty), TypeKind::Int { .. }) {
            match self.trapping(tok, op, Some(ty), &[v]) {
                Some(r) => r,
                None => return E::Never,
            }
        } else {
            self.op1(op, ty, v)
        };
        E::V(r, ty)
    }

    /// The Primary that `n` is, through parentheses.
    pub fn down_to_primary(&self, n: u32) -> Option<u32> {
        let icx = self.icx;
        let mut cur = n;
        for _ in 0..1_000_000 {
            match icx.kind(cur)? {
                NodeKind::Primary => {
                    let a = icx.a(cur);
                    if icx.is(a, Term::LParen) {
                        let kids = icx.kids_vec(cur);
                        let close = icx.close(a);
                        if kids.len() == 1 && !icx.is(close - 1, Term::Comma) {
                            cur = kids[0];
                            continue;
                        }
                        return None;
                    }
                    return Some(cur);
                }
                _ => return None,
            }
        }
        None
    }

    fn cast_chain(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let Some(&first) = kids.first() else { return self.fail(n, "bad cast") };
        let e = self.expr(first, None);
        let mut from = self.e_ty(&e);
        let last = kids.len().saturating_sub(1);
        // A writable `&mut T` place cast to a raw pointer is read, not moved: the pointer carries
        // a reborrow of the reference (M11), and the reference stays usable. Behind `&` it is a
        // shared read that keeps the `&` tag (M7) without creating a `Mut` child tag (M4).
        let to_raw = |s: &mut Self| {
            let Some(&tn) = kids.get(1) else { return false };
            let rt = if last == 1 { s.nty(n) } else { s.lower_type(tn) };
            matches!(s.kind(rt), TypeKind::Ptr { .. })
        };
        let acc = match e {
            E::P(p)
                if self.g.borrows
                    && matches!(self.kind(from), TypeKind::Ref { mutable: true, .. })
                    && to_raw(self) =>
            {
                if p.shared {
                    self.peek(&p)
                } else {
                    self.peek(&p).map(|v| self.borrowed(v, from))
                }
            }
            e => self.operand_of(e),
        };
        let Some(mut acc) = acc else { return E::Never };
        for (k, &tn) in kids.iter().enumerate().skip(1) {
            let icx = self.icx;
            let optok = icx.a(tn).saturating_sub(1);
            let op = icx.tk(optok);
            let kind = if op == Term::AsPercent as u8 {
                CastKind::Wrap
            } else if op == Term::AsPipe as u8 {
                CastKind::Sat
            } else if op == Term::AsTilde as u8 {
                CastKind::Round
            } else if op == Term::AsQuestion as u8 {
                CastKind::Try
            } else {
                CastKind::Exact
            };
            let rt = if k == last {
                self.nty(n)
            } else {
                let to = self.lower_type(tn);
                if kind == CastKind::Try { self.option_of(to) } else { to }
            };
            if rt.is_none() {
                return self.fail(tn, "cast type");
            }
            if kind == CastKind::Exact && from == rt && self.is_simd(from) {
                continue;
            }
            if matches!(self.kind(from), TypeKind::Vector { .. }) {
                let Some(r) = self.vec_cast(optok, kind, acc, rt) else { return E::Never };
                acc = r;
                from = rt;
                continue;
            }
            // `&x as *const T` (thin ref to raw pointer) and fat refs to fat raw pointers
            let fat_from = self
                .pointee(from)
                .is_some_and(|(i, _, _)| matches!(self.kind(i), TypeKind::Slice { .. } | TypeKind::Str));
            acc = if fat_from { self.convert_ptr(acc, from, rt) } else { self.op1(Op::Cast(kind), rt, acc) };
            from = rt;
        }
        E::V(acc, from)
    }

    pub fn option_of(&mut self, t: Ty) -> Ty {
        let o = self.g.sigs.lang.option;
        self.tys.mk_adt(o, vec![GArg::Type(t)])
    }

    fn range_expr(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let (Some(&l), Some(&r)) = (kids.first(), kids.get(1)) else { return self.fail(n, "bad range") };
        let ty = self.nty(n);
        let Some(a) = self.val(l, None) else { return E::Never };
        let Some(b) = self.val(r, None) else { return E::Never };
        E::V(self.opn(Op::Make, ty, &[a, b]), ty)
    }

    fn if_expr(&mut self, n: u32) -> E {
        let kids = self.kids(n);
        let (Some(&c), Some(&a), Some(&b)) = (kids.first(), kids.get(1), kids.get(2)) else {
            return self.fail(n, "bad if");
        };
        let ty = self.nty(n);
        let then = self.f.b.create_block();
        let els = self.f.b.create_block();
        let vt = if ty.is_none() || self.is_never(ty) { self.t_unit() } else { ty };
        let j = self.join(n, &[vt]);
        // a constant condition branches to its arm only, as in `if_stmt`
        let cc = self.const_cond(n);
        let ld = if cc.is_none() { self.link_dyn_cond(n) } else { None };
        let taken = cc.or(ld);
        let prune = u32::from(ld.is_some());
        match taken {
            Some(k) => self.f.b.br(if k { then } else { els }, &[]),
            None => {
                let bt = self.t_bool();
                let Some(cv) = self.val(c, Some(bt)) else { return E::Never };
                self.f.b.cbr(cv, then, &[], els, &[]);
            }
        }
        let snap = self.f.env.clone();
        // each branch is a statement of its own: its temporaries end before the join
        self.f.b.switch_to(then);
        let dead = u32::from(taken == Some(false));
        self.f.deleted += dead;
        self.f.pruned += dead * prune;
        self.begin_temps(a);
        let v = self.val(a, Some(vt));
        self.end_temps();
        if let Some(v) = v {
            self.br_join(j, &[v]);
        }
        self.f.deleted -= dead;
        self.f.pruned -= dead * prune;
        self.f.env = snap;
        self.f.b.switch_to(els);
        let dead = u32::from(taken == Some(true));
        self.f.deleted += dead;
        self.f.pruned += dead * prune;
        self.begin_temps(b);
        let v = self.val(b, Some(vt));
        self.end_temps();
        if let Some(v) = v {
            self.br_join(j, &[v]);
        }
        self.f.deleted -= dead;
        self.f.pruned -= dead * prune;
        let reached = self.f.joins[j].st.is_some();
        self.enter(j);
        if !reached {
            self.f.b.unreachable();
            return E::Never;
        }
        E::V(Operand::Value(self.f.joins[j].prefix[0]), vt)
    }

    // ---------- literals and primaries ----------

    /// The literal at token `tok` (`neg`: folded unary minus) of type `ty`.
    pub fn literal(&mut self, tok: u32, neg: bool, ty: Ty) -> E {
        let icx = self.icx;
        let text = icx.tok_str(tok);
        let k = self.kind(ty);
        if icx.is(tok, Term::IntLit) && !matches!(k, TypeKind::Float(_)) {
            let Some((mag, _)) = crate::literals::parse_int(text) else {
                return self.fail_at(Some(tok), "malformed literal");
            };
            let v = if neg { -(mag as i128) } else { mag as i128 };
            return E::V(self.int(v), ty);
        }
        // float (or an int literal with a float suffix): the bits const evaluation gives it too
        let fb = match k {
            TypeKind::Float(fb @ (FloatBits::F32 | FloatBits::F64)) => fb,
            _ => return self.unsupported_at(Some(tok), "f16/bf16 literals are not supported by the IR yet"),
        };
        let Some(bits) = crate::literals::float_bits(text, fb) else {
            return self.fail_at(Some(tok), "malformed literal");
        };
        if fb == FloatBits::F32 {
            let x = f32::from_bits(bits as u32);
            E::V(self.f.b.f32(if neg { -x } else { x }), ty)
        } else {
            let x = f64::from_bits(bits);
            E::V(self.f.b.f64(if neg { -x } else { x }), ty)
        }
    }

    fn primary(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        let icx = self.icx;
        let a = icx.a(n);
        let t = icx.tk(a);
        if t == Term::IntLit as u8 || t == Term::FloatLit as u8 {
            let ty = self.nty(n);
            return self.literal(a, false, ty);
        }
        if t == Term::KwTrue as u8 || t == Term::KwFalse as u8 {
            let bt = self.t_bool();
            return E::V(self.int(i128::from(t == Term::KwTrue as u8)), bt);
        }
        if t == Term::CharLit as u8 {
            let Some(c) = crate::literals::parse_char(icx.tok_str(a)) else {
                return self.fail(n, "malformed char");
            };
            let ct = self.tys.intern(TypeKind::Char);
            return E::V(self.int(c as i128), ct);
        }
        if t == Term::StrLit as u8 {
            let Some(bytes) = crate::literals::parse_str(icx.tok_str(a)) else {
                return self.fail(n, "malformed string");
            };
            let s = self.string(&bytes);
            let st = self.tys.intern(TypeKind::Str);
            let rt = self.t_ref(false, st);
            return E::V(Operand::Str(s), rt);
        }
        if t == Term::FmtLit as u8 {
            return self.fstring(n, a);
        }
        if t == Term::KwSelf as u8 {
            return match icx.uses(n).first().map(|u| u.res).and_then(|r| self.local_of(r)) {
                Some(l) => E::P(self.local_place(l)),
                None => self.fail(n, "unresolved self"),
            };
        }
        if t == Term::LParen as u8 {
            return self.paren(n, want, mut_slice);
        }
        if t == Term::LBracket as u8 {
            return self.array_lit(n);
        }
        if t == Term::KwFn as u8 {
            return self.closure(n);
        }
        // a path without suffix is a Postfix; this is a bare primary used directly
        self.postfix_primary(n)
    }

    fn postfix_primary(&mut self, n: u32) -> E {
        let icx = self.icx;
        let a = icx.a(n);
        match icx.use_at(n, a) {
            Some(u) => self.path_val(u.res, a, n),
            None => self.fail(n, "unresolved name"),
        }
    }

    fn paren(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        let icx = self.icx;
        let a = icx.a(n);
        let close = icx.close(a);
        let kids = self.kids(n);
        if kids.is_empty() {
            return E::Unit;
        }
        if kids.len() == 1 && !icx.is(close - 1, Term::Comma) {
            return self.expr_mode(kids[0], want, mut_slice);
        }
        let ty = self.nty(n);
        let ets: Vec<Ty> = match self.kind(ty) {
            TypeKind::Tuple(ts) => ts.to_vec(),
            _ => vec![TypeId::NONE; kids.len()],
        };
        let mut vs = Vec::with_capacity(kids.len());
        let mut held = Vec::new();
        for (k, &c) in kids.iter().enumerate() {
            let w = ets.get(k).copied().filter(|t| !t.is_none());
            let Some((v, _)) = self.operand_held(c, w, &kids[k + 1..], &mut held) else { return E::Never };
            vs.push(v);
        }
        self.release(&held);
        E::V(self.opn(Op::Make, ty, &vs), ty)
    }

    fn array_lit(&mut self, n: u32) -> E {
        let icx = self.icx;
        let kids = self.kids(n);
        let ty = self.nty(n);
        let TypeKind::Array { elem, len } = self.kind(ty) else { return self.fail(n, "array type") };
        if kids.len() == 2 && icx.is(icx.end_tok(kids[0]) + 1, Term::Semi) {
            let into = match self.f.fill_into {
                Some((at, l)) if at == n => {
                    self.f.fill_into = None;
                    Some(l)
                }
                _ => None,
            };
            let Some(v) = self.val(kids[0], Some(elem)) else { return E::Never };
            let Some(len) = len.value() else { return self.fail(n, "array length") };
            if self.g.borrows
                && len >= 2
                && !self.is_copy(elem)
                && let Operand::Value(value) = self.unit_val()
            {
                // each element after the first is a second owner of the one value
                self.f.events.push(stave_ir::EventMark { value, kind: stave_ir::EventKind::Repeat });
            }
            return self.repeat_fill(v, elem, ty, len, into);
        }
        let mut vs = Vec::with_capacity(kids.len());
        let mut held = Vec::new();
        for (k, &c) in kids.iter().enumerate() {
            let Some((v, _)) = self.operand_held(c, Some(elem), &kids[k + 1..], &mut held) else {
                return E::Never;
            };
            vs.push(v);
        }
        self.release(&held);
        E::V(self.opn(Op::Make, ty, &vs), ty)
    }

    /// Array `ty` of `len` copies of the lowered value `v` of type `elem`. Up to
    /// [`REPEAT_MAKE_MAX`] elements it is one `make` of `len` operands. A longer array is a
    /// frame slot filled by a counted loop that stores `v` into each element (no loop for a
    /// zero-size element), so the code does not grow with `len`; the result is then the slot's
    /// place, which owns nothing: more than one copy of a value needs it to be Copy. `into`: the
    /// local in a slot a `let` binds to the array, whose slot is the one filled (and begun here).
    pub(crate) fn repeat_fill(&mut self, v: Operand, elem: Ty, ty: Ty, len: u64, into: Option<usize>) -> E {
        if len <= REPEAT_MAKE_MAX {
            let vs = vec![v; len as usize];
            return E::V(self.opn(Op::Make, ty, &vs), ty);
        }
        let pt = self.t_ref(true, ty);
        let s = match into.and_then(|l| Some((l, self.f.slot.get(l).copied().flatten()?))) {
            Some((l, s)) => {
                self.local_event(stave_ir::EventKind::Begin, l);
                s
            }
            None => {
                let s = self.new_slot(ty);
                // each evaluation is a new temporary
                self.event(stave_ir::EventKind::Begin, s, pt);
                if self.g.borrows && !self.f.stmts.is_empty() {
                    self.made_at();
                    self.f.stmt_slots.push((s, pt));
                }
                s
            }
        };
        if self.layout(elem).is_none_or(|l| l.0 > 0) {
            let us = self.t_usize();
            let (head, hv) = self.f.b.create_block_with(&[FnCx::ir(us)]);
            let body = self.f.b.create_block();
            let exit = self.f.b.create_block();
            let z = self.int(0);
            self.f.b.br(head, &[z]);
            self.f.b.switch_to(head);
            let i = Operand::Value(hv[0]);
            let nn = self.int(len as i128);
            let bt = self.t_bool();
            let c = self.op2(Op::Lt, bt, i, nn);
            self.f.b.cbr(c, body, &[], exit, &[]);
            self.f.b.switch_to(body);
            let ep = self.t_ref(true, elem);
            let a = self.op2(Op::ElemAddr, ep, s, i);
            self.f.b.store(a, v);
            let one = self.int(1);
            let next = self.op2(Op::AddWrap, us, i, one);
            self.f.b.br(head, &[next]);
            self.f.b.switch_to(exit);
        }
        E::P(Place { base: Base::Mem(s, pt), proj: Vec::new(), ty, root: None, shared: false })
    }

    // ---------- paths ----------

    fn fn_item_target(&mut self, tok: u32, node: u32) -> E {
        let end = self.icx.end_tok(node);
        let tgt = self.target(end).or_else(|| self.target(tok)).cloned();
        match tgt {
            Some(Target::Fn { decl, args }) => {
                let args: Vec<GArg> = args.iter().map(|a| self.sub_garg(*a)).collect();
                let ty = match self.nty(node) {
                    t if !t.is_none() => t,
                    _ => self
                        .tb
                        .and_then(|b| b.fn_item_ty(end).or_else(|| b.fn_item_ty(tok)))
                        .map_or(TypeId::NONE, |t| self.sub(t)),
                };
                let f = self.req(Req::Inst(InstKey { decl, args }));
                E::V(Operand::Func(f), ty)
            }
            _ => self.fail_at(Some(tok), "fn value without a target"),
        }
    }

    /// The value of a path that ends at `tok` (the chain's node `node`).
    fn path_val(&mut self, res: Res, tok: u32, node: u32) -> E {
        let icx = self.icx;
        if let Some(l) = self.local_of(res) {
            return E::P(self.local_place(l));
        }
        match res {
            Res::Generic(g) if g.is_const => {
                let sig_np = self.cur_n_parent;
                let idx = if g.level == 0 { g.index } else { sig_np + g.index };
                let ct = self.cur_generic_const_ty(idx);
                match self.args.get(idx as usize) {
                    Some(GArg::Const(ConstArg::Value(v))) => {
                        let v = *v as i128;
                        E::V(self.int(v), ct)
                    }
                    _ => self.fail_at(Some(tok), "unbound const generic"),
                }
            }
            Res::Decl(d) => match self.decl_kind(d) {
                Some(crate::decls::DeclKind::Const) => self.const_use(d, tok),
                Some(crate::decls::DeclKind::Static) => self.static_place(d, tok),
                Some(crate::decls::DeclKind::Fn | crate::decls::DeclKind::Method) => {
                    self.fn_item_target(tok, node)
                }
                Some(crate::decls::DeclKind::Variant) => {
                    // the enum type the type checker gave the value: the chain's node has the
                    // type of its last step only
                    let end = icx.end_tok(node);
                    let (idx, ty) = match self.target(end) {
                        Some(Target::Variant { index, ty, .. }) => (*index, *ty),
                        _ => return self.fail_at(Some(tok), "a variant value without a target"),
                    };
                    self.variant_make(idx, ty, Some(tok))
                }
                _ => self.fail_at(Some(tok), "not a value"),
            },
            _ => self.fail_at(Some(tok), "not a value"),
        }
    }

    fn static_place(&mut self, d: crate::ids::DeclId, tok: u32) -> E {
        let Some(&idx) = self.g.statics.get(&d) else {
            return self.fail_at(Some(tok), "static without a value");
        };
        let Some(c) = self.g.sigs.konst(d) else { return self.fail_at(Some(tok), "static") };
        let ty = c.ty;
        let pt = self.t_ptr(true, ty);
        let id = self.intrinsic(stave_ir::intrinsics::STATIC_ADDR);
        let i = self.int(idx as i128);
        let p = Operand::Value(self.f.b.op(stave_ir::Op::Intrinsic(id), FnCx::ir(pt), &[i]));
        E::P(Place { base: Base::Mem(p, pt), proj: Vec::new(), ty, root: None, shared: false })
    }

    /// The value of const `d`. One with more than [`crate::lower::CONST_INLINE_CELLS`] value
    /// cells stays in its read-only static image as a place (`ConstMem`), so reads, element
    /// loads, and `&` borrows address `.rodata` directly without an eager full-value load;
    /// smaller consts are built in place.
    pub fn const_use(&mut self, d: crate::ids::DeclId, tok: u32) -> E {
        let Some(c) = self.g.sigs.konst(d) else { return self.fail_at(Some(tok), "const") };
        let (ty, Some(v)) = (c.ty, c.value.clone()) else {
            return self.fail_at(Some(tok), "const without a value");
        };
        if let Some(&idx) = self.g.statics.get(&d) {
            let pt = self.t_ptr(false, ty);
            let id = self.intrinsic(stave_ir::intrinsics::STATIC_ADDR);
            let i = self.int(idx as i128);
            let p = Operand::Value(self.f.b.op(stave_ir::Op::Intrinsic(id), FnCx::ir(pt), &[i]));
            return E::P(Place {
                base: Base::ConstMem(p, pt),
                proj: Vec::new(),
                ty,
                root: None,
                shared: true,
            });
        }
        self.const_val(&v, ty, tok)
    }

    /// A const value of type `ty`.
    pub fn const_val(&mut self, v: &crate::consteval::Val, ty: Ty, tok: u32) -> E {
        use crate::consteval::Val;
        match v {
            Val::Int(i) => match self.kind(ty) {
                TypeKind::Float(FloatBits::F32) => E::V(self.f.b.f32(*i as f32), ty),
                TypeKind::Float(FloatBits::F64) => E::V(self.f.b.f64(*i as f64), ty),
                _ => E::V(self.int(*i), ty),
            },
            Val::Float(x) => match self.kind(ty) {
                TypeKind::Float(FloatBits::F32) => E::V(self.f.b.f32(*x as f32), ty),
                TypeKind::Float(FloatBits::F64) => E::V(self.f.b.f64(*x), ty),
                _ => self.unsupported_at(Some(tok), "f16/bf16 constants are not supported"),
            },
            Val::Bool(b) => E::V(self.int(i128::from(*b)), ty),
            Val::Char(c) => E::V(self.int(*c as i128), ty),
            Val::Str(bytes) => {
                let s = self.string(bytes);
                E::V(Operand::Str(s), ty)
            }
            Val::Agg(vs) => {
                if vs.is_empty() && self.is_unit(ty) {
                    return E::Unit;
                }
                let ets: Vec<Ty> = match self.kind(ty) {
                    TypeKind::Tuple(ts) => ts.to_vec(),
                    TypeKind::Array { elem, .. } => vec![elem; vs.len()],
                    TypeKind::Adt { .. } => {
                        self.adt_fields(ty).and_then(|v| v.into_iter().next()).unwrap_or_default()
                    }
                    _ => return self.fail_at(Some(tok), "const aggregate type"),
                };
                let mut ops = Vec::with_capacity(vs.len());
                for (x, &t) in vs.iter().zip(&ets) {
                    let e = self.const_val(x, t, tok);
                    let Some(o) = self.operand_of(e) else { return E::Never };
                    ops.push(o);
                }
                E::V(self.opn(Op::Make, ty, &ops), ty)
            }
            Val::Variant(vi, fs) => {
                let fts = self.adt_fields(ty).and_then(|v| v.get(*vi as usize).cloned()).unwrap_or_default();
                let mut ops = vec![self.int(*vi as i128)];
                for (x, &t) in fs.iter().zip(&fts) {
                    let e = self.const_val(x, t, tok);
                    let Some(o) = self.operand_of(e) else { return E::Never };
                    ops.push(o);
                }
                E::V(self.opn(Op::EnumMake, ty, &ops), ty)
            }
            Val::Rep(x, n) => {
                let TypeKind::Array { elem, .. } = self.kind(ty) else {
                    return self.fail_at(Some(tok), "const repeat of a type that is not an array");
                };
                let e = self.const_val(x, elem, tok);
                let Some(o) = self.operand_of(e) else { return E::Never };
                self.repeat_fill(o, elem, ty, *n, None)
            }
        }
    }

    // ---------- postfix chains ----------

    /// Whether steps from `p` through `pend` consume a slice by `&mut` (directly via
    /// `.mut_method()` or at the end of a `&mut` enclosing borrow, through chained slices).
    fn tail_mut_slice(&self, mut p: u32, pend: u32, outer_ms: bool) -> bool {
        let icx = self.icx;
        while p <= pend {
            let t = icx.tk(p);
            if t == Term::LBracket as u8 {
                if !matches!(self.target(p), Some(Target::Slice { .. })) {
                    return false;
                }
                p = icx.close(p) + 1;
                continue;
            }
            if t == Term::Dot as u8 && icx.is(p + 1, Term::Ident) {
                let seg = p + 1;
                let mut q = p + 2;
                if icx.is(q, Term::ColonColon) {
                    let (e, partial) = icx.angle_end(q + 1);
                    q = if partial { e - 1 } else { e };
                }
                if icx.is(q, Term::LParen) {
                    return matches!(
                        self.target(seg),
                        Some(Target::Method { adjust, .. }) if adjust.autoref == Some(true)
                    );
                }
                return false;
            }
            return false;
        }
        outer_ms
    }

    /// A postfix chain: a `Postfix`, or a bare `Primary` path (no steps).
    fn postfix(&mut self, n: u32, want: Option<Ty>, mut_slice: bool) -> E {
        let icx = self.icx;
        let kids = self.kids(n);
        let Some(prim) = icx.chain_head(n) else { return self.fail(n, "empty postfix") };
        let pa = icx.a(prim);
        let pend = icx.postfix_end(n);
        let prim_end = icx.primary_end(prim);
        let only = pend == prim_end;
        let mut kid = 1usize;
        let mut cur = if icx.is(pa, Term::Ident) {
            match icx.use_at(prim, pa) {
                Some(u) => Cur::Path(u.res, pa),
                None => match icx.deferred_at(prim, pa) {
                    Some(_) => Cur::TypeRel,
                    None => return self.fail(n, "unresolved name"),
                },
            }
        } else if icx.is(pa, Term::KwSelfType) {
            Cur::Path(Res::SelfType, pa)
        } else {
            let prim_ms = self.tail_mut_slice(prim_end + 1, pend, mut_slice);
            Cur::Val(self.expr_mode(prim, if only { want } else { None }, prim_ms))
        };
        let mut p = prim_end + 1;
        // the value of the chain so far in the drop schedule: the head's (through parentheses),
        // then the chain up to the last token of the last step
        let head_key = crate::drops::value_key(&icx, prim);
        for _ in 0..10_000_000 {
            if !self.open() {
                return E::Never;
            }
            let rk = if p == prim_end + 1 { head_key } else { Made::step(&icx, n, p - 1) };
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
                    cur = Cur::Path(u.res, seg);
                    p = q;
                    continue;
                }
                if !matches!(cur, Cur::Val(_))
                    && let Some(d) = icx.deferred_at(prim, seg)
                    && d.kind == DeferKind::TypeRelative
                {
                    cur = Cur::TypeRel;
                    p = q;
                    continue;
                }
                let recv = self.cur_value(cur, prim);
                if matches!(recv, E::Never) {
                    return E::Never;
                }
                if icx.is(q, Term::LParen) {
                    let close = icx.close(q);
                    let args = if close == q + 1 {
                        crate::itemcx::Kids::default()
                    } else {
                        let a = kids.get(kid).copied();
                        kid += 1;
                        a.map(|a| icx.kids_vec(a)).unwrap_or_default()
                    };
                    let last = close == pend;
                    cur = Cur::Val(self.method_call(n, recv, seg, &args, last, rk));
                    p = close + 1;
                } else {
                    cur = Cur::Val(self.field_step(recv, seg, rk));
                    p = q;
                }
                continue;
            }
            if t == Term::Dot as u8 && icx.is(p + 1, Term::IntLit) {
                let recv = self.cur_value(cur, prim);
                cur = Cur::Val(self.field_step(recv, p + 1, rk));
                p += 2;
                continue;
            }
            if t == Term::DotLBrace as u8 {
                let close = icx.close(p);
                let sl = kids.get(kid).copied();
                kid += 1;
                cur = Cur::Val(self.struct_lit(sl, p));
                p = close + 1;
                continue;
            }
            if t == Term::LParen as u8 {
                let close = icx.close(p);
                let args = if close == p + 1 {
                    crate::itemcx::Kids::default()
                } else {
                    let a = kids.get(kid).copied();
                    kid += 1;
                    a.map(|a| icx.kids_vec(a)).unwrap_or_default()
                };
                cur = Cur::Val(self.call(cur, prim, p, &args));
                p = close + 1;
                continue;
            }
            if t == Term::LBracket as u8 {
                let close = icx.close(p);
                let ie = kids.get(kid).copied();
                kid += 1;
                let base = self.cur_value(cur, prim);
                let mut_s = self.tail_mut_slice(close + 1, pend, mut_slice);
                cur = Cur::Val(self.index_step(base, ie, p, rk, mut_s));
                p = close + 1;
                continue;
            }
            if t == Term::Question as u8 {
                let base = self.cur_value(cur, prim);
                cur = Cur::Val(self.try_step(n, base, p));
                p += 1;
                continue;
            }
            break;
        }
        match cur {
            Cur::Val(e) => e,
            Cur::Path(res, tok) => self.path_val(res, tok, if only { prim } else { n }),
            Cur::TypeRel => {
                let node = if only { prim } else { n };
                let end = icx.end_tok(node);
                self.type_rel_value(end, node, n)
            }
        }
    }

    fn variant_make(&mut self, idx: u32, ty: TypeId, tok: Option<u32>) -> E {
        let ty = self.sub(ty);
        if !matches!(self.kind(ty), TypeKind::Adt { .. }) {
            return self.fail_at(tok, "variant value type");
        }
        let i = self.int(idx as i128);
        E::V(self.opn(Op::EnumMake, ty, &[i]), ty)
    }

    fn type_rel_value(&mut self, end: u32, val_node: u32, err_node: u32) -> E {
        match self.target(end) {
            Some(Target::Fn { .. }) => self.fn_item_target(end, val_node),
            Some(Target::Variant { index, ty, .. }) => {
                let (idx, ty) = (*index, *ty);
                self.variant_make(idx, ty, Some(end))
            }
            _ => self.fail(err_node, "type-relative path is not a value"),
        }
    }

    fn cur_value(&mut self, cur: Cur, prim: u32) -> E {
        match cur {
            Cur::Val(e) => e,
            Cur::Path(res, tok) => self.path_val(res, tok, prim),
            Cur::TypeRel => {
                let end = self.icx.end_tok(prim);
                self.type_rel_value(end, prim, prim)
            }
        }
    }

    /// Applies `derefs` auto-derefs to a place. Each pointer is read here, before the place's
    /// later operands (an index, a range, an assignment's right side), and the place is reached
    /// through the value read: the borrow checker keeps those operands from changing what is
    /// read here (stave-borrow `Builder::resolved_prefixes`, E0501 case `place`).
    fn derefs(&mut self, mut p: Place, k: u32) -> Option<Place> {
        for _ in 0..k {
            let v = self.peek(&p)?;
            let t = p.ty;
            let s = p.shared;
            p = self.deref_from(v, t, s);
        }
        Some(p)
    }

    /// `rk`: the receiver's value in the drop schedule.
    fn field_step(&mut self, recv: E, tok: u32, rk: Made) -> E {
        let (index, derefs) = match self.target(tok) {
            Some(Target::Field { index, derefs, .. }) => (*index, *derefs),
            Some(Target::TupleField { index, derefs }) => (*index, *derefs),
            Some(Target::Column { index, derefs }) => {
                let (i, d) = (*index, *derefs);
                return self.column_step(recv, tok, i, d, rk);
            }
            _ => return self.fail_at(Some(tok), "field without a target"),
        };
        let Some(p) = self.place_of(recv) else { return E::Never };
        let p = self.own_temp(p, rk);
        let Some(mut p) = self.derefs(p, derefs) else { return E::Never };
        let ft = match self.kind(p.ty) {
            TypeKind::Tuple(ts) => ts.get(index as usize).copied(),
            TypeKind::Range { elem, .. } => Some(elem),
            TypeKind::Adt { .. } => {
                self.adt_fields(p.ty).and_then(|v| v.first().and_then(|f| f.get(index as usize).copied()))
            }
            _ => None,
        };
        let Some(ft) = ft else {
            let k = self.kind(p.ty);
            return self.fail_at(Some(tok), format!("field type of {k:?}"));
        };
        p.proj.push(Proj::Field(index, ft));
        p.ty = ft;
        E::P(p)
    }

    /// The row type of a `std.soa.Soa<T>` instance and its `ptr`, `len`, `cap` fields (index,
    /// type).
    fn soa_parts(&mut self, t: Ty) -> Option<(Ty, [(u32, Ty); 3])> {
        let TypeKind::Adt { def, args } = self.kind(t) else { return None };
        if def.is_none() || def != self.g.sigs.lang.soa {
            return None;
        }
        let Some(GArg::Type(row)) = args.first().copied() else { return None };
        let names: Vec<crate::ids::Sym> =
            self.g.sigs.adt(def)?.variants.first()?.fields.iter().map(|f| f.name).collect();
        let tys = self.adt_fields(t)?.into_iter().next()?;
        let mut out = [(0u32, TypeId::NONE); 3];
        for (k, want) in ["ptr", "len", "cap"].into_iter().enumerate() {
            let s = self.g.prog.strings.lookup(want)?;
            let i = names.iter().position(|&n| n == s)?;
            out[k] = (i as u32, *tys.get(i)?);
        }
        Some((row, out))
    }

    /// The column types of row type `row`: its fields in declaration order (a non-struct row,
    /// possible only through a generic instance, is one column of the whole value).
    fn soa_columns(&mut self, row: Ty) -> (Vec<Ty>, bool) {
        let is_struct = matches!(self.kind(row), TypeKind::Adt { def, .. }
            if self.g.sigs.adt(def).is_some_and(|a| !a.is_enum));
        if is_struct {
            (self.adt_fields(row).and_then(|v| v.into_iter().next()).unwrap_or_default(), true)
        } else {
            // a non-struct row reaches here only through a generic instance (E0910 checks written
            // and std.soa-call row types, not instances): the whole value is one column
            (vec![row], false)
        }
    }

    /// The byte offset of column `k` per row of capacity: the sizes of columns `0..k`.
    fn soa_prefix(&mut self, cols: &[Ty], k: usize) -> Option<u64> {
        let mut off = 0u64;
        for &c in &cols[..k] {
            off = off.wrapping_add(self.layout(c)?.0);
        }
        Some(off)
    }

    /// Column `index` of a `std.soa.Soa<T>` place: the `len` rows of field `index` of T, a `[F]`
    /// place. Layout (std/soa.stv): one buffer `ptr` of `cap` rows, column k at byte
    /// `cap * (sizes of fields 0..k)`; the products cannot overflow (the buffer holds
    /// `cap * row size` bytes), so they wrap. `ptr`, `len`, `cap` are read here, as a
    /// dereference's pointer is ([`Self::derefs`]).
    fn column_step(&mut self, recv: E, tok: u32, index: u32, derefs: u32, rk: Made) -> E {
        let Some(p) = self.place_of(recv) else { return E::Never };
        let p = self.own_temp(p, rk);
        let Some(p) = self.derefs(p, derefs) else { return E::Never };
        let Some((row, [ptr, len, cap])) = self.soa_parts(p.ty) else {
            return self.fail_at(Some(tok), "column of a non-Soa value");
        };
        let (cols, _) = self.soa_columns(row);
        let Some(&ft) = cols.get(index as usize) else { return self.fail_at(Some(tok), "column index") };
        let Some(off) = self.soa_prefix(&cols, index as usize) else {
            return self.fail_at(Some(tok), "layout");
        };
        let mut vals = Vec::with_capacity(3);
        for (i, t) in [ptr, len, cap] {
            let mut q = p.clone();
            q.proj.push(Proj::Field(i, t));
            q.ty = t;
            let Some(v) = self.peek(&q) else { return E::Never };
            vals.push(v);
        }
        let (base, n, c) = (vals[0], vals[1], vals[2]);
        let us = self.t_usize();
        let k = self.int(off as i128);
        let boff = self.op2(Op::MulWrap, us, c, k);
        let at = self.op2(Op::ElemAddr, ptr.1, base, boff);
        let mutable = match &p.base {
            Base::Mem(_, t) | Base::ConstMem(_, t) => self.pointee(*t).is_none_or(|x| x.1),
            _ => true,
        };
        let ept = self.t_ptr(mutable, ft);
        let ep = self.op1(Op::Cast(CastKind::Exact), ept, at);
        let st = self.tys.intern(TypeKind::Slice { elem: ft, align: 0 });
        let srt = self.t_ref(mutable, st);
        let s = self.op2(Op::SliceMake, srt, ep, n);
        E::P(Place {
            base: Base::Mem(s, srt),
            proj: Vec::new(),
            ty: st,
            root: None,
            shared: p.shared || !mutable,
        })
    }

    /// `soa_read` / `soa_write` / `soa_row_size` of `std.soa` on row type `row`: row `i` is
    /// element `i` of every column (layout at [`Self::column_step`]); one load or store per
    /// column.
    fn soa_row(&mut self, op: crate::prim::Builtin, row: Ty, args: &[u32], ctok: u32) -> E {
        use crate::prim::Builtin;
        let (cols, is_struct) = self.soa_columns(row);
        let us = self.t_usize();
        let Some(total) = self.soa_prefix(&cols, cols.len()) else {
            return self.fail_at(Some(ctok), "layout");
        };
        if op == Builtin::SoaRowSize {
            return E::V(self.int(total as i128), us);
        }
        let write = op == Builtin::SoaWrite;
        let u8t = self.t_int(false, crate::types::IntBits::B8);
        let bpt = self.t_ptr(write, u8t);
        let mut ps = vec![bpt, us, us];
        if write {
            ps.push(row);
        }
        let Some(vs) = self.args(args, &ps) else { return E::Never };
        let (base, cap, i) = (vs[0], vs[1], vs[2]);
        let mut loaded = Vec::with_capacity(cols.len());
        for k in 0..cols.len() {
            let ft = cols[k];
            let Some(pre) = self.soa_prefix(&cols, k) else { return self.fail_at(Some(ctok), "layout") };
            let Some((size, _)) = self.layout(ft) else { return self.fail_at(Some(ctok), "layout") };
            let (kp, ks) = (self.int(pre as i128), self.int(size as i128));
            let col = self.op2(Op::MulWrap, us, cap, kp);
            let el = self.op2(Op::MulWrap, us, i, ks);
            let off = self.op2(Op::AddWrap, us, col, el);
            let at = self.op2(Op::ElemAddr, bpt, base, off);
            let fpt = self.t_ptr(write, ft);
            let fp = self.op1(Op::Cast(CastKind::Exact), fpt, at);
            if write {
                let v = if is_struct {
                    let ki = self.int(k as i128);
                    self.op2(Op::Get, ft, vs[3], ki)
                } else {
                    vs[3]
                };
                self.f.b.store(fp, v);
            } else {
                loaded.push(Operand::Value(self.f.b.load(FnCx::ir(ft), fp)));
            }
        }
        if write {
            return E::Unit;
        }
        if is_struct {
            return E::V(self.opn(Op::Make, row, &loaded), row);
        }
        match loaded.first() {
            Some(&v) => E::V(v, row),
            None => self.fail_at(Some(ctok), "soa_read"),
        }
    }

    /// The element type of a `std.vec.Vec<T>` instance and its `ptr`, `len` fields (index,
    /// type).
    fn vec_parts(&mut self, t: Ty) -> Option<(Ty, [(u32, Ty); 2])> {
        let TypeKind::Adt { def, args } = self.kind(t) else { return None };
        if def.is_none() || def != self.g.sigs.lang.vec {
            return None;
        }
        let Some(GArg::Type(elem)) = args.first().copied() else { return None };
        let names: Vec<crate::ids::Sym> =
            self.g.sigs.adt(def)?.variants.first()?.fields.iter().map(|f| f.name).collect();
        let tys = self.adt_fields(t)?.into_iter().next()?;
        let mut out = [(0u32, TypeId::NONE); 2];
        for (k, want) in ["ptr", "len"].into_iter().enumerate() {
            let s = self.g.prog.strings.lookup(want)?;
            let i = names.iter().position(|&n| n == s)?;
            out[k] = (i as u32, *tys.get(i)?);
        }
        Some((elem, out))
    }

    /// The elements of a `std.vec.Vec<T>` place: the `[T]` place of the first `len` slots
    /// behind `ptr` (std/vec.stv), writable when the Vec place is. `ptr` and `len` are read
    /// here, as a dereference's pointer is ([`Self::derefs`]): before the index or range
    /// operands of the step, which the borrow checker keeps from changing the Vec.
    fn vec_elems(&mut self, p: Place, tok: u32) -> Option<Place> {
        let Some((elem, [ptr, len])) = self.vec_parts(p.ty) else {
            let _ = self.fail_at(Some(tok), "element of a non-Vec value");
            return None;
        };
        let mut vals = Vec::with_capacity(2);
        for (i, t) in [ptr, len] {
            let mut q = p.clone();
            q.proj.push(Proj::Field(i, t));
            q.ty = t;
            vals.push(self.peek(&q)?);
        }
        let mutable = match &p.base {
            Base::Mem(_, t) | Base::ConstMem(_, t) => self.pointee(*t).is_none_or(|x| x.1),
            _ => true,
        };
        // `ptr` is a `*mut T`: behind a `&` the elements are reached through a `*const T`
        let ept = self.t_ptr(mutable, elem);
        let ep = if ept == ptr.1 { vals[0] } else { self.op1(Op::Cast(CastKind::Exact), ept, vals[0]) };
        let st = self.tys.intern(TypeKind::Slice { elem, align: 0 });
        let srt = self.t_ref(mutable, st);
        let s = self.op2(Op::SliceMake, srt, ep, vals[1]);
        Some(Place {
            base: Base::Mem(s, srt),
            proj: Vec::new(),
            ty: st,
            root: None,
            shared: p.shared || !mutable,
        })
    }

    /// The elements of the `std.vec.Vec<T>` behind reference place `p` (a `&Vec<T>` or
    /// `&mut Vec<T>`), as a slice reference and its type: what a `for` loop over the reference
    /// iterates. The reference, then the Vec's `ptr` and `len`, are read here, once.
    pub(crate) fn vec_ref_elems(&mut self, p: &Place, tok: u32) -> Option<(Operand, Ty)> {
        let v = self.peek(p)?;
        let vp = self.deref_from(v, p.ty, p.shared);
        let q = self.vec_elems(vp, tok)?;
        match q.base {
            Base::Mem(s, st) => Some((s, st)),
            _ => None,
        }
    }

    fn index_step(&mut self, base: E, ie: Option<u32>, tok: u32, rk: Made, mut_slice: bool) -> E {
        // the type checker's answer, read once: which kind of step this `[` is
        let (derefs, vec, slice) = match self.target(tok) {
            Some(Target::Index { derefs }) => (*derefs, false, false),
            Some(Target::Slice { derefs }) => (*derefs, false, true),
            Some(Target::VecIndex { derefs }) => (*derefs, true, false),
            Some(Target::VecSlice { derefs }) => (*derefs, true, true),
            _ => return self.fail_at(Some(tok), "index without a target"),
        };
        if slice {
            return self.slice_step(base, ie, tok, derefs, vec, rk, mut_slice);
        }
        let Some(ie) = ie else { return self.fail_at(Some(tok), "index") };
        let Some(p) = self.place_of(base) else { return E::Never };
        let p = self.own_temp(p, rk);
        let Some(mut p) = self.derefs(p, derefs) else { return E::Never };
        if vec {
            let Some(q) = self.vec_elems(p, tok) else { return E::Never };
            p = q;
        }
        let us = self.t_usize();
        let Some(i) = self.val(ie, Some(us)) else { return E::Never };
        let (et, len) = match self.kind(p.ty) {
            TypeKind::Array { elem, len } => (elem, len.value()),
            TypeKind::Slice { elem, .. } => (elem, None),
            _ => return self.fail_at(Some(tok), "indexing a non-array"),
        };
        if let (Some(k), Some(n)) = (self.kval(i), len)
            && (k < 0 || k as u128 >= n as u128)
        {
            self.trapping(tok, Op::Panic(PanicKind::Bounds), None, &[]);
            self.after_trap();
        }
        p.proj.push(Proj::Elem(i, et, tok));
        p.ty = et;
        E::P(p)
    }

    /// `xs[a..b]` (`xs[a..=b]`: end `b + 1`): the slice place of elements `a..end` of an array
    /// or slice of length `n`, after the tests `end <= n` (inclusive: `b < n`, so `b + 1` cannot
    /// overflow) and `a <= end`, each a branch to `panic.bounds`. Constant operands are tested
    /// here: a range out of a constant length is an unconditional `panic.bounds`, and the code
    /// after it takes the empty slice at the start ([`FnCx::after_trap`]).
    #[allow(clippy::too_many_arguments)]
    fn slice_step(
        &mut self,
        base: E,
        ie: Option<u32>,
        tok: u32,
        derefs: u32,
        vec: bool,
        rk: Made,
        mut_slice: bool,
    ) -> E {
        let Some(ie) = ie else { return self.fail_at(Some(tok), "slice") };
        let Some(p) = self.place_of(base) else { return E::Never };
        let p = self.own_temp(p, rk);
        let Some(mut p) = self.derefs(p, derefs) else { return E::Never };
        if vec {
            let Some(q) = self.vec_elems(p, tok) else { return E::Never };
            p = q;
        }
        let rt = self.nty(ie);
        let inclusive = matches!(self.kind(rt), TypeKind::Range { inclusive: true, .. });
        if self.icx.kind(ie) != Some(NodeKind::RangeExpr) {
            return self.fail_at(Some(tok), "slice without a range");
        }
        let rk = self.kids(ie);
        let (Some(&l), Some(&r)) = (rk.first(), rk.get(1)) else {
            return self.fail_at(Some(tok), "slice range");
        };
        let us = self.t_usize();
        let Some(a) = self.val(l, Some(us)) else { return E::Never };
        let Some(b) = self.val(r, Some(us)) else { return E::Never };
        let (elem, len) = match self.kind(p.ty) {
            TypeKind::Array { elem, len } => (elem, len.value()),
            TypeKind::Slice { elem, .. } => (elem, None),
            _ => return self.fail_at(Some(tok), "slicing a non-array"),
        };
        let (ka, kb, kn) = (self.kval(a), self.kval(b), len.map(i128::from));
        let ke = kb.map(|k| k + i128::from(inclusive));
        // `xs[a..=usize::MAX]` never fits: its end is not a `usize`
        let out = matches!((ke, kn), (Some(e), Some(n)) if e > n)
            || matches!((ka, ke), (Some(a), Some(e)) if a > e)
            || ke.is_some_and(|e| e > i128::from(u64::MAX));
        let const_base = matches!(p.base, Base::ConstMem(..));
        let copy = const_base && (mut_slice || self.has_cell(p.ty));
        if out {
            self.trapping(tok, Op::Panic(PanicKind::Bounds), None, &[]);
            self.after_trap();
            let addr = if copy { self.addr_t_mut(&p, None) } else { self.addr_t(&p, None) };
            let Some((bp, bt)) = addr else { return E::Never };
            let z = self.int(0);
            return self.sub_slice(bp, bt, elem, z, z, p.shared, const_base && !copy);
        }
        let addr = if copy { self.addr_t_mut(&p, None) } else { self.addr_t(&p, None) };
        let Some((bp, bt)) = addr else { return E::Never };
        let n = match kn {
            Some(k) => self.int(k),
            None => self.op1(Op::SliceLen, us, bp),
        };
        let end = if inclusive {
            if kb.is_none() || kn.is_none() {
                self.trap_if(Op::Ge, b, n, tok);
            }
            match ke {
                Some(k) => self.int(k),
                None => {
                    let one = self.int(1);
                    let Some(e) = self.trapping(tok, Op::Add, Some(us), &[b, one]) else { return E::Never };
                    e
                }
            }
        } else {
            if kb.is_none() || kn.is_none() {
                self.trap_if(Op::Gt, b, n, tok);
            }
            b
        };
        if ka.is_none() || ke.is_none() {
            self.trap_if(Op::Gt, a, end, tok);
        }
        // a constant start keeps the length `end - a` a term of the bounds facts
        let n = match (ka, ke) {
            (Some(0), _) => end,
            (Some(x), Some(e)) => self.int(e - x),
            (Some(_), None) => match self.trapping(tok, Op::Sub, Some(us), &[end, a]) {
                Some(v) => v,
                None => return E::Never,
            },
            (None, _) => self.op2(Op::SubWrap, us, end, a),
        };
        self.sub_slice(bp, bt, elem, a, n, p.shared, const_base && !copy)
    }

    /// The slice place of the `n` elements from `a` on behind pointer `bp` (type `bt`).
    #[allow(clippy::too_many_arguments)]
    fn sub_slice(
        &mut self,
        bp: Operand,
        bt: Ty,
        elem: Ty,
        a: Operand,
        n: Operand,
        shared: bool,
        const_mem: bool,
    ) -> E {
        let mutable = self.pointee(bt).is_some_and(|x| x.1);
        let st = self.tys.intern(TypeKind::Slice { elem, align: 0 });
        let ept = self.ptr_like(bt, elem);
        let ep = self.op2(Op::ElemAddr, ept, bp, a);
        let srt = self.t_ref(mutable, st);
        let s = self.op2(Op::SliceMake, srt, ep, n);
        E::P(Place {
            base: if const_mem { Base::ConstMem(s, srt) } else { Base::Mem(s, srt) },
            proj: Vec::new(),
            ty: st,
            root: None,
            shared: shared || !mutable,
        })
    }

    /// Branches to `panic.bounds` (site `tok`) when `op x y` (an unsigned compare) holds.
    fn trap_if(&mut self, op: Op, x: Operand, y: Operand, tok: u32) {
        let bt = self.t_bool();
        let c = self.op2(op, bt, x, y);
        let (trap, ok) = (self.f.b.create_block(), self.f.b.create_block());
        self.f.b.cbr(c, trap, &[], ok, &[]);
        self.f.b.switch_to(trap);
        self.trapping(tok, Op::Panic(PanicKind::Bounds), None, &[]);
        self.f.b.unreachable();
        self.f.b.switch_to(ok);
    }

    fn try_step(&mut self, n: u32, base: E, tok: u32) -> E {
        let bt = self.e_ty(&base);
        let Some(v) = self.operand_of(base) else { return E::Never };
        let TypeKind::Adt { def, args } = self.kind(bt) else {
            return self.fail_at(Some(tok), "`?` operand");
        };
        let is_opt = def == self.g.sigs.lang.option;
        let (ok, err) =
            if is_opt { (self.g.opt_some, self.g.opt_none) } else { (self.g.res_ok, self.g.res_err) };
        let payload = match args.first() {
            Some(GArg::Type(t)) => *t,
            _ => return self.fail_at(Some(tok), "`?` payload"),
        };
        let err_ret = self.f.b.create_block();
        let cont = self.f.b.create_block();
        let u32t = self.t_u32();
        let tag = self.op1(Op::EnumTag, u32t, v);
        let okc = self.int(ok as i128);
        let bt2 = self.t_bool();
        let c = self.op2(Op::Eq, bt2, tag, okc);
        self.f.b.cbr(c, cont, &[], err_ret, &[]);
        let snap = self.f.env.clone();
        // error path
        self.f.b.switch_to(err_ret);
        let rt = self.f.ret;
        let r = if is_opt {
            let i = self.int(self.g.opt_none as i128);
            self.opn(Op::EnumMake, rt, &[i])
        } else {
            let et = match args.get(1) {
                Some(GArg::Type(t)) => *t,
                _ => return self.fail_at(Some(tok), "`?` error type"),
            };
            let (a, b) = (self.int(err as i128), self.int(0));
            let e = self.opn(Op::EnumGet, et, &[v, a, b]);
            let ri = match self.kind(rt) {
                TypeKind::Adt { .. } => self.g.res_err,
                _ => err,
            };
            let i = self.int(ri as i128);
            self.opn(Op::EnumMake, rt, &[i, e])
        };
        // before the scope drops and `ensures` checks: a `Result.Err(..)` made by a `Drop` impl
        // there then restarts the trace after this via, not before it
        if !is_opt {
            let hook = self.g.lang.errtrace_push;
            self.errtrace_hook(hook, tok);
        }
        self.exit_drops(crate::drops::Point::Try(tok), 0, 0, (0, 0));
        self.ensures_checks(Some(r), tok);
        if self.open() {
            self.f.b.ret(Some(r));
        }
        // continue
        self.f.env = snap;
        self.f.b.switch_to(cont);
        let _ = n;
        if self.is_unit(payload) {
            return E::Unit;
        }
        let (a, b) = (self.int(ok as i128), self.int(0));
        E::V(self.opn(Op::EnumGet, payload, &[v, a, b]), payload)
    }

    // ---------- calls ----------

    /// If `p` is the whole place of an existing statement temporary of the current statement,
    /// returns its owner index so a caller holding operands across `?` can keep it live until
    /// `release` instead of creating a second temporary under the same `Made` key.
    fn stmt_temp_owner(&self, p: &Place) -> Option<usize> {
        let l = p.root?;
        let t = self.locals.get(l)?.temp?;
        let stmt = self.f.open.last().copied().unwrap_or(crate::temps::NONE);
        (p.proj.is_empty() && t.stmt == stmt && matches!(t.ends, Ends::Stmt(_))).then_some(l)
    }

    /// The value and type of operand `n`, one of a list evaluated left to right. When a later
    /// operand (`rest`) may leave the fn by `?`, the value is held as a temporary, which that
    /// exit drops; the caller releases `held` once the list is consumed.
    fn operand_held(
        &mut self,
        n: u32,
        want: Option<Ty>,
        rest: &[u32],
        held: &mut Vec<usize>,
    ) -> Option<(Operand, Ty)> {
        let e = self.expr(n, want);
        let t = self.e_ty(&e);
        let will_hold = self.try_in(rest);
        if will_hold && matches!(self.coercion_of(n), Some(Coercion::FmtToStr)) {
            // `Coercion::FmtToStr` already made the `String` temporary under `n`'s key; the
            // resulting `&str` needs no drop of its own.
            return Some((self.operand_of(e)?, t));
        }
        if will_hold
            && let E::P(ref p) = e
            && let Some(l) = self.stmt_temp_owner(p)
        {
            let v = self.peek(p)?;
            held.push(l);
            return Some((v, t));
        }
        let v = self.operand_of(e)?;
        if will_hold {
            self.hold(v, t, held, crate::drops::value_key(&self.icx, n));
        }
        Some((v, t))
    }

    /// Lowers call arguments against parameter types.
    fn args(&mut self, args: &[u32], params: &[Ty]) -> Option<Vec<Operand>> {
        self.args_after(args, params, Vec::new())
    }

    /// [`FnCx::args`] after operands already evaluated and held (a by-value receiver).
    fn args_after(&mut self, args: &[u32], params: &[Ty], mut held: Vec<usize>) -> Option<Vec<Operand>> {
        let mut out = Vec::with_capacity(args.len());
        for (k, &a) in args.iter().enumerate() {
            let w = params.get(k).copied();
            out.push(self.operand_held(a, w, &args[k + 1..], &mut held)?.0);
        }
        self.release(&held);
        Some(out)
    }

    fn call(&mut self, cur: Cur, prim: u32, paren: u32, args: &[u32]) -> E {
        let ctok = self.tb().callee(paren).unwrap_or(paren.saturating_sub(1));
        self.cur_tok = ctok;
        let tgt = self.target(paren).cloned();
        match tgt {
            Some(Target::Fn { decl, args: ga }) => {
                let ga: Vec<GArg> = ga.iter().map(|a| self.sub_garg(*a)).collect();
                let k = self.direct_dispatch(decl).unwrap_or(InstKey { decl, args: ga });
                let Some((ps, _)) = self.inst_sig(&k) else { return self.fail_at(Some(ctok), "callee") };
                let Some(vs) = self.args(args, &ps) else { return E::Never };
                self.call_inst(k, &vs, ctok)
            }
            Some(Target::Intrinsic { decl }) => {
                let name = self.g.prog.decl(decl).map_or("", |d| self.g.prog.strings.get(d.name)).to_string();
                let Some(kind) = stave_ir::intrinsics::kind(&name) else {
                    return self.fail_at(Some(ctok), "intrinsic");
                };
                let Some(sig) = self.g.sigs.fn_sig(decl) else {
                    return self.fail_at(Some(ctok), "intrinsic");
                };
                let (ps, ret) = (sig.params.clone(), sig.ret);
                let Some(vs) = self.args(args, &ps) else { return E::Never };
                let target = self.g.prog.target;
                // A compile-time constant: the target baseline as a feature word (closed under
                // implication, like the runtime's word).
                if kind == IntrKind::CpuBaseline {
                    return E::V(self.int(i128::from(target.baseline().bits())), ret);
                }
                if kind == IntrKind::LinkDynamic {
                    return E::V(self.int(i128::from(self.g.link_dyn)), ret);
                }
                // Start code must check the CPU against a baseline above the arch's lowest one,
                // even in a program that never reads the feature word.
                if kind == IntrKind::CpuInit
                    && target.baseline() != target.arch_base().baseline()
                    && let Some(init) = self.g.lang.cpu_init
                {
                    self.req(Req::Inst(InstKey { decl: init, args: Vec::new() }));
                }
                let id = self.intrinsic(&name);
                let rt = self.ret_of(ret);
                let r = self.f.b.intrinsic(id, rt.map(FnCx::ir), &vs);
                // A started thread runs `runtime.thread.entry` from the backend's start stub, which
                // no IR call reaches.
                if matches!(kind, IntrKind::ThreadClone | IntrKind::ThreadStartAddr)
                    && let Some(e) = self.g.lang.thread_entry
                {
                    self.req(Req::Inst(InstKey { decl: e, args: Vec::new() }));
                }
                // Native code runs the copy as a call of `std.slice.copy_raw`, which no IR calls.
                if kind == IntrKind::CopyBytes
                    && let Some(c) = self.g.lang.copy_raw
                {
                    self.req(Req::Inst(InstKey { decl: c, args: Vec::new() }));
                }
                self.call_result(r, ret)
            }
            Some(Target::Variant { decl, index, .. }) => {
                let adt = self.g.prog.decl(decl).map_or(crate::ids::DeclId::NONE, |d| d.parent);
                let made = self.variant_ctor(paren, adt, index, args);
                if adt == self.g.sigs.lang.result && index == self.g.res_err {
                    let hook = self.g.lang.errtrace_restart;
                    self.errtrace_hook(hook, ctok);
                }
                made
            }
            Some(Target::TraitMethod { method, self_ty, args: ga }) => {
                let st = self.sub(self_ty);
                let ga: Vec<GArg> = ga.iter().map(|a| self.sub_garg(*a)).collect();
                let np = self.g.sigs.fn_sig(method).map_or(0, |s| s.n_parent as usize);
                let ta = ga.get(..np.min(ga.len())).unwrap_or(&[]).to_vec();
                let own = ga.get(np..).unwrap_or(&[]).to_vec();
                let w = self.g.world();
                match crate::mono::resolve_trait_method(&w, &mut self.tys, method, st, &ta, &own) {
                    Some(Resolved::Inst(k)) => {
                        let Some((ps, _)) = self.inst_sig(&k) else {
                            return self.fail_at(Some(ctok), "callee");
                        };
                        let Some(vs) = self.args(args, &ps) else { return E::Never };
                        self.call_inst(k, &vs, ctok)
                    }
                    Some(Resolved::BuiltinOp(name)) => {
                        let Some(vs) = self.args(args, &[st, st]) else { return E::Never };
                        self.builtin_trait_op(ctok, name, st, &vs)
                    }
                    None => self.fail_at(Some(ctok), "no impl for a trait method call"),
                }
            }
            Some(Target::FnValue { .. }) => {
                let fe = self.cur_value(cur, prim);
                let ft = self.e_ty(&fe);
                let Some(fv) = self.operand_of(fe) else { return E::Never };
                let TypeKind::Fn { params, ret, .. } = self.kind(ft) else {
                    return self.fail_at(Some(ctok), "call of a non-fn value");
                };
                let Some(vs) = self.args(args, &params) else { return E::Never };
                let rt = self.ret_of(ret);
                // the callee may check a `requires`, reported at the user site
                if self.user && self.g.any_requires {
                    self.user_site(ctok);
                }
                let s = self.site(ctok);
                self.f.b.set_site(s);
                let r = self.f.b.call_ind(fv, rt.map(FnCx::ir), &vs);
                self.f.b.set_site(self.f.stmt_site);
                self.f.last_site = None;
                self.call_result(r, ret)
            }
            Some(Target::FenceStream) => {
                self.f.b.inst(Op::FenceStream, None, &[]);
                E::Unit
            }
            Some(Target::Old) => self.old_value(paren),
            Some(Target::SoaRow { op, ty }) => {
                let row = self.sub(ty);
                self.soa_row(op, row, args, ctok)
            }
            Some(Target::TypeQuery { ty, op }) => {
                let t = self.sub(ty);
                let vt = op.query_ty(&self.tys);
                if op == crate::prim::Builtin::NeedsDrop {
                    let d = self.needs_drop(t);
                    return E::V(self.int(d as i128), vt);
                }
                let Some((s, a)) = self.layout(t) else { return self.fail_at(Some(ctok), "layout") };
                E::V(self.int(if op == crate::prim::Builtin::AlignOf { a } else { s } as i128), vt)
            }
            Some(_) => self.vector_unsupported(Some(ctok), "vector built-in"),
            // A type-relative built-in (`f32x4.splat(x)`) has its target at the name token.
            None => match self.target(ctok) {
                Some(Target::Builtin { name, recv, ret, .. }) => {
                    let (name, recv, ret) = (*name, *recv, *ret);
                    let (t, rt) = (self.sub(recv), self.sub(ret));
                    self.vec_assoc(rt, t, name, args, ctok)
                }
                _ => self.fail_at(Some(ctok), "call without a target"),
            },
        }
    }

    /// A call of `dispatch fn` `decl` from a fn whose needs and the target baseline cover the
    /// first live arm's features calls that arm's target directly: the dispatch would always pick
    /// it there. Only the first arm: an earlier arm may still match at run time otherwise.
    fn direct_dispatch(&self, decl: crate::ids::DeclId) -> Option<InstKey> {
        let prog = self.g.prog;
        let d = prog.decl(decl)?;
        if !d.flags.has(crate::decls::DeclFlags::DISPATCH) {
            return None;
        }
        let b = self.g.brackets.get(d.item.idx())?;
        let icx = crate::itemcx::ItemCx::new(prog, d.item, b)?;
        let plan = crate::dispatch::plan(prog, self.g.tc, &icx, decl)?;
        let (mask, k) = plan.first();
        let have = prog.target.baseline().union(self.needs);
        (mask & !have.bits() == 0).then(|| k.clone())
    }

    /// The type of the value the struct literal or variant constructor with its target at token
    /// `tok` makes: the one the type checker gave it, substituted. Nothing is inferred here.
    fn made_type(&mut self, tok: u32, adt: crate::ids::DeclId) -> Option<Ty> {
        let ty = match self.target(tok) {
            Some(Target::Struct { ty, .. } | Target::Variant { ty, .. }) => *ty,
            _ => return None,
        };
        let ty = self.sub(ty);
        matches!(self.kind(ty), TypeKind::Adt { def, .. } if def == adt).then_some(ty)
    }

    fn variant_ctor(&mut self, tok: u32, adt: crate::ids::DeclId, index: u32, args: &[u32]) -> E {
        let Some(ty) = self.made_type(tok, adt) else {
            return self.fail_at(Some(tok), "a variant constructor without the type of its value");
        };
        let fts = self.adt_fields(ty).and_then(|v| v.get(index as usize).cloned());
        let mut vs = Vec::with_capacity(args.len());
        let mut held = Vec::new();
        for (k, &a) in args.iter().enumerate() {
            let w = fts.as_ref().and_then(|f| f.get(k).copied());
            let Some((v, _)) = self.operand_held(a, w, &args[k + 1..], &mut held) else { return E::Never };
            vs.push(v);
        }
        self.release(&held);
        let mut ops = vec![self.int(index as i128)];
        ops.extend(vs);
        E::V(self.opn(Op::EnumMake, ty, &ops), ty)
    }

    fn struct_lit(&mut self, sl: Option<u32>, tok: u32) -> E {
        let (adt, vidx) = match self.target(tok) {
            Some(Target::Struct { decl, .. }) => (*decl, None),
            Some(Target::Variant { decl, index, .. }) => {
                (self.g.prog.decl(*decl).map_or(crate::ids::DeclId::NONE, |d| d.parent), Some(*index))
            }
            _ => return self.fail_at(Some(tok), "struct literal without a target"),
        };
        let vi = vidx.unwrap_or(0) as usize;
        let Some(ad) = self.g.sigs.adt(adt) else { return self.fail_at(Some(tok), "adt") };
        let Some(var) = ad.variants.get(vi) else { return self.fail_at(Some(tok), "variant") };
        let field_names: Vec<crate::ids::Sym> = var.fields.iter().map(|f| f.name).collect();
        let icx = self.icx;
        let exprs = sl.map(|s| icx.kids_vec(s)).unwrap_or_default();
        let Some(ty) = self.made_type(tok, adt) else {
            return self.fail_at(Some(tok), "a struct literal without the type of its value");
        };
        let fts = self.adt_fields(ty).and_then(|v| v.get(vi).cloned());
        let mut vals: Vec<Option<Operand>> = vec![None; field_names.len()];
        let mut held = Vec::new();
        for (k, &e) in exprs.iter().enumerate() {
            let name = icx.sym(icx.a(e).saturating_sub(2));
            let Some(fi) = field_names.iter().position(|&f| f == name) else {
                return self.fail(e, "unknown field");
            };
            let w = fts.as_ref().and_then(|f| f.get(fi).copied());
            let Some((v, _)) = self.operand_held(e, w, &exprs[k + 1..], &mut held) else { return E::Never };
            vals[fi] = Some(v);
        }
        self.release(&held);
        let mut ops = Vec::with_capacity(vals.len() + 1);
        if let Some(v) = vidx {
            ops.push(self.int(v as i128));
        }
        for v in vals {
            match v {
                Some(v) => ops.push(v),
                None => return self.fail_at(Some(tok), "missing field"),
            }
        }
        let op = if vidx.is_some() { Op::EnumMake } else { Op::Make };
        E::V(self.opn(op, ty, &ops), ty)
    }

    fn builtin_trait_op(&mut self, tok: u32, name: &str, ty: Ty, vs: &[Operand]) -> E {
        let Some((o, trap)) = trait_op(name) else { return self.fail_at(Some(tok), "op") };
        if vs.len() == 1 {
            return self.builtin_unop(tok, o, vs[0], ty);
        }
        let r = if trap { self.trapping(tok, o, Some(ty), vs) } else { Some(self.opn(o, ty, vs)) };
        match r {
            Some(r) => E::V(r, ty),
            None => E::Never,
        }
    }

    fn receiver_place(&mut self, recv: E, adj: Adjust, rk: Made) -> Option<Place> {
        let p = self.place_of(recv)?;
        let p = if adj.autoref.is_some() { self.own_temp(p, rk) } else { p };
        self.derefs(p, adj.derefs)
    }

    /// The receiver after typeck's adjustment; `rk`: its value in the drop schedule.
    fn receiver(&mut self, recv: E, adj: Adjust, want: Option<Ty>, rk: Made) -> Option<Operand> {
        let p = self.receiver_place(recv, adj, rk)?;
        match adj.autoref {
            Some(m) => {
                let w = match want {
                    Some(w) => w,
                    None => self.t_ref(m, p.ty),
                };
                let v = self.addr(&p, Some(w))?;
                Some(self.borrowed(v, w))
            }
            // a `&mut T` place given as the receiver is reborrowed (M6)
            None if self.g.borrows && matches!(self.kind(p.ty), TypeKind::Ref { mutable: true, .. }) => {
                let v = self.peek(&p)?;
                Some(self.borrowed(v, p.ty))
            }
            None => self.read(&p),
        }
    }

    fn method_call(&mut self, n: u32, recv: E, seg: u32, args: &[u32], last: bool, rk: Made) -> E {
        let _ = last;
        self.cur_tok = seg;
        match self.target(seg).cloned() {
            Some(Target::Method { method, args: ga, adjust }) => match self.resolve_method(&method, &ga) {
                Some(Resolved::Inst(k)) => {
                    let Some((ps, _)) = self.inst_sig(&k) else { return self.fail_at(Some(seg), "callee") };
                    let by_value = adjust.autoref.is_none();
                    let hold_recv = by_value && self.try_in(args);
                    let mut held = Vec::new();
                    let rv = if hold_recv
                        && adjust.derefs == 0
                        && let E::P(ref p) = recv
                        && let Some(l) = self.stmt_temp_owner(p)
                    {
                        let Some(rv) = self.peek(p) else { return E::Never };
                        held.push(l);
                        rv
                    } else {
                        let Some(rv) = self.receiver(recv, adjust, ps.first().copied(), rk) else {
                            return E::Never;
                        };
                        if hold_recv && let Some(&t) = ps.first() {
                            self.hold(rv, t, &mut held, rk);
                        }
                        rv
                    };
                    let Some(mut vs) = self.args_after(args, ps.get(1..).unwrap_or(&[]), held) else {
                        return E::Never;
                    };
                    vs.insert(0, rv);
                    self.call_inst(k, &vs, seg)
                }
                Some(Resolved::BuiltinOp(name)) => {
                    let ty = match method {
                        MethodRef::Bound { self_ty, .. } => self.sub(self_ty),
                        _ => return self.fail_at(Some(seg), "builtin op without self type"),
                    };
                    let Some(rv) = self.receiver(recv, adjust, None, rk) else { return E::Never };
                    let Some(mut vs) = self.args(args, &[ty]) else { return E::Never };
                    vs.insert(0, rv);
                    self.builtin_trait_op(seg, name, ty, &vs)
                }
                None => self.fail_at(Some(seg), "unresolved method"),
            },
            Some(Target::Builtin { name, adjust, ret, consts, .. }) => {
                let rt = self.sub(ret);
                self.builtin_method(n, recv, name, adjust, args, seg, (rt, &consts), rk)
            }
            _ => self.fail_at(Some(seg), "method call without a target"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn builtin_method(
        &mut self,
        n: u32,
        recv: E,
        name: &str,
        adj: Adjust,
        args: &[u32],
        seg: u32,
        (rt, consts): (Ty, &[u64]),
        rk: Made,
    ) -> E {
        let Some(p) = self.receiver_place(recv, adj, rk) else { return E::Never };
        if self.is_simd(p.ty) {
            return self.vec_method(rt, p, name, args, seg, consts);
        }
        match name {
            "align_to" => match &p.base {
                Base::Mem(v, _) | Base::ConstMem(v, _) if p.proj.is_empty() => {
                    let v = *v;
                    let st = self.t_ref(false, p.ty);
                    self.align_to(rt, v, st, seg)
                }
                _ => self.fail_at(Some(seg), "align_to of an unsized place"),
            },
            "len" => {
                let us = self.t_usize();
                match self.kind(p.ty) {
                    TypeKind::Array { len, .. } => E::V(self.int(len.value().unwrap_or(0) as i128), us),
                    TypeKind::Slice { .. } | TypeKind::Str => match &p.base {
                        Base::Mem(v, _) | Base::ConstMem(v, _) if p.proj.is_empty() => {
                            let v = *v;
                            E::V(self.op1(Op::SliceLen, us, v), us)
                        }
                        _ => self.fail_at(Some(seg), "len of an unsized place"),
                    },
                    _ => self.fail_at(Some(seg), "len"),
                }
            }
            "mul_wide" => {
                let t = p.ty;
                let Some(a) = self.read(&p) else { return E::Never };
                let Some(b) = self.val(args.first().copied().unwrap_or(n), Some(t)) else { return E::Never };
                let tt = self.tys.mk_tuple(vec![t, t]);
                E::V(self.op2(Op::MulWide, tt, a, b), tt)
            }
            "mul_hi" => {
                let t = p.ty;
                let Some(a) = self.read(&p) else { return E::Never };
                let Some(b) = self.val(args.first().copied().unwrap_or(n), Some(t)) else { return E::Never };
                let (signed, bits) = match self.kind(t) {
                    TypeKind::Int { signed, bits } => (signed, bits),
                    _ => return self.fail_at(Some(seg), "mul_hi"),
                };
                if bits.bits() >= 32 {
                    let tt = self.tys.mk_tuple(vec![t, t]);
                    let w = self.op2(Op::MulWide, tt, a, b);
                    let z = self.int(0);
                    return E::V(self.op2(Op::Get, t, w, z), t);
                }
                // the exact product in 32 bits, its bits above the operand width
                let wt = self.t_int(signed, crate::types::IntBits::B32);
                let (wa, wb) =
                    (self.op1(Op::Cast(CastKind::Exact), wt, a), self.op1(Op::Cast(CastKind::Exact), wt, b));
                let prod = self.op2(Op::MulWrap, wt, wa, wb);
                let k = self.int(i128::from(bits.bits()));
                let Some(hi) = self.trapping(seg, Op::Shr, Some(wt), &[prod, k]) else { return E::Never };
                E::V(self.op1(Op::Cast(CastKind::Wrap), t, hi), t)
            }
            "popcount" | "clz" | "ctz" => {
                let t = p.ty;
                let Some(a) = self.read(&p) else { return E::Never };
                let o = match name {
                    "popcount" => Op::Popcount,
                    "clz" => Op::Clz,
                    _ => Op::Ctz,
                };
                E::V(self.op1(o, t, a), t)
            }
            "read" => {
                let pt = p.ty;
                let Some(v) = self.read(&p) else { return E::Never };
                let Some((inner, _, _)) = self.pointee(pt) else { return self.fail_at(Some(seg), "read") };
                if self.is_unit(inner) {
                    return E::Unit;
                }
                let x = Operand::Value(self.f.b.load(FnCx::ir(inner), v));
                if self.g.borrows && !self.is_copy(inner) {
                    // the value moves out of the pointee
                    self.event(stave_ir::EventKind::Gone, v, pt);
                }
                E::V(x, rt)
            }
            "write" | "write_stream" => {
                let pt = p.ty;
                let Some(v) = self.read(&p) else { return E::Never };
                let inner = self.pointee(pt).map_or(TypeId::NONE, |x| x.0);
                let Some(x) = self.val(args.first().copied().unwrap_or(n), Some(inner)) else {
                    return E::Never;
                };
                if name == "write" {
                    self.f.b.store(v, x);
                } else {
                    self.f.b.inst(Op::StoreStream, None, &[v, x]);
                }
                E::Unit
            }
            "store_stream" => {
                // `x.store_stream(s, i)`: `s[i] = x` with a non-temporal hint
                let t = p.ty;
                let Some(x) = self.read(&p) else { return E::Never };
                let st = self.tys.intern(TypeKind::Slice { elem: t, align: 0 });
                let rs = self.t_ref(true, st);
                let us = self.t_usize();
                let (Some(&sn), Some(&inn)) = (args.first(), args.get(1)) else {
                    return self.fail_at(Some(seg), "store_stream operands");
                };
                let Some(s) = self.val(sn, Some(rs)) else { return E::Never };
                let Some(i) = self.val(inn, Some(us)) else { return E::Never };
                let len = self.op1(Op::SliceLen, us, s);
                self.trapping(seg, Op::BoundsCheck, None, &[i, len]);
                let ep = self.t_ref(true, t);
                let a = self.op2(Op::ElemAddr, ep, s, i);
                self.f.b.inst(Op::StoreStream, None, &[a, x]);
                E::Unit
            }
            "select" => {
                if !matches!(self.kind(p.ty), TypeKind::Bool) {
                    return self.vector_unsupported(Some(seg), "mask select");
                }
                let Some(c) = self.read(&p) else { return E::Never };
                let (Some(&an), Some(&bn)) = (args.first(), args.get(1)) else {
                    return self.fail_at(Some(seg), "select operands");
                };
                // both operands are evaluated, left to right, whatever `c` is
                let mut held = Vec::new();
                let Some((a, _)) = self.operand_held(an, Some(rt), &[bn], &mut held) else { return E::Never };
                let Some(b) = self.val(bn, Some(rt)) else { return E::Never };
                self.release(&held);
                if self.is_unit(rt) {
                    self.no_temp(Made::tok(seg));
                    return E::Unit;
                }
                let r = self.opn(Op::Select, rt, &[c, a, b]);
                if self.needs_drop(rt) {
                    // the operand not selected is a statement temporary, picked without a
                    // branch, named by the method's name (the picked value is the call's)
                    let u = self.opn(Op::Select, rt, &[c, b, a]);
                    let _ = self.slot_temp(u, rt, Made::tok(seg));
                } else {
                    self.no_temp(Made::tok(seg));
                }
                E::V(r, rt)
            }
            s if s.starts_with("prefetch_") => {
                let Some(h) = stave_ir::Prefetch::from_method(s) else { return self.fail_at(Some(seg), s) };
                let us = self.t_usize();
                // a pointer and an element index: `s.prefetch_*(i)` on a slice, `p.prefetch_*()`
                // on a raw pointer (index 0)
                let (ptr, pointee, i) = match (self.kind(p.ty), &p.base) {
                    (TypeKind::Ptr { inner, .. }, _) => {
                        let Some(v) = self.read(&p) else { return E::Never };
                        (v, inner, self.int(0))
                    }
                    (TypeKind::Slice { .. }, Base::Mem(v, _) | Base::ConstMem(v, _)) if p.proj.is_empty() => {
                        let (v, t) = (*v, p.ty);
                        let Some(i) = self.val(args.first().copied().unwrap_or(n), Some(us)) else {
                            return E::Never;
                        };
                        (v, t, i)
                    }
                    _ => return self.fail_at(Some(seg), "prefetch receiver"),
                };
                // a fat pointer prefetches from its data pointer
                let a = match self.kind(pointee) {
                    TypeKind::Slice { elem, .. } => {
                        let ep = self.t_ptr(false, elem);
                        self.op1(Op::SlicePtr, ep, ptr)
                    }
                    TypeKind::Str => {
                        let u8t = self.t_int(false, crate::types::IntBits::B8);
                        let ep = self.t_ptr(false, u8t);
                        self.op1(Op::SlicePtr, ep, ptr)
                    }
                    _ => ptr,
                };
                self.f.b.inst(Op::Prefetch(h), None, &[a, i]);
                E::Unit
            }
            _ => self.unsupported_at(Some(seg), format!("built-in method `{name}` is not supported yet")),
        }
    }

    // ---------- closures ----------

    fn closure(&mut self, n: u32) -> E {
        let Some(k) = self.closure_nodes.iter().position(|&c| c == n) else {
            return self.fail(n, "closure");
        };
        let ty = self.nty(n);
        match self.closure_value(n, k, ty) {
            Some(v) => E::V(v, ty),
            None => E::Never,
        }
    }

    // ---------- f-strings ----------

    fn fstring(&mut self, n: u32, tok: u32) -> E {
        let icx = self.icx;
        let text = icx.tok_text(tok);
        let base = icx.toks.get(tok as usize).map_or(0, |t| t.start);
        let Some(parts) = fmt_parts(text, base) else { return self.fail(n, "malformed f-string") };
        let (Some(new), Some(push)) = (self.g.lang.string_new, self.g.lang.string_push_str) else {
            return self.fail(n, "std.string.String not found");
        };
        let st = self.string_ty();
        let ts = self.new_slot(st);
        let tst = self.t_ref(true, st);
        self.event(stave_ir::EventKind::Begin, ts, tst);
        let e = self.call_inst(InstKey { decl: new, args: Vec::new() }, &[], tok);
        let Some(sv) = self.operand_of(e) else { return E::Never };
        self.f.b.store(ts, sv);
        for part in parts {
            match part {
                FmtPart::Lit(bytes) => {
                    if bytes.is_empty() {
                        continue;
                    }
                    let s = self.string(&bytes);
                    let e =
                        self.call_inst(InstKey { decl: push, args: Vec::new() }, &[ts, Operand::Str(s)], tok);
                    if matches!(e, E::Never) {
                        return E::Never;
                    }
                }
                FmtPart::Hole(segs) => {
                    if !self.fmt_hole(n, tok, &segs, ts, st) {
                        return E::Never;
                    }
                }
            }
        }
        // the string is a temporary of the statement until it is moved out
        let mt = self.t_ref(true, st);
        let l = self.new_temp(st, Home::Slot(ts), false, crate::drops::value_key(&icx, n));
        E::P(Place { base: Base::Mem(ts, mt), proj: Vec::new(), ty: st, root: Some(l), shared: false })
    }

    fn fmt_hole(&mut self, n: u32, tok: u32, segs: &[(u32, String)], ts: Operand, st: Ty) -> bool {
        let icx = self.icx;
        let Some((off0, s0)) = segs.first() else { return false };
        let mut k = 1;
        let mut e = if s0 == "self" {
            match icx.use_at_offset(n, *off0).map(|u| u.res).and_then(|r| self.local_of(r)) {
                Some(l) => E::P(self.local_place(l)),
                None => {
                    self.fail_at(Some(tok), "unresolved self in f-string");
                    return false;
                }
            }
        } else {
            let Some(u) = icx.use_at_offset(n, *off0) else {
                self.fail_at(Some(tok), "unresolved f-string hole");
                return false;
            };
            let mut res = u.res;
            while k < segs.len() {
                let is_module =
                    matches!(res, Res::Decl(d) if self.decl_kind(d) == Some(crate::decls::DeclKind::Module));
                match icx.use_at_offset(n, segs[k].0) {
                    Some(u2) if is_module => {
                        res = u2.res;
                        k += 1;
                    }
                    _ => break,
                }
            }
            match res {
                Res::Decl(d) if self.decl_kind(d) == Some(crate::decls::DeclKind::Const) => {
                    if self.g.sigs.konst(d).is_none_or(|c| c.value.is_none()) {
                        return false;
                    }
                    self.const_use(d, tok)
                }
                Res::Decl(d) if self.decl_kind(d) == Some(crate::decls::DeclKind::Static) => {
                    self.static_place(d, tok)
                }
                // a local, `self`, or a const generic param: the value a path naming it has
                Res::Local(_) | Res::SelfValue(_) | Res::Generic(_) => self.path_val(res, tok, n),
                _ => {
                    self.fail_at(Some(tok), "f-string hole is not a value");
                    return false;
                }
            }
        };
        // field steps (auto-deref through references)
        for (_, name) in &segs[k..] {
            let Some(p) = self.place_of(e) else { return false };
            let mut p = p;
            while let TypeKind::Ref { .. } = self.kind(p.ty) {
                let Some(v) = self.peek(&p) else { return false };
                let t = p.ty;
                let s = p.shared;
                p = self.deref_from(v, t, s);
            }
            let Some((fi, ft)) = self.hole_field(p.ty, name) else {
                self.fail_at(Some(tok), "f-string field");
                return false;
            };
            p.proj.push(Proj::Field(fi, ft));
            p.ty = ft;
            e = E::P(p);
        }
        // a pointer to the Display type (references peeled)
        let Some(p) = self.place_of(e) else { return false };
        let mut refs = 0;
        let mut d = p.ty;
        while let TypeKind::Ref { inner, .. } = self.kind(d) {
            d = inner;
            refs += 1;
        }
        let rd = self.t_ref(false, d);
        let ptr = if refs == 0 {
            let a = match &p.base {
                // a value without a home (a constant), or a scalar: a copy of it, borrowed
                Base::Val(..) => self.hole_copy(&p, d, rd),
                Base::Local(_) if self.display_by_copy(d) => self.hole_copy(&p, d, rd),
                // `fmt` takes `&self` on the place itself: the local has a slot
                // (`hole_in_place`), an SSA local here is an internal error in `addr`
                _ => self.addr(&p, Some(rd)),
            };
            let Some(a) = a else { return false };
            a
        } else {
            let Some(mut v) = self.peek(&p) else { return false };
            let mut t = p.ty;
            for _ in 1..refs {
                let Some((inner, _, _)) = self.pointee(t) else { return false };
                v = Operand::Value(self.f.b.load(FnCx::ir(inner), v));
                t = inner;
            }
            self.convert_ptr(v, t, rd)
        };
        let disp = self.g.sigs.lang.display;
        let w = self.g.world();
        let Some((imp, iargs)) =
            w.find_impl(&mut self.tys, d, &TraitRef { trait_decl: disp, args: Vec::new() }, &[])
        else {
            self.fail_at(Some(tok), "no Display impl for an f-string hole");
            return false;
        };
        let fmt_sym = self.g.prog.strings.lookup("fmt");
        let Some(m) = self.g.sigs.impl_def(imp).and_then(|i| {
            i.methods.iter().copied().find(|&m| self.g.prog.decl(m).is_some_and(|x| Some(x.name) == fmt_sym))
        }) else {
            return false;
        };
        let mut args = iargs;
        args.push(GArg::Type(st));
        let e = self.call_inst(InstKey { decl: m, args }, &[ptr, ts], tok);
        !matches!(e, E::Never)
    }

    /// A pointer `rd` to a copy of the value of `p` (type `d`).
    fn hole_copy(&mut self, p: &Place, d: Ty, rd: Ty) -> Option<Operand> {
        let v = self.read(p)?;
        let (s, mt) = self.spill(v, d);
        Some(self.convert_ptr(s, mt, rd))
    }

    /// The index and type of the struct field `name` of `t` (an f-string field step).
    fn hole_field(&mut self, t: Ty, name: &str) -> Option<(u32, Ty)> {
        let TypeKind::Adt { def, .. } = self.kind(t) else { return None };
        let sym = self.g.prog.strings.lookup(name);
        let fi = self
            .g
            .sigs
            .adt(def)
            .and_then(|a| a.variants.first())
            .and_then(|v| v.fields.iter().position(|f| Some(f.name) == sym))?;
        let ft = self.adt_fields(t).and_then(|v| v.first().and_then(|f| f.get(fi).copied()))?;
        Some((fi as u32, ft))
    }

    /// Whether `fmt` on a pointer to a copy of a `t` behaves as on a pointer to the value: a
    /// scalar or another `Frozen` type, whose bytes a `&self` method cannot write.
    pub(crate) fn display_by_copy(&mut self, t: Ty) -> bool {
        let scalar = matches!(
            self.kind(t),
            TypeKind::Int { .. } | TypeKind::Float(_) | TypeKind::Bool | TypeKind::Char
        );
        if scalar {
            return true;
        }
        if self.g.sigs.lang.frozen.is_none() {
            return false;
        }
        let w = self.g.world();
        w.derived_witness(&mut self.tys, t, &[], crate::traits::Derived::Frozen).is_none()
    }

    /// Whether the f-string hole `{root.fields..}` on a local of type `root` takes the address of
    /// the local's own bytes (`fmt_hole`), so that the local needs a slot: not when a step
    /// reaches a reference (the hole formats the pointee) or the value is formatted from a copy
    /// ([`FnCx::display_by_copy`]). A step that does not resolve answers yes.
    pub(crate) fn hole_in_place(&mut self, root: Ty, fields: &[&str]) -> bool {
        let mut t = root;
        for name in fields {
            if matches!(self.kind(t), TypeKind::Ref { .. }) {
                return false;
            }
            let Some((_, ft)) = self.hole_field(t, name) else { return true };
            t = ft;
        }
        !matches!(self.kind(t), TypeKind::Ref { .. }) && !self.display_by_copy(t)
    }

    /// The locals the f-string `FmtLit` token `tok` (Primary `n`) formats in place
    /// ([`FnCx::hole_in_place`]).
    pub(crate) fn hole_roots(&mut self, n: u32, tok: u32, out: &mut Vec<usize>) {
        let icx = self.icx;
        let text = icx.tok_text(tok);
        let base = icx.toks.get(tok as usize).map_or(0, |t| t.start);
        for h in crate::scan::fmt_holes(text, base) {
            let Some(&(off, _)) = h.segs.first() else { continue };
            let Some(l) = icx.use_at_offset(n, off).and_then(|u| self.local_of(u.res)) else { continue };
            let fields: Vec<&str> = h.segs[1..].iter().map(|s| s.1).collect();
            let t = self.locals[l].ty;
            if self.hole_in_place(t, &fields) {
                out.push(l);
            }
        }
    }

    // ---------- types ----------

    /// Lowers a `Type` node of the current item (substituted).
    pub fn lower_type(&mut self, tn: u32) -> Ty {
        let env =
            crate::sigs::TyEnv { icx: self.icx, n_parent: self.cur_n_parent, self_ty: self.raw_self_ty };
        let mut h = TyHost { tys: &mut self.tys, prog: self.g.prog, sigs: self.g.sigs };
        let t = crate::sigs::lower_type(&mut h, &env, tn, false);
        self.sub(t)
    }

    fn cur_generic_const_ty(&mut self, idx: u32) -> Ty {
        let d = self.tb().decl;
        match self.g.sigs.fn_sig(d).and_then(|s| s.generics.get(idx as usize)) {
            Some(g) => g.const_ty,
            None => self.t_usize(),
        }
    }
}

/// Type lowering host for cast types (the signature-phase lowering over the body's overlay).
pub(crate) struct TyHost<'x, 'a> {
    pub(crate) tys: &'x mut crate::types::Overlay<'a>,
    pub(crate) prog: &'a crate::Program,
    pub(crate) sigs: &'a crate::sigs::Sigs,
}

impl Interner for TyHost<'_, '_> {
    fn kind(&self, t: TypeId) -> &TypeKind {
        self.tys.kind(t)
    }
    fn intern(&mut self, k: TypeKind) -> TypeId {
        self.tys.intern(k)
    }
    fn refusals(&self) -> u32 {
        self.tys.refusals()
    }
    fn claimed_mut(&mut self) -> &mut u32 {
        self.tys.claimed_mut()
    }
    fn fixed_ty(&self, f: TypeId) -> TypeId {
        self.tys.fixed_ty(f)
    }
    fn stored(&self, t: TypeId) -> Option<crate::types::Stored> {
        self.tys.stored(t)
    }
}

impl crate::sigs::LowerHost for TyHost<'_, '_> {
    fn prog(&self) -> &crate::Program {
        self.prog
    }
    fn sigs_generics_len(&mut self, d: crate::ids::DeclId) -> Option<Vec<Option<TypeId>>> {
        Some(self.sigs.generics(d).iter().map(|g| g.is_const.then_some(g.const_ty)).collect())
    }
    fn adt_generics(&mut self, d: crate::ids::DeclId) -> Vec<crate::sigs::GenericParam> {
        self.sigs.generics(d).to_vec()
    }
    fn alias_target(&mut self, d: crate::ids::DeclId) -> Option<(Vec<crate::sigs::GenericParam>, TypeId)> {
        match self.sigs.get(d) {
            crate::sigs::DeclSig::Alias(a) => Some((a.generics.clone(), a.target)),
            _ => None,
        }
    }
    fn const_u64(&mut self, env: &crate::sigs::TyEnv<'_>, n: u32, ty: TypeId) -> ConstArg {
        crate::consteval::eval_u64(self, env, n, ty)
    }
    fn report(&mut self, _d: Option<stave_diag::Diagnostic>) {}
    fn const_param_ty(&self, _idx: u32) -> Option<TypeId> {
        None
    }
}

impl crate::consteval::CEnv for TyHost<'_, '_> {
    fn const_value(&mut self, d: crate::ids::DeclId) -> Option<(TypeId, crate::consteval::Val)> {
        match self.sigs.get(d) {
            crate::sigs::DeclSig::Const(c) => Some((c.ty, c.value.clone()?)),
            _ => None,
        }
    }
    fn adt_def(&mut self, d: crate::ids::DeclId) -> Option<crate::sigs::AdtDef> {
        self.sigs.adt(d).cloned()
    }
    fn layout(&mut self, t: TypeId) -> Result<(u64, u64), crate::traits::NoLayout> {
        crate::traits::type_bytes(&mut crate::traits::WithSigs { cx: self.tys, sigs: self.sigs }, t)
    }
    fn lang(&self) -> &crate::sigs::LangItems {
        &self.sigs.lang
    }
    fn fn_types(&mut self, d: crate::ids::DeclId) -> Option<(Vec<TypeId>, TypeId)> {
        self.sigs.fn_sig(d).map(|f| (f.params.clone(), f.ret))
    }
    // The checker lowered the same type first and stopped on the same internal error.
    fn internal(&mut self, _msg: String) {}
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    use rustc_hash::FxHashMap;
    use stave_ir::interp::{Config as IConfig, Interp, Outcome, Val};
    use stave_ir::{BufferHost, Module, Op, SyscallAbi, TypeKey};
    use stave_syntax::{NodeKind, Term};

    use crate::drops::{Head, Made, Owner, Point, Row, Runs, Schedule, Schedules, value_key};
    use crate::ids::DeclId;
    use crate::itemcx::{Brackets, ItemCx};
    use crate::lower_fn::FnCx;
    use crate::mono::InstKey;
    use crate::temps::StmtEnds;
    use crate::{Coercion, Config, Fs, Mode, Program, Taken, TypeKind, Typeck};

    fn load_checked(src: &str) -> (Program, Typeck) {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut m = BTreeMap::new();
        m.insert(PathBuf::from("/m/stave.toml"), b"name = \"m\"\nkind = \"bin\"\n".to_vec());
        m.insert(PathBuf::from("/m/src/main.stv"), src.as_bytes().to_vec());
        for e in std::fs::read_dir(repo.join("std")).unwrap() {
            let e = e.unwrap().path();
            if e.extension().is_some_and(|x| x == "stv") {
                m.insert(PathBuf::from("/std").join(e.file_name().unwrap()), std::fs::read(&e).unwrap());
            }
        }
        for sub in ["", "x86_64", "aarch64"] {
            for e in std::fs::read_dir(repo.join("runtime").join(sub)).unwrap() {
                let e = e.unwrap().path();
                if e.is_file() {
                    let rel = if sub.is_empty() {
                        PathBuf::from(e.file_name().unwrap())
                    } else {
                        Path::new(sub).join(e.file_name().unwrap())
                    };
                    m.insert(PathBuf::from("/runtime").join(rel), std::fs::read(&e).unwrap());
                }
            }
        }
        let mut c = Config::new("/m").with_shipped("/std", "/runtime");
        c.fs = Fs::Mem(m);
        c.target = stave_target::Triple::parse("x86_64-linux").ok();
        let p = Program::load(&c);
        let tc = crate::check(&p);
        let errs: Vec<_> = tc
            .all_diagnostics(&p)
            .into_iter()
            .filter(|d| d.severity() != stave_diag::Severity::Warning)
            .collect();
        assert!(
            errs.is_empty(),
            "diagnostics:\n{}",
            stave_diag::emit_human(&errs, &p.source_map).unwrap_or_default()
        );
        (p, tc)
    }

    fn lower_prog(
        src: &str,
        mode: Mode,
        borrows: bool,
        drops: Option<&Schedules>,
    ) -> (Program, Typeck, Module) {
        let (p, tc) = load_checked(src);
        let (res, _) = crate::lower_mapped(&p, &tc, mode, borrows, drops);
        let (m, _) = res.unwrap_or_else(|es| {
            let msgs: Vec<_> = es.iter().map(ToString::to_string).collect();
            panic!("lowering failed:\n{}", msgs.join("\n"));
        });
        if !borrows {
            stave_ir::verify_module(&m).unwrap_or_else(|es| {
                let msgs: Vec<_> = es.iter().map(ToString::to_string).collect();
                panic!("IR verification failed:\n{}", msgs.join("\n"));
            });
        }
        (p, tc, m)
    }

    fn run_entry(m: &mut Module, path: &str) -> (i32, String, String) {
        let stub = crate::lower::interp_main_stub(m, path).expect("entry stub");
        let entry = m.find_func("runtime.start.entry").expect("runtime.start.entry");
        let mut host = BufferHost::new(SyscallAbi::X86_64);
        host.values.insert(stave_ir::intrinsics::Kind::MainAddr, stave_ir::fn_word(stub));
        host.values.insert(stave_ir::intrinsics::Kind::SignalHandlerAddr, 0);
        let cfg = IConfig { max_steps: 20_000_000, max_depth: 2000, ..IConfig::default() };
        let m_ref: &Module = m;
        let mut it = Interp::new(m_ref, host, cfg).expect("interp");
        let st_bytes_len = crate::lower::site_table_bytes(m_ref, 0).len().max(8) as u64;
        let st = it.mem.alloc(st_bytes_len, 8).expect("site table");
        let st_bytes = crate::lower::site_table_bytes(m_ref, st);
        it.mem.write(st, &st_bytes).expect("site table write");
        let pc = it.mem.alloc(8, 8).expect("pc table");
        it.host.values.insert(stave_ir::intrinsics::Kind::SiteTable, st);
        it.host.values.insert(stave_ir::intrinsics::Kind::PcTable, pc);
        let sp = it.process_stack(&[b"prog"], &[]).expect("stack");
        let out = it.run(entry, vec![Val::S(sp)]).expect("run");
        let code = match out {
            Outcome::Exit(c) => c,
            other => panic!("unexpected outcome: {other:?}"),
        };
        let h = it.into_host();
        (
            code,
            String::from_utf8_lossy(&h.stdout).into_owned(),
            String::from_utf8_lossy(&h.stderr).into_owned(),
        )
    }

    fn decl_by_path(p: &Program, path: &str) -> DeclId {
        (0..p.decls.len())
            .map(|i| DeclId(i as u32))
            .find(|&d| p.decl_path(d) == path)
            .unwrap_or_else(|| panic!("missing decl {path}"))
    }

    #[test]
    fn fstring_before_try_lowers_and_runs_without_duplicate_temp_or_leak() {
        let src = r#"
import std.string;

struct Boxed {
    s: string.String,
    n: usize,
}

trait TakeWith {
    fn take_with(self, extra: usize) -> usize;
}

impl TakeWith for string.String {
    fn take_with(self, extra: usize) -> usize {
        return self.as_str().len() + extra;
    }
}

fn may(ok: bool, v: usize) -> Result<usize, i32> {
    if !ok {
        return Result.Err(7);
    }
    return Result.Ok(v);
}

fn may_str(ok: bool) -> Result<string.String, i32> {
    if !ok {
        return Result.Err(9);
    }
    return Result.Ok(f"right");
}

fn take_string(s: string.String, n: usize) -> usize {
    return s.as_str().len() + n;
}

fn take_str(s: &str, n: usize) -> usize {
    return s.len() + n;
}

fn via_tuple(ok: bool) -> Result<usize, i32> {
    let k: usize = 1;
    let p = (f"ab{k}", may(ok, 10)?);
    return Result.Ok(p.0.as_str().len() + p.1);
}

fn via_array(ok: bool) -> Result<usize, i32> {
    let a = [f"cd", if ok then f"efg" else may_str(ok)?];
    return Result.Ok(a[0].as_str().len() + a[1].as_str().len());
}

fn via_call_owned(ok: bool) -> Result<usize, i32> {
    let k: usize = 2;
    return Result.Ok(take_string(f"owned{k}", may(ok, 3)?));
}

fn via_call_fmt_to_str(ok: bool) -> Result<usize, i32> {
    let k: usize = 2;
    return Result.Ok(take_str(f"borrowed{k}", may(ok, 4)?));
}

fn via_struct(ok: bool) -> Result<usize, i32> {
    let b = Boxed.{ s: f"box", n: may(ok, 5)? };
    return Result.Ok(b.s.as_str().len() + b.n);
}

fn via_select(pick_first: bool, ok: bool) -> Result<usize, i32> {
    let s = pick_first.select(f"left", may_str(ok)?);
    return Result.Ok(s.as_str().len());
}

fn via_method(ok: bool) -> Result<usize, i32> {
    return Result.Ok(f"recv".take_with(may(ok, 6)?));
}

fn via_paren_method(ok: bool) -> Result<usize, i32> {
    return Result.Ok((f"paren").take_with(may(ok, 7)?));
}

fn is_err(r: Result<usize, i32>, want: i32) -> bool {
    return match r {
        Result.Err(e) => e == want,
        Result.Ok(_) => false,
    };
}

fn main() -> i32 {
    let ok = via_tuple(true).unwrap() == 13
        && via_array(true).unwrap() == 5
        && via_call_owned(true).unwrap() == 9
        && via_call_fmt_to_str(true).unwrap() == 13
        && via_struct(true).unwrap() == 8
        && via_select(true, true).unwrap() == 4
        && via_select(false, true).unwrap() == 5
        && via_method(true).unwrap() == 10
        && via_paren_method(true).unwrap() == 12;
    let err_ok = is_err(via_tuple(false), 7)
        && is_err(via_array(false), 9)
        && is_err(via_call_owned(false), 7)
        && is_err(via_call_fmt_to_str(false), 7)
        && is_err(via_struct(false), 7)
        && is_err(via_select(true, false), 9)
        && is_err(via_method(false), 7)
        && is_err(via_paren_method(false), 7);
    if ok && err_ok {
        return 0;
    }
    return 1;
}
"#;
        let (_, _, mut m) = lower_prog(src, Mode::Debug, false, None);
        for name in [
            "main.via_tuple",
            "main.via_array",
            "main.via_call_owned",
            "main.via_call_fmt_to_str",
            "main.via_struct",
            "main.via_select",
            "main.via_method",
            "main.via_paren_method",
        ] {
            let fid = m.find_func(name).unwrap_or_else(|| panic!("missing {name}"));
            let f = m.func(fid).unwrap();
            let b = f.body.as_ref().unwrap();
            let has_drop = b.insts.op.iter().enumerate().any(|(i, op)| {
                *op == Op::Call
                    && matches!(b.args(i as u32).first().copied(), Some(stave_ir::Operand::Func(d))
                        if m.func(d).is_some_and(|df| df.path == "drop_glue" || df.path.ends_with(".drop")))
            });
            assert!(has_drop, "{name} must drop its f-string temporary on early `?` exit");
        }
        let (code, _, stderr) = run_entry(&mut m, "main.main");
        assert_eq!(code, 0, "stderr: {stderr}");
    }

    #[test]
    fn rvalue_array_len_owns_temp_and_satisfies_drop_schedule() {
        let src = r#"
import std.atomic;

static DROPS: atomic.U64 = atomic.U64.new(0);

struct Guard { n: usize }

impl Drop for Guard {
    fn drop(&mut self) {
        let _ = DROPS.fetch_add(1);
    }
}

fn arr_len<T>(x: T) -> usize {
    let n = [x].len();
    return n;
}

fn main() -> i32 {
    let a = [Guard.{ n: 3 }].len();
    let b = arr_len::<Guard>(Guard.{ n: 4 });
    let c = arr_len::<u32>(9);
    if a == 1 && b == 1 && c == 1 && DROPS.load() == 2 {
        return 0;
    }
    return 1;
}
"#;
        let (p, tc) = load_checked(src);
        let decl = decl_by_path(&p, "main.arr_len");
        let tb = tc.body(decl).expect("arr_len body");
        let it = p.item(tb.item).expect("item");
        let file = p.file(it.file).expect("file");
        let info = &file.parsed.items[it.index as usize];
        let br = Brackets::new(&file.parsed.tokens, info.start, info.end);
        let icx = ItemCx::new(&p, tb.item, &br).expect("icx");
        let arr_node = (tb.lo..=tb.node)
            .find(|&n| icx.kind(n) == Some(NodeKind::Primary) && icx.is(icx.a(n), Term::LBracket))
            .expect("array node");
        let ends = StmtEnds::new(&icx, tb.node, tb.lo, None);
        let stmt = ends.of(arr_node);
        let owner = Owner::Temp(stmt, value_key(&icx, arr_node));
        let mut sched = Schedule::default();
        sched.add(Row { point: Point::End, owner, head: Head::Array });
        sched.require(Point::End, owner);
        sched.set_runs(Point::End, owner, Runs::Flag, owner);
        sched.seal();
        let mut schedules: Schedules = FxHashMap::default();
        schedules.insert(decl, sched);

        let (_, _, mut m) = lower_prog(src, Mode::Debug, false, Some(&schedules));
        let (code, _, stderr) = run_entry(&mut m, "main.main");
        assert_eq!(code, 0, "stderr: {stderr}");
    }

    #[test]
    fn builtin_op_method_step_uses_receiver_self_ty() {
        let src = r#"
trait Tag {
    fn tag(self) -> u64;
}

impl Tag for i32 {
    fn tag(self) -> u64 {
        return (self as% u64) + 100;
    }
}

fn add_then_tag<T: Add + Tag + Copy>(a: T, b: T) -> u64 {
    return a.add(b).tag();
}

fn add_chain<T: Add + Tag + Copy>(a: T, b: T, c: T) -> u64 {
    return a.add(b).add(c).tag();
}

fn main() -> i32 {
    let t = add_then_tag::<i32>(10, 20);
    let c = add_chain::<i32>(1, 2, 3);
    if t == 130 && c == 106 {
        return 0;
    }
    return 1;
}
"#;
        let (_, _, mut m) = lower_prog(src, Mode::Debug, false, None);
        let (code, _, stderr) = run_entry(&mut m, "main.main");
        assert_eq!(code, 0, "stderr: {stderr}");
    }

    #[test]
    fn bool_select_at_unit_decides_its_temp_for_schedule() {
        let src = r#"
struct Dummy { v: i32 }

fn pick<T>(c: bool, a: T, b: T) -> T {
    return c.select(a, b);
}

fn main() -> i32 {
    let u = pick::<()>(true, (), ());
    let d = pick::<Dummy>(false, Dummy.{ v: 1 }, Dummy.{ v: 2 });
    let _ = u;
    if d.v == 2 {
        return 0;
    }
    return 1;
}
"#;
        let (p, tc) = load_checked(src);
        let decl = decl_by_path(&p, "main.pick");
        let tb = tc.body(decl).expect("pick body");
        let it = p.item(tb.item).expect("item");
        let file = p.file(it.file).expect("file");
        let info = &file.parsed.items[it.index as usize];
        let br = Brackets::new(&file.parsed.tokens, info.start, info.end);
        let icx = ItemCx::new(&p, tb.item, &br).expect("icx");
        let select_node = (tb.lo..=tb.node)
            .find(|&n| {
                icx.kind(n) == Some(NodeKind::Postfix)
                    && (icx.a(n)..=icx.end_tok(n)).any(|t| icx.tok_str(t) == "select")
            })
            .expect("select node");
        let seg = (icx.a(select_node)..=icx.end_tok(select_node))
            .find(|&t| icx.tok_str(t) == "select")
            .expect("select token");
        let ends = StmtEnds::new(&icx, tb.node, tb.lo, None);
        let stmt = ends.of(select_node);
        let owner = Owner::Temp(stmt, Made::tok(seg));
        let mut sched = Schedule::default();
        sched.add(Row { point: Point::End, owner, head: Head::Any });
        sched.require(Point::End, owner);
        sched.set_runs(Point::End, owner, Runs::Flag, owner);
        sched.seal();
        let mut schedules: Schedules = FxHashMap::default();
        schedules.insert(decl, sched);

        let (_, _, _) = lower_prog(src, Mode::Debug, false, Some(&schedules));
        let (_, _, mut m) = lower_prog(src, Mode::Debug, false, None);
        let (code, _, stderr) = run_entry(&mut m, "main.main");
        assert_eq!(code, 0, "stderr: {stderr}");
    }

    #[test]
    fn shared_slice_coercion_marks_borrow_shared_for_paren_and_wild_lets() {
        let src = r#"
fn array_forms(a: &mut [u32; 4]) -> u32 {
    let (s1): &[u32] = a;
    let _: &[u32] = a;
    return s1[0];
}

fn unalign_forms(al: &mut [u32 align 16]) -> u32 {
    let (s2): &[u32] = al;
    let _: &[u32] = al;
    return s2[0];
}

fn main() -> i32 {
    let mut arr: [u32; 4] = [3, 4, 5, 6];
    let r = array_forms(&mut arr);
    if r == 3 {
        return 0;
    }
    return 1;
}
"#;
        let (_, _, m_borrows) = lower_prog(src, Mode::Debug, true, None);
        for fname in ["main.array_forms", "main.unalign_forms"] {
            let fid = m_borrows.find_func(fname).unwrap_or_else(|| panic!("missing {fname}"));
            let body = m_borrows.func(fid).unwrap().body.as_ref().unwrap();
            assert!(!body.borrows.is_empty(), "{fname}: expected borrow marks for shared coercions");
            for bm in &body.borrows {
                assert!(
                    !bm.mutable,
                    "{fname} coerced `&mut` to `&[u32]`, must emit shared borrow mark: {bm:?}"
                );
                let ty = body.values[bm.value.index()].ty;
                assert!(
                    !matches!(m_borrows.types.key(ty), Some(TypeKey::Ref { mutable: true, .. })),
                    "{fname}: expected immutable slice ref type, got {:?}",
                    m_borrows.types.key(ty)
                );
            }
        }

        let (_, _, mut m) = lower_prog(src, Mode::Debug, false, None);
        let (code, _, stderr) = run_entry(&mut m, "main.main");
        assert_eq!(code, 0, "stderr: {stderr}");
    }

    #[test]
    fn slice_coerce_target_without_want_demotes_shared_mut_ref() {
        let src = r#"
fn coerce_shared(a: &mut [u32; 4], al: &mut [u32 align 16]) -> usize {
    let s1: &[u32] = a;
    let s2: &[u32] = al;
    return s1.len() + s2.len();
}

fn main() -> i32 {
    return 0;
}
"#;
        let (p, tc) = load_checked(src);
        let decl = decl_by_path(&p, "main.coerce_shared");
        let tb = tc.body(decl).expect("body");
        let brackets: Vec<Brackets> = p
            .items
            .iter()
            .map(|it| match p.file(it.file) {
                Some(f) => {
                    let info = &f.parsed.items[it.index as usize];
                    Brackets::new(&f.parsed.tokens, info.start, info.end)
                }
                None => Brackets::new(&[], 0, 0),
            })
            .collect();
        let lang = crate::mono::LangFns::find(&p);
        let statics = FxHashMap::default();
        let builtin_pkg: Vec<bool> =
            p.packages.iter().map(|pk| pk.kind == crate::package::PackageKind::Builtin).collect();
        let inherited = FxHashMap::default();
        let taken = FxHashMap::default();
        let g = crate::lower_fn::G {
            prog: &p,
            tc: &tc,
            sigs: &tc.sigs,
            table: &tc.types,
            brackets: &brackets,
            lang: &lang,
            statics: &statics,
            builtin_pkg: &builtin_pkg,
            opt_none: 0,
            opt_some: 1,
            res_ok: 0,
            res_err: 1,
            any_requires: false,
            borrows: true,
            inherited: &inherited,
            taken: &taken,
            link_dyn: false,
            drops: None,
        };
        let icx = ItemCx::new(&p, tb.item, &brackets[tb.item.idx()]).expect("icx");
        let mut cx = FnCx::new(&g, icx, "main.coerce_shared".into());
        cx.has_body = true;
        cx.tb = Some(tb);
        cx.user = true;
        cx.setup(p.decl(decl).unwrap().node);
        let (ps, ret) = cx.inst_sig(&InstKey { decl, args: Vec::new() }).expect("sig");
        cx.fresh_env(&ps, ret);
        cx.make_slots(None);
        cx.make_flags(None);
        cx.push_scope();
        cx.bind_params(icx.child(p.decl(decl).unwrap().node, NodeKind::Params));

        let u32_ty = crate::types::ids::U32;
        let shared_from_mut = cx.slice_coerce_target(None, u32_ty, true, Taken::Shared);
        assert!(
            matches!(cx.kind(shared_from_mut), TypeKind::Ref { mutable: false, .. }),
            "Taken::Shared with want=None must produce shared &[T], got {:?}",
            cx.kind(shared_from_mut)
        );
        let kept_mut = cx.slice_coerce_target(None, u32_ty, true, Taken::Mut);
        assert!(
            matches!(cx.kind(kept_mut), TypeKind::Ref { mutable: true, .. }),
            "Taken::Mut with want=None must keep &mut [T], got {:?}",
            cx.kind(kept_mut)
        );

        let coerced_nodes: Vec<u32> = tb
            .coercions
            .iter()
            .filter_map(|&(n, ref c)| {
                matches!(c, Coercion::ArrayToSlice(Taken::Shared) | Coercion::Unalign(Taken::Shared))
                    .then_some(n)
            })
            .collect();
        assert_eq!(coerced_nodes.len(), 2, "expected both ArrayToSlice and Unalign shared coercions");
        for n in coerced_nodes {
            let e = cx.expr(n, None);
            let et = cx.e_ty(&e);
            assert!(
                matches!(cx.kind(et), TypeKind::Ref { mutable: false, .. }),
                "expr({n}, None) must coerce to shared &[u32], got {:?}",
                cx.kind(et)
            );
        }
    }
}

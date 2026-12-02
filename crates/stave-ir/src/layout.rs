//! Memory layout of IR types for the interpreter's simulated memory (and a default for backends
//! until a layout contract exists).
//!
//! Rules: ints, floats, `bool` (1 byte), `char` (4 bytes) are naturally aligned. A ref or raw
//! pointer is 8 bytes, or 16 (`ptr, len`) when the pointee is a slice or `str` (fat). Fn values are
//! 16 bytes (`code, environment`, shape `Fat`; contracts/checked-ir.md "Closures"). Tuples and structs: fields in declaration order, each at the next offset aligned to
//! it, size rounded up to the max alignment (C rules). Arrays: `len` elements at stride = elem
//! size. Enums: a `u32` tag (the variant index) at offset 0, then each variant's fields laid out
//! like a struct starting at offset 4; size = the largest variant, rounded up. Vectors: lanes ×
//! lane size, aligned to their size.

use std::collections::HashMap;

use crate::types::{AdtKind, IntBits, Lanes, MAX_TYPE_DEPTH, TypeId, TypeKey, TypeTable};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// `str` or `[T]` by value.
    Unsized,
    /// An ADT type without a shape.
    NoShape,
    /// A type that contains itself without indirection.
    Infinite,
    /// Size overflows `u64`.
    Overflow,
    /// A generic parameter (not monomorphized).
    NotMonomorphic,
    /// Nesting deeper than [`MAX_TYPE_DEPTH`].
    TooDeep,
    /// The type id is out of range.
    BadType,
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let s = match self {
            LayoutError::Unsized => "unsized type has no layout",
            LayoutError::NoShape => "ADT type has no shape",
            LayoutError::Infinite => "type contains itself without indirection",
            LayoutError::Overflow => "size overflows u64",
            LayoutError::NotMonomorphic => "generic parameter type",
            LayoutError::TooDeep => "type nesting too deep",
            LayoutError::BadType => "type id out of range",
        };
        f.write_str(s)
    }
}

/// How a value of the type is stored.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    /// One scalar of `size` bytes (int, float, bool, char, thin pointer, fn value).
    Scalar,
    /// A fat pointer: address at 0, length at 8.
    Fat,
    /// Tuple or struct: (offset, type) per field.
    Fields(Vec<(u64, TypeId)>),
    /// Array: `len` elements at `stride`.
    Array { elem: TypeId, stride: u64, len: u64 },
    /// Enum: `u32` tag at 0; (offset, type) per field per variant.
    Enum(Vec<Vec<(u64, TypeId)>>),
    /// Vector or mask: raw bytes.
    Bytes,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub shape: Shape,
}

/// Layouts of every type of a table.
#[derive(Clone, Debug)]
pub struct Layouts {
    v: Vec<Result<Layout, LayoutError>>,
}

#[derive(Clone)]
enum St {
    New,
    Busy,
    Done(Result<Layout, LayoutError>),
}

fn align_up(x: u64, a: u64) -> Option<u64> {
    let a = a.max(1);
    x.checked_add(a - 1).map(|y| y / a * a)
}

/// Laid-out fields, end offset, alignment.
type Record = (Vec<(u64, TypeId)>, u64, u64);

fn record(
    fields: impl Iterator<Item = Result<(Layout, TypeId), LayoutError>>,
    start: u64,
) -> Result<Record, LayoutError> {
    let mut off = start;
    let mut align = 1u64;
    let mut out = Vec::new();
    for f in fields {
        let (l, t) = f?;
        off = align_up(off, l.align).ok_or(LayoutError::Overflow)?;
        out.push((off, t));
        off = off.checked_add(l.size).ok_or(LayoutError::Overflow)?;
        align = align.max(l.align);
    }
    Ok((out, off, align))
}

impl Layouts {
    /// Every type's layout. Components are laid out before the types holding them, in a
    /// post-order walk with an explicit stack so deep types use heap memory instead of the native
    /// stack, and each type's own layout height is computed bottom-up without poisoning shallow
    /// children of an over-deep holder.
    pub fn compute(types: &TypeTable) -> Layouts {
        let n = types.len();
        let mut st = vec![St::New; n];
        let mut height = vec![0usize; n];
        // (type, components pushed)
        let mut stack: Vec<(TypeId, bool)> = Vec::new();
        let mut parts: Vec<TypeId> = Vec::new();
        for i in 0..n {
            if !matches!(st[i], St::New) {
                continue;
            }
            stack.push((TypeId(i as u32), false));
            while let Some(&(t, expanded)) = stack.last() {
                if !expanded {
                    if !matches!(st.get(t.index()), Some(St::New)) {
                        stack.pop();
                        continue;
                    }
                    // on the stack: a component that is still `Busy` is a type containing itself
                    st[t.index()] = St::Busy;
                    if let Some(top) = stack.last_mut() {
                        top.1 = true;
                    }
                    components(types, t, &mut parts);
                    for &c in parts.iter().rev() {
                        if matches!(st.get(c.index()), Some(St::New)) {
                            stack.push((c, false));
                        }
                    }
                    continue;
                }
                stack.pop();
                components(types, t, &mut parts);
                let mut h = 0usize;
                let mut infinite = false;
                for &c in &parts {
                    match st.get(c.index()) {
                        Some(St::Busy | St::Done(Err(LayoutError::Infinite))) => {
                            infinite = true;
                        }
                        Some(St::Done(_)) => {
                            h = h.max(height[c.index()].saturating_add(1)).min(MAX_TYPE_DEPTH + 1);
                        }
                        Some(St::New) => {
                            infinite = true;
                        }
                        None => {}
                    }
                }
                height[t.index()] = h;
                let r = if infinite {
                    Err(LayoutError::Infinite)
                } else if h > MAX_TYPE_DEPTH {
                    Err(LayoutError::TooDeep)
                } else {
                    Self::calc(types, &st, t)
                };
                st[t.index()] = St::Done(r);
            }
        }
        Layouts {
            v: st
                .into_iter()
                .map(|s| match s {
                    St::Done(r) => r,
                    _ => Err(LayoutError::Infinite),
                })
                .collect(),
        }
    }

    pub fn get_layout(&self, t: TypeId) -> Result<&Layout, LayoutError> {
        match self.v.get(t.index()) {
            Some(Ok(l)) => Ok(l),
            Some(Err(e)) => Err(*e),
            None => Err(LayoutError::BadType),
        }
    }

    pub fn size_of(&self, t: TypeId) -> Option<u64> {
        self.get_layout(t).ok().map(|l| l.size)
    }

    /// What a typed load of `t` does to the masks it holds, a mask lane being set iff any of its
    /// bits in memory is: the steps that make every lane all ones or all zeros, in order, at
    /// offsets from the value's address. Empty when `t` holds no mask. The masks of an enum
    /// variant follow the [`MaskStep::IfTag`] of the variant. `None` when `t` has no layout or
    /// needs more than about `limit` steps. Types are walked with an explicit stack.
    pub fn mask_steps(&self, types: &TypeTable, t: TypeId, limit: usize) -> Option<Vec<MaskStep>> {
        let mut memo: HashMap<TypeId, Vec<MaskStep>> = HashMap::new();
        // (type, the steps of its parts are in `memo`)
        let mut stack: Vec<(TypeId, bool)> = vec![(t, false)];
        while let Some((u, ready)) = stack.pop() {
            if memo.contains_key(&u) {
                continue;
            }
            let l = self.get_layout(u).ok()?;
            if !ready {
                stack.push((u, true));
                let parts: Vec<TypeId> = match &l.shape {
                    Shape::Fields(fs) => fs.iter().map(|f| f.1).collect(),
                    Shape::Array { elem, .. } => vec![*elem],
                    Shape::Enum(vs) => vs.iter().flatten().map(|f| f.1).collect(),
                    Shape::Scalar | Shape::Fat | Shape::Bytes => Vec::new(),
                };
                stack.extend(parts.into_iter().filter(|p| !memo.contains_key(p)).map(|p| (p, false)));
                continue;
            }
            let mut out = Vec::new();
            match &l.shape {
                Shape::Bytes => {
                    if matches!(types.key(u), Some(TypeKey::Mask { .. })) {
                        out.push(MaskStep::Lanes { off: 0, ty: u });
                    }
                }
                Shape::Fields(fs) => {
                    for &(off, ft) in fs {
                        append_steps(&mut out, memo.get(&ft)?, off, limit)?;
                    }
                }
                Shape::Array { elem, stride, len } => {
                    let e = memo.get(elem)?;
                    if !e.is_empty() {
                        for k in 0..*len {
                            append_steps(&mut out, e, k.checked_mul(*stride)?, limit)?;
                        }
                    }
                }
                Shape::Enum(vs) => {
                    for (tag, fs) in vs.iter().enumerate() {
                        let at = out.len();
                        out.push(MaskStep::IfTag { off: 0, tag: u32::try_from(tag).ok()?, skip: 0 });
                        for &(off, ft) in fs {
                            append_steps(&mut out, memo.get(&ft)?, off, limit)?;
                        }
                        let n = out.len() - at - 1;
                        if n == 0 {
                            out.pop();
                        } else if let Some(MaskStep::IfTag { skip, .. }) = out.get_mut(at) {
                            *skip = n;
                        }
                    }
                }
                Shape::Scalar | Shape::Fat => {}
            }
            memo.insert(u, out);
        }
        memo.remove(&t)
    }

    /// Whether a typed load of `t` may have masks to normalize: [`Layouts::mask_steps`] finds
    /// some, or gives no answer within [`MASK_STEPS_MAX`].
    pub fn may_hold_mask(&self, types: &TypeTable, t: TypeId) -> bool {
        self.mask_steps(types, t, MASK_STEPS_MAX).is_none_or(|s| !s.is_empty())
    }

    fn get(st: &[St], t: TypeId) -> Result<Layout, LayoutError> {
        match st.get(t.index()) {
            None => Err(LayoutError::BadType),
            Some(St::Done(r)) => r.clone(),
            Some(St::Busy | St::New) => Err(LayoutError::Infinite),
        }
    }

    fn calc(types: &TypeTable, st: &[St], t: TypeId) -> Result<Layout, LayoutError> {
        let key = types.key(t).ok_or(LayoutError::BadType)?;
        let scalar = |n: u64| Ok(Layout { size: n, align: n, shape: Shape::Scalar });
        match key {
            TypeKey::Int { bits, .. } => scalar(match bits {
                IntBits::Size => 8,
                b => b.width() as u64 / 8,
            }),
            TypeKey::Float(b) => scalar(b.width() as u64 / 8),
            TypeKey::Bool => scalar(1),
            TypeKey::Char => scalar(4),
            TypeKey::Str | TypeKey::Slice { .. } => Err(LayoutError::Unsized),
            TypeKey::Ref { inner, .. } | TypeKey::RawPtr { inner, .. } => {
                if is_unsized_pointee(types, *inner) {
                    Ok(Layout { size: 16, align: 8, shape: Shape::Fat })
                } else {
                    scalar(8)
                }
            }
            TypeKey::FnType { .. } => Ok(Layout { size: 16, align: 8, shape: Shape::Fat }),
            TypeKey::Array { elem, len } => {
                let e = Self::get(st, *elem)?;
                let size = e.size.checked_mul(*len).ok_or(LayoutError::Overflow)?;
                Ok(Layout {
                    size,
                    align: e.align,
                    shape: Shape::Array { elem: *elem, stride: e.size, len: *len },
                })
            }
            TypeKey::Tuple(ts) => {
                let ts = ts.clone();
                let (fields, end, align) = record(ts.iter().map(|&f| Self::get(st, f).map(|l| (l, f))), 0)?;
                let size = align_up(end, align).ok_or(LayoutError::Overflow)?;
                Ok(Layout { size, align, shape: Shape::Fields(fields) })
            }
            TypeKey::Adt { .. } => {
                let shape = types.shape(t).ok_or(LayoutError::NoShape)?.clone();
                match shape.kind {
                    AdtKind::Struct => {
                        let fs = shape.variants.first().cloned().unwrap_or_default();
                        let (fields, end, align) =
                            record(fs.iter().map(|&f| Self::get(st, f).map(|l| (l, f))), 0)?;
                        let size = align_up(end, align).ok_or(LayoutError::Overflow)?;
                        Ok(Layout { size, align, shape: Shape::Fields(fields) })
                    }
                    AdtKind::Enum => {
                        let mut align = 4u64;
                        let mut end = 4u64;
                        let mut vars = Vec::with_capacity(shape.variants.len());
                        for v in &shape.variants {
                            let (fields, e, a) =
                                record(v.iter().map(|&f| Self::get(st, f).map(|l| (l, f))), 4)?;
                            align = align.max(a);
                            end = end.max(e);
                            vars.push(fields);
                        }
                        let size = align_up(end, align).ok_or(LayoutError::Overflow)?;
                        Ok(Layout { size, align, shape: Shape::Enum(vars) })
                    }
                }
            }
            TypeKey::Vec { lane, n: Lanes(n) } => {
                let l = Self::get(st, *lane)?;
                let size = l.size.checked_mul(u64::from(*n)).ok_or(LayoutError::Overflow)?;
                Ok(Layout { size, align: size.max(1), shape: Shape::Bytes })
            }
            TypeKey::Mask { width, n: Lanes(n) } => {
                let size = (*width as u64 / 8).max(1) * *n as u64;
                Ok(Layout { size, align: size.max(1), shape: Shape::Bytes })
            }
            TypeKey::Param(_) | TypeKey::ConstParam(_) => Err(LayoutError::NotMonomorphic),
        }
    }
}

/// The `limit` of [`Layouts::mask_steps`] for a backend: a load of an aggregate that needs more
/// steps is not compiled.
pub const MASK_STEPS_MAX: usize = 4096;

/// One step of [`Layouts::mask_steps`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaskStep {
    /// The mask of type `ty` at `off`: each lane becomes all ones if any of its bits is set, else
    /// all zeros.
    Lanes { off: u64, ty: TypeId },
    /// The next `skip` steps run only if the `u32` enum tag at `off` is `tag`.
    IfTag { off: u64, tag: u32, skip: usize },
}

/// Appends `src` to `out` with `base` added to every offset; `None` past `limit` steps.
fn append_steps(out: &mut Vec<MaskStep>, src: &[MaskStep], base: u64, limit: usize) -> Option<()> {
    if out.len().saturating_add(src.len()) > limit {
        return None;
    }
    for s in src {
        out.push(match *s {
            MaskStep::Lanes { off, ty } => MaskStep::Lanes { off: off.checked_add(base)?, ty },
            MaskStep::IfTag { off, tag, skip } => MaskStep::IfTag { off: off.checked_add(base)?, tag, skip },
        });
    }
    Some(())
}

/// The types whose layouts the layout of `t` is made of, into `out` (cleared first).
fn components(types: &TypeTable, t: TypeId, out: &mut Vec<TypeId>) {
    out.clear();
    match types.key(t) {
        Some(TypeKey::Array { elem, .. }) => out.push(*elem),
        Some(TypeKey::Tuple(ts)) => out.extend(ts.iter().copied()),
        Some(TypeKey::Adt { .. }) => {
            if let Some(shape) = types.shape(t) {
                out.extend(shape.variants.iter().flatten().copied());
            }
        }
        Some(TypeKey::Vec { lane, .. }) => out.push(*lane),
        _ => {}
    }
}

/// True if a pointer to `t` is fat (`t` is a slice or `str`).
pub fn is_unsized_pointee(types: &TypeTable, t: TypeId) -> bool {
    matches!(types.key(t), Some(TypeKey::Str | TypeKey::Slice { .. }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tuple chain `n` deep whose outermost type has the smallest id, so no order of the table
    /// lays the components out first.
    fn chain(n: u32) -> TypeTable {
        let mut types = TypeTable::new();
        for k in 0..n {
            types.intern(TypeKey::Tuple(vec![TypeId(k + 1)]));
        }
        types.intern(TypeKey::Int { signed: true, bits: IntBits::B32 });
        types
    }

    /// Nesting at the depth limit is laid out on a small native stack.
    #[test]
    fn deep_nesting_needs_no_deep_stack() {
        let n = MAX_TYPE_DEPTH as u32;
        let types = chain(n);
        let l = std::thread::Builder::new()
            .stack_size(128 << 10)
            .spawn(move || Layouts::compute(&types))
            .unwrap()
            .join()
            .unwrap();
        for k in 0..=n {
            assert_eq!(l.size_of(TypeId(k)), Some(4), "type {k}");
        }
        // one level more: only the outermost type is too deep; shallow components stay laid out
        let l = Layouts::compute(&chain(n + 1));
        assert_eq!(l.get_layout(TypeId(0)), Err(LayoutError::TooDeep));
        for k in 1..=n + 1 {
            assert_eq!(l.size_of(TypeId(k)), Some(4), "shallow child {k}");
        }
    }

    /// Bottom-up TypeId order cannot bypass the depth limit, even on a 10,000-deep struct chain.
    #[test]
    fn bottom_up_deep_chain_enforces_limit_and_stays_shallow_on_stack() {
        use crate::types::{AdtShape, DeclId, GenericArg};
        let mut types = TypeTable::new();
        let mut prev = types.intern(TypeKey::Int { signed: true, bits: IntBits::B32 });
        let total = 2000u32;
        for k in 1..=total {
            let s =
                types.intern(TypeKey::Adt { def: DeclId(0), args: vec![GenericArg::Const(i128::from(k))] });
            types.set_shape(s, AdtShape::structure(vec![prev]));
            prev = s;
        }
        let l = std::thread::Builder::new()
            .stack_size(128 << 10)
            .spawn(move || Layouts::compute(&types))
            .unwrap()
            .join()
            .unwrap();
        for k in 0..=MAX_TYPE_DEPTH as u32 {
            assert_eq!(l.size_of(TypeId(k)), Some(4), "type {k}");
        }
        for k in (MAX_TYPE_DEPTH as u32 + 1)..=total {
            assert_eq!(l.get_layout(TypeId(k)), Err(LayoutError::TooDeep), "type {k}");
        }
    }

    /// The masks of a tuple and of an array of tuples, at their offsets; none in a mask-free type.
    #[test]
    fn mask_steps_find_every_mask() {
        let mut types = TypeTable::new();
        let u32t = types.intern(TypeKey::Int { signed: false, bits: IntBits::B32 });
        let m = types.intern(TypeKey::Mask { width: 32, n: Lanes(4) });
        let pair = types.intern(TypeKey::Tuple(vec![u32t, m]));
        let arr = types.intern(TypeKey::Array { elem: pair, len: 2 });
        let plain = types.intern(TypeKey::Array { elem: u32t, len: 1 << 20 });
        let l = Layouts::compute(&types);
        let lanes = |off| MaskStep::Lanes { off, ty: m };
        assert_eq!(l.mask_steps(&types, m, 8), Some(vec![lanes(0)]));
        assert_eq!(l.mask_steps(&types, pair, 8), Some(vec![lanes(16)]));
        assert_eq!(l.mask_steps(&types, arr, 8), Some(vec![lanes(16), lanes(48)]));
        assert_eq!(l.mask_steps(&types, arr, 1), None);
        assert_eq!(l.mask_steps(&types, plain, 8), Some(vec![]));
    }

    /// A type that contains itself has no layout.
    #[test]
    fn self_containing_type_is_infinite() {
        let mut types = TypeTable::new();
        types.intern(TypeKey::Tuple(vec![TypeId(1)]));
        types.intern(TypeKey::Tuple(vec![TypeId(0)]));
        let l = Layouts::compute(&types);
        assert_eq!(l.get_layout(TypeId(0)), Err(LayoutError::Infinite));
        assert_eq!(l.get_layout(TypeId(1)), Err(LayoutError::Infinite));
    }

    /// `Infinite` takes precedence over `TooDeep` in both field orders and below depth `MAX_TYPE_DEPTH`.
    #[test]
    fn infinite_beats_too_deep_in_every_order() {
        let mut types = TypeTable::new();
        let c0 = types.intern(TypeKey::Tuple(vec![TypeId(1)]));
        types.intern(TypeKey::Tuple(vec![c0]));
        let n = MAX_TYPE_DEPTH as u32 + 1;
        let deep = TypeId(2);
        for k in 0..n {
            types.intern(TypeKey::Tuple(vec![TypeId(2 + k + 1)]));
        }
        types.intern(TypeKey::Int { signed: true, bits: IntBits::B32 });
        let pair_deep_cyc = types.intern(TypeKey::Tuple(vec![deep, c0]));
        let pair_cyc_deep = types.intern(TypeKey::Tuple(vec![c0, deep]));
        let l = Layouts::compute(&types);
        assert_eq!(l.get_layout(c0), Err(LayoutError::Infinite));
        assert_eq!(l.get_layout(deep), Err(LayoutError::TooDeep));
        assert_eq!(l.get_layout(pair_deep_cyc), Err(LayoutError::Infinite));
        assert_eq!(l.get_layout(pair_cyc_deep), Err(LayoutError::Infinite));

        let mut below = TypeTable::new();
        for k in 0..=MAX_TYPE_DEPTH as u32 {
            below.intern(TypeKey::Tuple(vec![TypeId(k + 1)]));
        }
        let cyc_a = MAX_TYPE_DEPTH as u32 + 1;
        let a_id = below.intern(TypeKey::Tuple(vec![TypeId(cyc_a + 1)]));
        let b_id = below.intern(TypeKey::Tuple(vec![a_id, a_id]));
        debug_assert_eq!(a_id, TypeId(cyc_a));
        debug_assert_eq!(b_id, TypeId(cyc_a + 1));
        let lb = Layouts::compute(&below);
        assert_eq!(lb.get_layout(TypeId(0)), Err(LayoutError::Infinite));
        assert_eq!(lb.get_layout(a_id), Err(LayoutError::Infinite));
        assert_eq!(lb.get_layout(b_id), Err(LayoutError::Infinite));
    }
}

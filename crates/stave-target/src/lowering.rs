//! SIMD lowering tables: how each portable op lowers on each target tier (class, cost, recipe).
//!
//! The source is the declarative tables `tables/x86.toml` and `tables/a64.toml`; `tools/gen-tables`
//! generates `generated/x86.rs` and `generated/a64.rs` from them. contracts/simd-ops.md defines
//! the classes, and this crate's tests check the tables against its operation and chunk-loop
//! tables.
//!
//! An [`Entry`] is one (op, type class, form). `op` is the IR name (`vec.*`, `mask.*`); chunk-loop
//! constructs are `loop.*`, and memory hints and ops without an IR op are named by their method
//! (`mem.prefetch_read_l1`, `vec.store_stream`). `keys` are the concrete types the entry covers:
//! lane types (`i32`, `f64`), masks (`m16`), casts (`i32>f32`). `form` is the shift amount
//! (`const`, `vector`) or empty. Each tier has one baseline cell, the lowering with the tier's
//! floor ([`Tier::floor`]: the features that give its register width), and optional cells that
//! need one more feature: on v3 `fma`, `bmi2`, `f16c` have cells of their own, so the target v3
//! (avx2 + fma + bmi2 + f16c) and a fn with `needs(avx2)` read one column. Code with features F
//! takes the column of [`Tier::for_features`] and the cell [`Entry::cell`] picks for F. A recipe
//! is the instruction sequence for one full-width vector of the tier, `; ` separated: `recipe`
//! keeps the table's placeholders (`*` lane size letter, `#` lane bits, `%` float letter, `?` s or
//! u), `recipes` has it expanded per key. The cost is the number of instructions in the recipe.

use crate::features::{Arch, Feature, FeatureGroup, FeatureSet};
use crate::triple::{A64Ext, Triple, X86Level};

#[rustfmt::skip]
#[path = "generated/x86.rs"]
mod x86;

#[rustfmt::skip]
#[path = "generated/a64.rs"]
mod a64;

/// Lowering class (simd-ops.md): native (at most two instructions), multi-instruction, unavailable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    N,
    M,
    U,
}

impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::N => "N",
            Class::M => "M",
            Class::U => "U",
        }
    }
}

/// A table column: its baseline cells assume the tier's floor ([`Tier::floor`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Tier {
    V2,
    V3,
    V4,
    Neon,
    Sve,
}

impl Tier {
    pub const ALL: [Tier; 5] = [Tier::V2, Tier::V3, Tier::V4, Tier::Neon, Tier::Sve];

    pub fn name(self) -> &'static str {
        match self {
            Tier::V2 => "v2",
            Tier::V3 => "v3",
            Tier::V4 => "v4",
            Tier::Neon => "neon",
            Tier::Sve => "sve",
        }
    }

    /// The tier of a CPU target (`aarch64-linux+sve2` uses the sve column); `None` for `gpu-sm86`,
    /// whose table is gpu-ops.md.
    pub fn of(t: Triple) -> Option<Tier> {
        Tier::for_features(t, t.baseline())
    }

    /// The features a baseline cell of this tier assumes: those that give the tier its register
    /// width (v3: `avx2`; v4: the AVX-512 members of `v4`, not `bmi2`; sve: `sve`), with what
    /// they imply.
    pub fn floor(self) -> FeatureSet {
        match self {
            Tier::V2 => FeatureSet::of(Feature::Sse42),
            Tier::V3 => FeatureSet::of(Feature::Avx2),
            Tier::V4 => FeatureSet::from_features(FeatureGroup::V4.own_members().iter().copied()),
            Tier::Neon => FeatureSet::of(Feature::Neon),
            Tier::Sve => FeatureSet::of(Feature::Sve),
        }
    }

    /// The tier whose column lowers code with features `fs` (the target baseline included) on
    /// target `t`: the widest tier of `t`'s arch whose floor `fs` has, else the lowest one;
    /// `None` on `gpu-sm86`.
    pub fn for_features(t: Triple, fs: FeatureSet) -> Option<Tier> {
        let tiers: &[Tier] = match t.arch() {
            Arch::X86_64 => &[Tier::V4, Tier::V3, Tier::V2],
            Arch::Aarch64 => &[Tier::Sve, Tier::Neon],
            Arch::Gpu => return None,
        };
        tiers.iter().copied().find(|k| k.floor().is_subset(fs)).or(tiers.last().copied())
    }

    /// The target whose baseline is this tier.
    pub fn triple(self) -> Triple {
        match self {
            Tier::V2 => Triple::X86_64(X86Level::V2),
            Tier::V3 => Triple::X86_64(X86Level::V3),
            Tier::V4 => Triple::X86_64(X86Level::V4),
            Tier::Neon => Triple::Aarch64(A64Ext::Base),
            Tier::Sve => Triple::Aarch64(A64Ext::Sve),
        }
    }

    /// Every entry of this tier's architecture, in table order.
    pub fn entries(self) -> &'static [Entry] {
        match self {
            Tier::V2 | Tier::V3 | Tier::V4 => x86::ENTRIES,
            Tier::Neon | Tier::Sve => a64::ENTRIES,
        }
    }
}

/// One tier's lowering of an entry.
#[derive(Debug)]
pub struct Cell {
    pub tier: Tier,
    /// The feature this cell needs beyond the tier's floor; `None` for the baseline cell.
    pub feature: Option<&'static str>,
    pub class: Class,
    pub cost: u32,
    /// With placeholders; empty for U.
    pub recipe: &'static str,
    /// Expanded, one per key of the entry.
    pub recipes: &'static [&'static str],
    pub note: &'static str,
    pub unverified: bool,
}

#[derive(Debug)]
pub struct Entry {
    pub op: &'static str,
    /// The type class as written in the table (`int8/int16`, `float`, `i8>f32`).
    pub ty: &'static str,
    pub form: &'static str,
    pub keys: &'static [&'static str],
    pub cells: &'static [Cell],
}

impl Entry {
    /// The baseline cell of `tier` (every entry has one per tier of its architecture).
    pub fn baseline(&self, tier: Tier) -> Option<&'static Cell> {
        self.cells.iter().find(|c| c.tier == tier && c.feature.is_none())
    }

    /// The cells of `tier` that need an extra feature.
    pub fn variants(&self, tier: Tier) -> impl Iterator<Item = &'static Cell> + use<> {
        self.cells.iter().filter(move |c| c.tier == tier && c.feature.is_some())
    }

    /// The cell of `tier` for code with `features` (a superset of the tier's floor): the first
    /// cell whose extra feature `features` has, else the baseline cell.
    pub fn cell(&self, tier: Tier, features: FeatureSet) -> Option<&'static Cell> {
        let has = |f: &str| Feature::from_name(f).is_some_and(|f| features.contains(f));
        self.variants(tier).find(|c| c.feature.is_some_and(has)).or_else(|| self.baseline(tier))
    }
}

/// A lowering for one concrete key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lowering {
    pub class: Class,
    pub cost: u32,
    /// Expanded for the key; empty for U.
    pub recipe: &'static str,
    pub feature: Option<&'static str>,
    pub note: &'static str,
    pub unverified: bool,
}

impl Lowering {
    fn of(c: &'static Cell, i: usize) -> Lowering {
        Lowering {
            class: c.class,
            cost: c.cost,
            recipe: c.recipes.get(i).copied().unwrap_or(""),
            feature: c.feature,
            note: c.note,
            unverified: c.unverified,
        }
    }
}

/// The entry covering (`op`, `key`, `form`) on `tier`'s architecture, and the key's index in it.
pub fn find(op: &str, key: &str, form: &str, tier: Tier) -> Option<(&'static Entry, usize)> {
    tier.entries()
        .iter()
        .filter(|e| e.op == op && e.form == form)
        .find_map(|e| e.keys.iter().position(|k| *k == key).map(|i| (e, i)))
}

/// The baseline lowering of (`op`, `key`, `form`) on `tier`: with the tier's floor alone.
pub fn lookup(op: &str, key: &str, form: &str, tier: Tier) -> Option<Lowering> {
    let (e, i) = find(op, key, form, tier)?;
    e.baseline(tier).map(|c| Lowering::of(c, i))
}

/// The lowering with `features` (a superset of the tier's floor): [`Entry::cell`].
pub fn lookup_with(op: &str, key: &str, form: &str, tier: Tier, features: FeatureSet) -> Option<Lowering> {
    let (e, i) = find(op, key, form, tier)?;
    e.cell(tier, features).map(|c| Lowering::of(c, i))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lookups() {
        let l = lookup("vec.add", "f64", "", Tier::V3).unwrap();
        assert_eq!((l.class, l.cost, l.recipe), (Class::N, 1, "vaddpd"));
        assert_eq!(lookup("vec.fma", "f32", "", Tier::V2).unwrap().class, Class::U);
        assert_eq!(lookup("vec.gather", "u32", "", Tier::Sve).unwrap().recipe, "ld1w (vector index)");
        assert_eq!(lookup("vec.shl", "i16", "vector", Tier::V4).unwrap().recipe, "vpsllvw");
        assert!(lookup("vec.shl", "i16", "", Tier::V4).is_none());
        assert!(lookup("vec.add", "f32", "", Tier::Neon).is_some());
        let base = Tier::V4.triple().baseline();
        assert_eq!(lookup_with("vec.compress", "i8", "", Tier::V4, base).unwrap().class, Class::M);
        let vbmi2 = base.with(Feature::Avx512vbmi2);
        let l = lookup_with("vec.compress", "i8", "", Tier::V4, vbmi2).unwrap();
        assert_eq!((l.class, l.recipe, l.feature), (Class::N, "vpcompressb {z}", Some("avx512vbmi2")));
    }

    #[test]
    fn tiers() {
        for t in Tier::ALL {
            assert_eq!(Tier::of(t.triple()), Some(t));
        }
        assert_eq!(Tier::of(Triple::Aarch64(A64Ext::Sve2)), Some(Tier::Sve));
        assert_eq!(Tier::of(Triple::GpuSm86), None);
    }

    #[test]
    fn tier_of_a_feature_set() {
        let v2 = Triple::X86_64(X86Level::V2);
        let fs = |names: &str| v2.baseline().union(FeatureSet::parse_list(names).unwrap());
        assert_eq!(Tier::for_features(v2, fs("fma")), Some(Tier::V2));
        assert_eq!(Tier::for_features(v2, fs("avx2")), Some(Tier::V3));
        assert_eq!(Tier::for_features(v2, fs("avx512f")), Some(Tier::V3));
        let five = "avx512f,avx512bw,avx512vl,avx512dq,avx512cd";
        assert_eq!(Tier::for_features(v2, fs(five)), Some(Tier::V4));
        assert!(!fs(five).contains(Feature::Bmi2));
        let a64 = Triple::Aarch64(A64Ext::Base);
        assert_eq!(Tier::for_features(a64, a64.baseline().with(Feature::Dotprod)), Some(Tier::Neon));
        assert_eq!(Tier::for_features(a64, a64.baseline().with(Feature::Sve)), Some(Tier::Sve));
        assert_eq!(Tier::for_features(Triple::GpuSm86, Triple::GpuSm86.baseline()), None);
        for t in Tier::ALL {
            assert!(t.floor().is_subset(t.triple().baseline()), "{}", t.name());
        }
    }

    #[test]
    fn group_members_beyond_the_floor_pick_their_cells() {
        let avx2 = FeatureSet::of(Feature::Avx2);
        let v3 = Tier::V3.triple().baseline();
        assert_eq!(lookup_with("vec.fma", "f32", "", Tier::V3, avx2).unwrap().class, Class::U);
        assert_eq!(lookup_with("vec.fma", "f32", "", Tier::V3, v3).unwrap().class, Class::N);
        let fma = Tier::V2.triple().baseline().with(Feature::Fma);
        assert_eq!(lookup_with("vec.fma", "f64", "", Tier::V2, fma).unwrap().class, Class::N);
        assert_eq!(lookup_with("vec.cast", "f16>f32", "", Tier::V3, avx2).unwrap().class, Class::U);
        assert_eq!(lookup_with("vec.cast", "f16>f32", "", Tier::V3, v3).unwrap().class, Class::N);
        assert_eq!(lookup_with("mask.to_bits", "m16", "", Tier::V3, avx2).unwrap().class, Class::M);
        assert_eq!(lookup_with("mask.to_bits", "m16", "", Tier::V3, v3).unwrap().class, Class::N);
        let v4 = Tier::V4.triple().baseline();
        let l = lookup_with("mask.first_n", "m32", "", Tier::V4, Tier::V4.floor()).unwrap();
        assert!(!l.recipe.contains("bzhi"), "{}", l.recipe);
        assert!(lookup_with("mask.first_n", "m32", "", Tier::V4, v4).unwrap().recipe.contains("bzhi"));
    }

    #[test]
    fn every_entry_has_one_baseline_per_tier_and_known_features() {
        for t in Tier::ALL {
            for e in t.entries() {
                // `baseline` and `cell` take the first match: a second baseline, or a second
                // cell of one extra feature, would never be picked
                let base = e.cells.iter().filter(|c| c.tier == t && c.feature.is_none()).count();
                assert_eq!(base, 1, "{} {}: {base} {} baseline cells", e.op, e.ty, t.name());
                let mut seen: Vec<&str> = Vec::new();
                for f in e.variants(t).filter_map(|c| c.feature) {
                    assert!(!seen.contains(&f), "{} {}: two {} cells for {f}", e.op, e.ty, t.name());
                    seen.push(f);
                }
                // the x86 tiers share one entry list: each cell is checked against its own tier,
                // so a cell of a tier of the other architecture would be checked by none
                for c in e.cells {
                    assert!(
                        std::ptr::eq(c.tier.entries(), t.entries()),
                        "{} {}: a {} cell in the {} list",
                        e.op,
                        e.ty,
                        c.tier.name(),
                        t.name()
                    );
                }
                for c in e.cells.iter().filter(|c| c.tier == t) {
                    assert_eq!(c.recipes.len(), e.keys.len(), "{} {}", e.op, e.ty);
                    if let Some(f) = c.feature {
                        let f =
                            Feature::from_name(f).unwrap_or_else(|| panic!("{}: unknown feature {f}", e.op));
                        assert!(f.is_owned_by(t.triple().arch()), "{}: {f} is foreign", e.op);
                        assert!(!t.floor().contains(f), "{}: {f} is in the {} floor", e.op, t.name());
                    }
                }
            }
        }
    }
}

import A64Leaf.Spec
import Ir.Run

set_option autoImplicit false

namespace A64Leaf

def u8ToBv (b : UInt8) : BitVec 8 := BitVec.ofNat 8 b.toNat

abbrev Holes := List (Nat × Nat)

structure Span where
  base : BitVec 64
  size : Nat
  holes : Holes := []
  deriving DecidableEq, Repr

def Span.fits64 (s : Span) : Bool :=
  decide (s.base.toNat + s.size ≤ 2 ^ 64)

def Holes.within (hls : Holes) (b x n : Nat) : Bool :=
  hls.any fun h => decide (b + h.1 ≤ x) && decide (x + n ≤ b + h.1 + h.2)

def Holes.apart (hls : Holes) (b x n : Nat) : Bool :=
  hls.all fun h => decide (x + n ≤ b + h.1) || decide (b + h.1 + h.2 ≤ x)

theorem Holes.apart_mem {hls : Holes} {b x n : Nat} (h : hls.apart b x n = true) {p : Nat × Nat} (hp : p ∈ hls) :
    x + n ≤ b + p.1 ∨ b + p.1 + p.2 ≤ x := by
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem Holes.apart_part {hls : Holes} {b x n y m : Nat} (h : hls.apart b x n = true) (h1 : x ≤ y) (h2 : y + m ≤ x + n) :
    hls.apart b y m = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have := Holes.apart_mem h hp
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem Holes.apart_move {hls : Holes} {b x n c y : Nat} (h : hls.apart b x n = true) (e : c + x = b + y) :
    hls.apart c y n = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have := Holes.apart_mem h hp
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem Holes.within_not_apart {hls : Holes} {b x n y : Nat} (h : hls.within b x n = true) (h1 : x ≤ y) (h2 : y + 1 ≤ x + n)
    (ha : hls.apart b y 1 = true) : False := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  have := Holes.apart_mem ha hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem Holes.within_of_byte {hls : Holes} {b x : Nat} (h : hls.apart b x 1 = false) : hls.within b x 1 = true := by
  obtain ⟨p, hp, h⟩ := List.all_eq_false.mp h
  refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Holes.apart_above {hls : Holes} {b x n m : Nat} (h : ∀ p ∈ hls, p.1 + p.2 ≤ m) (h1 : b + m ≤ x) :
    hls.apart b x n = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have := h p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

def Span.disjoint (a b : Span) : Bool :=
  a.size == 0 || b.size == 0 ||
  decide (a.base.toNat + a.size ≤ b.base.toNat) ||
  (decide (b.base.toNat + b.size ≤ a.base.toNat) || b.holes.within b.base.toNat a.base.toNat a.size)

def Span.contains (s : Span) (addr : BitVec 64) (n : Nat) : Bool :=
  decide (s.base.toNat ≤ addr.toNat) &&
  decide (addr.toNat + n ≤ s.base.toNat + s.size) &&
  (decide (addr.toNat + n ≤ 2 ^ 64) && s.holes.apart s.base.toNat addr.toNat n)

theorem Span.contains_byte {s : Span} {addr : BitVec 64} {n j : Nat} (h : s.contains addr n = true) (hj : j < n) :
    s.contains (addr + BitVec.ofNat 64 j) 1 = true := by
  unfold Span.contains at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hto : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hto]
  exact ⟨by omega, by omega, Holes.apart_part h.2.2 (by omega) (by omega)⟩

def Span.solid (s : Span) : Span := ⟨s.base, s.size, []⟩

theorem Span.solid_contains {s : Span} {x : BitVec 64} {n : Nat} (h : s.solid.contains x n = false) : s.contains x n = false := by
  unfold Span.contains Span.solid at h
  unfold Span.contains
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · cases h

theorem Span.contains_solid {s : Span} {x : BitVec 64} {n : Nat} (h : s.contains x n = true) : s.solid.contains x n = true := by
  cases e : s.solid.contains x n with
  | true => rfl
  | false => rw [Span.solid_contains e] at h; cases h

theorem Span.solid_disjoint {a s : Span} (h : a.disjoint s.solid = true) : a.disjoint s = true := by
  unfold Span.disjoint Span.solid at h
  unfold Span.disjoint
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · cases h

theorem Span.byte_disjoint {s : Span} {p : BitVec 64} (h : s.contains p 1 = false) : Span.disjoint ⟨p, 1, []⟩ s = true := by
  have hp := p.isLt
  unfold Span.contains at h
  unfold Span.disjoint
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases h with (h | h) | h | h
  · omega
  · omega
  · omega
  · exact .inr (.inr (Holes.within_of_byte h))

def regionSpan (r : Ir.Region) : Span := ⟨r.base, r.size, []⟩

theorem region_contains {r : Ir.Region} (h : r.base.toNat + r.size ≤ 2 ^ 64) {i : Nat} (hi : i < r.size) :
    (regionSpan r).contains (r.base + BitVec.ofNat 64 i) 1 = true := by
  refine Span.contains_byte (n := r.size) ?_ hi
  unfold Span.contains regionSpan
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, h, rfl⟩

inductive FrameMode where
  | frameless
  | leafFrame (locals : Nat) (holes : Holes)
  deriving DecidableEq, Repr

def FrameMode.locals : FrameMode → Nat
  | .frameless => 0
  | .leafFrame n _ => n

def FrameMode.holes : FrameMode → Holes
  | .frameless => []
  | .leafFrame _ hls => hls

def FrameMode.totalSize : FrameMode → Nat
  | .frameless => 0
  | .leafFrame n _ => 16 + n

def FrameMode.bodySpDelta (fm : FrameMode) : Int :=
  -(fm.totalSize : Int)

structure Layout where
  codeSpan : Span
  frameSpan : Span
  guardSpan : Span
  entrySp : BitVec 64
  frameMode : FrameMode
  thread : BitVec 64 := 0#64
  x28 : Option (BitVec 64) := none
  deriving DecidableEq, Repr

def Layout.home (L : Layout) : BitVec 64 := L.x28.getD L.thread

def Layout.homeVar (L : Layout) : Nat := if L.x28.isSome then 20028 else threadVar

structure Homes (L : Layout) (v : Nat → BitVec 64) : Prop where
  thread : v threadVar = L.thread
  home : v L.homeVar = L.home

theorem Layout.homeVar_or (L : Layout) : L.homeVar = threadVar ∨ L.homeVar = 20028 := by
  unfold Layout.homeVar
  split
  · exact .inr rfl
  · exact .inl rfl

theorem Homes.congr {L : Layout} {v v' : Nat → BitVec 64} (h : Homes L v) (h1 : v' threadVar = v threadVar) (h2 : v' 20028 = v 20028) :
    Homes L v' := by
  refine ⟨h1.trans h.thread, Eq.trans ?_ h.home⟩
  rcases L.homeVar_or with h3 | h3 <;> rw [h3]
  · exact h1
  · exact h2

theorem Homes.of {L : Layout} {v : Nat → BitVec 64} (h : v threadVar = L.thread) (h1 : ∀ x, L.x28 = some x → v 20028 = x) : Homes L v := by
  refine ⟨h, ?_⟩
  unfold Layout.homeVar Layout.home
  cases hx : L.x28 with
  | none => exact h
  | some x => exact h1 x hx

def Layout.savedFpAddr (L : Layout) : BitVec 64 :=
  L.frameSpan.base + BitVec.ofNat 64 L.frameMode.locals

def Layout.savedLrAddr (L : Layout) : BitVec 64 :=
  L.savedFpAddr + 8#64

def Layout.localsSpan (L : Layout) : Span :=
  ⟨L.frameSpan.base, L.frameMode.locals, L.frameSpan.holes⟩

def Layout.Ok (L : Layout) (c : Code) : Prop :=
  L.codeSpan = ⟨c.base, c.size, []⟩ ∧
  L.codeSpan.base.toNat % 4 = 0 ∧
  L.codeSpan.fits64 = true ∧
  L.frameSpan.fits64 = true ∧
  L.guardSpan.fits64 = true ∧
  L.codeSpan.disjoint L.frameSpan = true ∧
  L.codeSpan.disjoint L.guardSpan = true ∧
  L.frameSpan.disjoint L.guardSpan = true ∧
  L.entrySp.toNat % 16 = 0 ∧
  L.frameSpan.size % 16 = 0 ∧
  match L.frameMode with
  | .frameless => L.frameSpan.size = 0
  | .leafFrame locals hls =>
      locals % 16 = 0 ∧
      locals ≤ 2 ^ 30 ∧
      L.frameSpan.size = 16 + locals ∧
      L.frameSpan.base.toNat + 16 + locals = L.entrySp.toNat ∧
      16 + locals ≤ L.entrySp.toNat ∧
      L.frameSpan.holes = hls ∧
      ∀ h ∈ hls, h.1 + h.2 ≤ locals

structure Layout.CodeOk (L : Layout) (c : Code) : Prop where
  span : L.codeSpan = ⟨c.base, c.size, []⟩
  fits : L.codeSpan.fits64 = true

theorem Layout.Ok.codeOk {L : Layout} {c : Code} (h : L.Ok c) : L.CodeOk c := ⟨h.1, h.2.2.1⟩

theorem layoutOk_codeSpan {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan = ⟨c.base, c.size, []⟩ := h.1

theorem layoutOk_code_fits {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan.fits64 = true := h.2.2.1

theorem layoutOk_frame_fits {L : Layout} {c : Code} (h : L.Ok c) :
    L.frameSpan.fits64 = true := h.2.2.2.1

theorem layoutOk_code_frame_disj {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan.disjoint L.frameSpan = true := h.2.2.2.2.2.1

theorem layoutOk_sp_align16 {L : Layout} {c : Code} (h : L.Ok c) :
    L.entrySp.toNat % 16 = 0 := h.2.2.2.2.2.2.2.2.1

theorem layoutOk_leaf_props {L : Layout} {c : Code} {locals : Nat} {hls : Holes}
    (h : L.Ok c) (hfm : L.frameMode = .leafFrame locals hls) :
    locals % 16 = 0 ∧
    locals ≤ 2 ^ 30 ∧
    L.frameSpan.size = 16 + locals ∧
    L.frameSpan.base.toNat + 16 + locals = L.entrySp.toNat ∧
    16 + locals ≤ L.entrySp.toNat := by
  have hm := h.2.2.2.2.2.2.2.2.2.2
  rw [hfm] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

theorem layoutOk_holes {L : Layout} {c : Code} (h : L.Ok c) (hfm : L.frameMode ≠ .frameless) :
    L.frameSpan.holes = L.frameMode.holes ∧ ∀ p ∈ L.frameMode.holes, p.1 + p.2 ≤ L.frameMode.locals := by
  have hm := h.2.2.2.2.2.2.2.2.2.2
  cases hf : L.frameMode with
  | frameless => exact absurd hf hfm
  | leafFrame n hls =>
    rw [hf] at hm
    exact ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩

theorem layoutOk_above {L : Layout} {c : Code} {locals : Nat} {hls : Holes} (h : L.Ok c)
    (hfm : L.frameMode = .leafFrame locals hls) {x n : Nat} (hx : L.frameSpan.base.toNat + locals ≤ x) :
    L.frameSpan.holes.apart L.frameSpan.base.toNat x n = true := by
  obtain ⟨h1, h2⟩ := layoutOk_holes h (by rw [hfm]; exact nofun)
  rw [h1]
  exact Holes.apart_above h2 (by rw [hfm]; exact hx)

structure DisjointMem (L : Layout) (m : Ir.Mem) : Prop where
  thread : m.thread = L.home
  apart : ∀ r ∈ m.live,
    (regionSpan r).disjoint L.frameSpan = true ∧
    (regionSpan r).disjoint L.guardSpan = true ∧
    (r.kind ≠ .text → (regionSpan r).disjoint L.codeSpan = true)

instance (L : Layout) (m : Ir.Mem) : CoeFun (DisjointMem L m) fun _ => ∀ r ∈ m.live,
    (regionSpan r).disjoint L.frameSpan = true ∧
    (regionSpan r).disjoint L.guardSpan = true ∧
    (r.kind ≠ .text → (regionSpan r).disjoint L.codeSpan = true) := ⟨DisjointMem.apart⟩

def CodeLoaded (c : Code) (a : A64.State) : Prop :=
  ∀ i : Nat, i < c.size →
    a.mem (c.base + BitVec.ofNat 64 i) = c.readU8 (c.base + BitVec.ofNat 64 i)

def CodeMatchesText (c : Code) (m : Ir.Mem) : Prop :=
  ∀ r ∈ m.live, r.kind = .text →
    ∀ i : Nat, i < r.size →
      let addr := r.base + BitVec.ofNat 64 i
      c.inBounds addr 1 = true →
      m.byte addr = (c.readU8 addr).map (fun b => UInt8.ofNat b.toNat)

structure FrameMapped (L : Layout) (a : A64.State) : Prop where
  mapped : ∀ i : Nat, i < L.frameSpan.size →
    ∃ b : BitVec 8, a.mem (L.frameSpan.base + BitVec.ofNat 64 i) = some b
  block : L.x28 = none → a.sysregs .tpidr_el0 = L.thread

instance (L : Layout) (a : A64.State) : CoeFun (FrameMapped L a) fun _ => ∀ i : Nat, i < L.frameSpan.size →
    ∃ b : BitVec 8, a.mem (L.frameSpan.base + BitVec.ofNat 64 i) = some b := ⟨FrameMapped.mapped⟩

def MemAgree (m : Ir.Mem) (a : A64.State) : Prop :=
  ∀ r ∈ m.live, ∀ i : Nat, i < r.size →
    let addr := r.base + BitVec.ofNat 64 i
    (∃ b : BitVec 8, a.mem addr = some b) ∧
    (∀ b : UInt8, m.byte addr = some b → a.mem addr = some (u8ToBv b))

def ValRep (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64) : Prop :=
  match T.key t, v with
  | .int s bw, .int z =>
      (Ir.IT.mk s bw.bits).fits z = true ∧ w = BitVec.ofInt 64 z
  | .bool, .bool b =>
      w = if b then 1#64 else 0#64
  | .char, .int z =>
      0 ≤ z ∧ z < 2 ^ 32 ∧ w = BitVec.ofInt 64 z
  | .ref _ u, .addr a =>
      T.wide u = false ∧ w = a
  | .ptr _ u, .addr a =>
      T.wide u = false ∧ w = a
  | _, _ => False

inductive RepMode where
  | canon
  | lowBits
  deriving DecidableEq, Repr

def ValRepAt (mode : RepMode) (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64) : Prop :=
  match mode with
  | .canon => ValRep T t v w
  | .lowBits =>
      match T.key t, v with
      | .int s bw, .int z =>
          (Ir.IT.mk s bw.bits).fits z = true ∧
          (w.toNat % 2 ^ bw.bits) = (Ir.IT.mk s bw.bits).rep z
      | .bool, .bool b =>
          w.getLsbD 0 = b ∧ (w.toNat % 2 ^ 32) = (if b then 1 else 0)
      | .char, .int z =>
          0 ≤ z ∧ z < 2 ^ 32 ∧ (w.toNat % 2 ^ 32) = z.toNat
      | .ref _ u, .addr a =>
          T.wide u = false ∧ w = a
      | .ptr _ u, .addr a =>
          T.wide u = false ∧ w = a
      | _, _ => False

def calleeSavedNoLr : List A64.Reg :=
  [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map (fun n => BitVec.ofNat 5 n)

def calleeSavedRegs : List A64.Reg :=
  calleeSavedNoLr ++ [A64.Reg.lr]

def readReg (a : A64.State) (r : A64.Reg) : BitVec 64 :=
  a.readGpr r .x

def seatOf (target : String) (a : A64.State) : Option (BitVec 64) :=
  if inX28 target then some (readReg a 28#5) else none

structure Homed (t : String) (L : Layout) (a : A64.State) : Prop extends FrameMapped L a where
  seat : L.x28 = seatOf t a

instance (t : String) (L : Layout) (a : A64.State) : CoeOut (Homed t L a) (FrameMapped L a) := ⟨Homed.toFrameMapped⟩

instance (t : String) (L : Layout) (a : A64.State) : CoeFun (Homed t L a) fun _ => ∀ i : Nat, i < L.frameSpan.size →
    ∃ b : BitVec 8, a.mem (L.frameSpan.base + BitVec.ofNat 64 i) = some b := ⟨fun h => h.mapped⟩

theorem Homed.plain {t : String} {L : Layout} {a : A64.State} (h : FrameMapped L a) (hx : L.x28 = none) (ht : inX28 t = false) :
    Homed t L a := ⟨h, by rw [hx]; unfold seatOf; rw [ht]; rfl⟩

theorem Homed.of_tab {M M' : Ir.Module} {L : Layout} {a : A64.State} (h : Homed M.tab.target L a) (ht : M'.tab = M.tab) :
    Homed M'.tab.target L a := by rw [ht]; exact h

def readSlot (a : A64.State) (addr : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  match size with
  | 1 => (a.readU8 addr).map (fun v => v.setWidth 64)
  | 2 => (a.readU16 addr).map (fun v => v.setWidth 64)
  | 4 => (a.readU32 addr).map (fun v => v.setWidth 64)
  | 8 => a.readU64 addr
  | _ => none

inductive CutPlace where
  | reg (r : A64.Reg)
  | slotSp (off : Nat) (size : Nat)
  | const (val : BitVec 64)
  | addr (off total : Nat)
  deriving DecidableEq, Repr

structure CutBinding where
  vid : Ir.Vid
  ty : Ir.Ty
  place : CutPlace
  mode : RepMode
  deriving DecidableEq, Repr

structure CutSpec where
  blk : Ir.Bid
  pc : BitVec 64
  spDelta : Int
  bindings : List CutBinding
  saved : List (Fin 31 × Nat) := []
  deriving DecidableEq, Repr

def slotOf (saved : List (Fin 31 × Nat)) (i : Nat) : Option Nat :=
  (saved.find? fun p => p.1.val == i).map (·.2)

def readPlace (a : A64.State) (p : CutPlace) : Option (BitVec 64) :=
  match p with
  | .reg r => if r.toNat < 31 then some (readReg a r) else none
  | .slotSp off size => readSlot a (a.sp + BitVec.ofNat 64 off) size
  | .const v => some v
  | .addr off _ => some (a.sp + BitVec.ofNat 64 off)

def isNarrowSigned (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .int true .w8 | .int true .w16 | .int true .w32 => true
  | _ => false

def CutPlaceOk (T : Ir.Types) (L : Layout) (a : A64.State) (b : CutBinding) : Prop :=
  match b.place with
  | .reg r => r.toNat < 31
  | .slotSp off size =>
      (size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8) ∧
      L.localsSpan.contains (a.sp + BitVec.ofNat 64 off) size = true ∧
      (isNarrowSigned T b.ty = true → size < 8 → b.mode = .lowBits)
  | .const _ => True
  | .addr _ total => L.frameMode.totalSize = total

def argHole (fm : FrameMode) (n k : Nat) : Option Nat :=
  if n - fm.holes.length ≤ k then (fm.holes[k - (n - fm.holes.length)]?).map Prod.fst else none

def argPlace (fm : FrameMode) (n k : Nat) : CutPlace :=
  match argHole fm n k with
  | some off => .addr off fm.totalSize
  | none => .reg (BitVec.ofNat 5 k)

def Layout.argWord (L : Layout) (a0 : A64.State) (n k : Nat) : BitVec 64 :=
  match argHole L.frameMode n k with
  | some off => L.frameSpan.base + BitVec.ofNat 64 off
  | none => readReg a0 (BitVec.ofNat 5 k)

theorem argHole_plain {fm : FrameMode} (h : fm.holes = []) (n k : Nat) : argHole fm n k = none := by
  unfold argHole
  rw [h]
  split <;> rfl

theorem argPlace_cases {fm : FrameMode} {n k : Nat} (hk : k < n) (hn : n ≤ 9 + fm.holes.length) :
    (∃ off, argHole fm n k = some off ∧ argPlace fm n k = .addr off fm.totalSize) ∨
      (k < 9 ∧ argHole fm n k = none ∧ argPlace fm n k = .reg (BitVec.ofNat 5 k)) := by
  unfold argPlace
  cases h : argHole fm n k with
  | some off => exact .inl ⟨off, rfl, rfl⟩
  | none =>
    refine .inr ⟨?_, rfl, rfl⟩
    unfold argHole at h
    split at h
    · simp only [Option.map_eq_none_iff, List.getElem?_eq_none_iff] at h
      omega
    · omega

theorem argWord_plain {L : Layout} (h : L.frameMode.holes = []) (a0 : A64.State) (n k : Nat) :
    L.argWord a0 n k = readReg a0 (BitVec.ofNat 5 k) := by
  unfold Layout.argWord
  rw [argHole_plain h]

def CalleeSavedOk (L : Layout) (saved : List (Fin 31 × Nat)) (a0 a : A64.State) : Prop :=
  ∀ r ∈ calleeSavedRegs,
    match L.frameMode with
    | .frameless => readReg a r = readReg a0 r
    | .leafFrame _ _ =>
        if r == A64.Reg.fp then
          a.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
          readReg a A64.Reg.fp = L.savedFpAddr
        else if r == A64.Reg.lr then
          a.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr)
        else
          match slotOf saved r.toNat with
          | none => readReg a r = readReg a0 r
          | some off => a.readU64 (L.savedFpAddr - BitVec.ofNat 64 off) = some (readReg a0 r)

theorem CalleeSavedOk.from {L : Layout} {saved : List (Fin 31 × Nat)} {a0 a0' a : A64.State}
    (h : CalleeSavedOk L saved a0' a) (he : ∀ r ∈ calleeSavedRegs, readReg a0' r = readReg a0 r) :
    CalleeSavedOk L saved a0 a := by
  intro r hr
  have h1 := h r hr
  have h2 := he r hr
  have hf := he A64.Reg.fp (by decide)
  have hl := he A64.Reg.lr (by decide)
  cases hfm : L.frameMode with
  | frameless => rw [hfm] at h1; exact h1.trans h2
  | leafFrame n hls =>
    rw [hfm] at h1
    dsimp only at h1 ⊢
    rw [← hf, ← hl, ← h2]
    exact h1

def CalleeSavedTrapOk (L : Layout) (a0 a : A64.State) : Prop :=
  ∀ r ∈ calleeSavedNoLr,
    match L.frameMode with
    | .frameless => readReg a r = readReg a0 r
    | .leafFrame _ _ =>
        if r == A64.Reg.fp then
          a.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
          readReg a A64.Reg.fp = L.savedFpAddr
        else
          readReg a r = readReg a0 r ∨
          ∃ addr, L.localsSpan.contains addr 8 = true ∧ a.readU64 addr = some (readReg a0 r)

theorem CalleeSavedTrapOk.from {L : Layout} {a0 a0' a : A64.State}
    (h : CalleeSavedTrapOk L a0' a) (he : ∀ r ∈ calleeSavedNoLr, readReg a0' r = readReg a0 r) :
    CalleeSavedTrapOk L a0 a := by
  intro r hr
  have h1 := h r hr
  have h2 := he r hr
  have hf := he A64.Reg.fp (by decide)
  cases hfm : L.frameMode with
  | frameless => rw [hfm] at h1; exact h1.trans h2
  | leafFrame n hls =>
    rw [hfm] at h1
    dsimp only at h1 ⊢
    rw [← hf, ← h2]
    exact h1

def CutRel (T : Ir.Types) (L : Layout) (c : Code) (f : Ir.FnId) (cs : CutSpec)
    (a0 : A64.State) (ir : Ir.State) (a : A64.State) : Prop :=
  match ir.frames with
  | [fr] =>
      fr.fn = f ∧
      fr.blk = cs.blk ∧
      fr.pos = 0 ∧
      fr.slots = [] ∧
      fr.dest = .none ∧
      a.pc = cs.pc ∧
      (L.entrySp.toNat : Int) + cs.spDelta = (a.sp.toNat : Int) ∧
      a.sp.toNat % 16 = 0 ∧
      L.Ok c ∧
      ir.mem.Ok ∧
      DisjointMem L ir.mem ∧
      CodeLoaded c a ∧
      CodeMatchesText c ir.mem ∧
      FrameMapped L a ∧
      MemAgree ir.mem a ∧
      CalleeSavedOk L cs.saved a0 a ∧
      ∀ b ∈ cs.bindings,
        CutPlaceOk T L a b ∧
        ∃ (v : Ir.Val) (w : BitVec 64),
          fr.env[b.vid]? = some v ∧
          readPlace a b.place = some w ∧
          ValRepAt b.mode T b.ty v w
  | _ => False

def EntryRel (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) : Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block),
    M.head? f = some h ∧
    M.block? f 0 = some b0 ∧
    h.variadic = false ∧
    h.altstack = false ∧
    h.hasBody = true ∧
    b0.params.map Prod.snd = h.params ∧
    Ir.slotLays M.tab.types b0 = [] ∧
    h.params.length = args.length ∧
    h.params.length ≤ 9 + L.frameMode.holes.length ∧
    (∀ t ∈ h.params, isScalarTy M.tab.types t = true) ∧
    (∀ t, h.ret = some t → isScalarTy M.tab.types t = true) ∧
    c.inBounds (readReg a0 A64.Reg.lr) 1 = false ∧
    m0.Ok ∧
    L.Ok c ∧
    DisjointMem L m0 ∧
    CodeLoaded c a0 ∧
    CodeMatchesText c m0 ∧
    Homed M.tab.target L a0 ∧
    MemAgree m0 a0 ∧
    a0.pc = c.base ∧
    a0.sp = L.entrySp ∧
    (∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val),
      h.params[k]? = some t →
      args[k]? = some v →
      ValRep M.tab.types t v (L.argWord a0 h.params.length k))

def EntryAt (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) : Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block),
    M.head? f = some h ∧
    M.block? f 0 = some b0 ∧
    h.variadic = false ∧
    h.altstack = false ∧
    h.hasBody = true ∧
    b0.params.map Prod.snd = h.params ∧
    Ir.slotLays M.tab.types b0 = [] ∧
    h.params.length = args.length ∧
    h.params.length ≤ 9 + L.frameMode.holes.length ∧
    (∀ t ∈ h.params, isScalarTy M.tab.types t = true) ∧
    (∀ t, h.ret = some t → isScalarTy M.tab.types t = true) ∧
    m0.Ok ∧
    L.Ok c ∧
    DisjointMem L m0 ∧
    CodeLoaded c a0 ∧
    CodeMatchesText c m0 ∧
    Homed M.tab.target L a0 ∧
    MemAgree m0 a0 ∧
    a0.pc = c.base ∧
    a0.sp = L.entrySp ∧
    (∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val),
      h.params[k]? = some t →
      args[k]? = some v →
      ValRep M.tab.types t v (L.argWord a0 h.params.length k))

theorem EntryRel.outside {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (h : EntryRel M f L c args m0 a0) : c.inBounds (readReg a0 A64.Reg.lr) 1 = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ho, _⟩ := h
  exact ho

theorem EntryRel.at {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (h : EntryRel M f L c args m0 a0) : EntryAt M f L c args m0 a0 := by
  obtain ⟨h, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, hr⟩ := h
  exact ⟨h, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hr⟩

def ExitRel (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (a0 : A64.State) (retVal : Option Ir.Val) (m' : Ir.Mem) (a' : A64.State) : Prop :=
  ∃ h : Ir.Head,
    M.head? f = some h ∧
    a'.pc = readReg a0 A64.Reg.lr ∧
    a'.sp = a0.sp ∧
    (∀ r ∈ calleeSavedRegs, readReg a' r = readReg a0 r) ∧
    m'.Ok ∧
    DisjointMem L m' ∧
    CodeLoaded c a' ∧
    CodeMatchesText c m' ∧
    FrameMapped L a' ∧
    MemAgree m' a' ∧
    match h.ret, retVal with
    | none, none => True
    | some t, some v => ValRep M.tab.types t v (readReg a' 0#5)
    | _, _ => False

def ExitAt (r : A64.Reg) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (a0 : A64.State) (retVal : Option Ir.Val) (m' : Ir.Mem) (a' : A64.State) : Prop :=
  ∃ h : Ir.Head,
    M.head? f = some h ∧
    a'.pc = readReg a0 A64.Reg.lr ∧
    a'.sp = a0.sp ∧
    (∀ r ∈ calleeSavedRegs, readReg a' r = readReg a0 r) ∧
    m'.Ok ∧
    DisjointMem L m' ∧
    CodeLoaded c a' ∧
    CodeMatchesText c m' ∧
    FrameMapped L a' ∧
    MemAgree m' a' ∧
    match h.ret, retVal with
    | none, none => True
    | some t, some v => ValRep M.tab.types t v (readReg a' r)
    | _, _ => False

theorem exitAt_zero {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {a0 : A64.State} {v : Option Ir.Val}
    {m : Ir.Mem} {a : A64.State} : ExitAt 0#5 M f L c a0 v m a ↔ ExitRel M f L c a0 v m a := Iff.rfl

def TrapRel (tenv : TrapEnv) (L : Layout) (c : Code) (a0 : A64.State)
    (k : Ir.TrapKind) (site : Option Nat) (m' : Ir.Mem) (aTerm : A64Term) : Prop :=
  m'.Ok ∧
  DisjointMem L m' ∧
  match aTerm with
  | .brk imm a' =>
      imm = BitVec.ofNat 16 (0x100 + trapKindCode k) ∧
      tenv.siteAt a'.pc = some (k, site) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .udf imm a' =>
      imm = 0#16 ∧
      tenv.siteAt a'.pc = some (k, site) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .callTrap handlerPc kBv siteBv a' =>
      tenv.handlerPc = some handlerPc ∧
      a'.pc = handlerPc ∧
      kBv = BitVec.ofNat 32 (trapKindCode k) ∧
      a'.readGpr 0#5 .w = kBv.setWidth 64 ∧
      a'.readGpr 1#5 .w = siteBv.setWidth 64 ∧
      (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a'.sp.toNat : Int) ∧
      CalleeSavedTrapOk L a0 a' ∧
      (∃ s : Nat, site = some s ∧ s < 2 ^ 32 ∧ siteBv = BitVec.ofNat 32 s) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .ret _ => False

def FillAgreesAt (M : Ir.Module) (s : Ir.State) (a : A64.State) (fill : Ir.Raw) : Prop :=
  match s.frames with
  | fr :: _ =>
      match M.block? fr.fn fr.blk with
      | some b =>
          match b.insts[fr.pos]? with
          | some i =>
              if i.op == .load then
                let addr := (Ir.opnd {
                  fnAddr := fun _ => 0#64
                  fnAt := fun _ => none
                  strAddr := fun _ => 0#64
                  staticAddr := fun _ => 0#64
                  table := fun _ => 0#64
                  pure := fun _ _ _ => fun _ => 0
                  trap := fun _ _ _ => none
                  other := fun _ _ _ => fun _ => 0
                } M.tab fr.env (i.args.getD 0 (.int 0 none))).word
                let sz := (M.tab.types.lay (i.ty.getD 0)).size
                ∀ j : Nat, j < sz →
                  s.mem.byte (addr + BitVec.ofNat 64 j) = none →
                  ∃ bv : BitVec 8, a.mem (addr + BitVec.ofNat 64 j) = some bv ∧
                    fill j = UInt8.ofNat bv.toNat
              else True
          | none => True
      | none => True
  | [] => True

def AllLoadedBytesInit (M : Ir.Module) (s : Ir.State) : Prop :=
  match s.frames with
  | fr :: _ =>
      match M.block? fr.fn fr.blk with
      | some b =>
          match b.insts[fr.pos]? with
          | some i =>
              if i.op == .load then
                let addr := (Ir.opnd {
                  fnAddr := fun _ => 0#64
                  fnAt := fun _ => none
                  strAddr := fun _ => 0#64
                  staticAddr := fun _ => 0#64
                  table := fun _ => 0#64
                  pure := fun _ _ _ => fun _ => 0
                  trap := fun _ _ _ => none
                  other := fun _ _ _ => fun _ => 0
                } M.tab fr.env (i.args.getD 0 (.int 0 none))).word
                let sz := (M.tab.types.lay (i.ty.getD 0)).size
                ∀ j : Nat, j < sz →
                  (s.mem.byte (addr + BitVec.ofNat 64 j)).isSome = true
              else if i.op == .threadBlock && M.tab.selfThread then
                ∀ j : Nat, j < (M.tab.types.lay (i.ty.getD 0)).size →
                  (s.mem.byte (s.mem.thread + BitVec.ofNat 64 j)).isSome = true
              else True
          | none => True
      | none => True
  | [] => True

def IrStepInit (W : Ir.World) (M : Ir.Module) (s s' : Ir.State) : Prop :=
  AllLoadedBytesInit M s ∧ ∃ c, Ir.step W.toFixed M c s = .next s'

inductive IrRunsInit (W : Ir.World) (M : Ir.Module) : Ir.State → Ir.State → Prop where
  | here (s : Ir.State) : IrRunsInit W M s s
  | more {s s' s'' : Ir.State} :
      IrStepInit W M s s' → IrRunsInit W M s' s'' → IrRunsInit W M s s''

def IrEndsInit (W : Ir.World) (M : Ir.Module) (s : Ir.State) (e : Ir.End) : Prop :=
  ∃ s' c, IrRunsInit W M s s' ∧ AllLoadedBytesInit M s' ∧ Ir.step W.toFixed M c s' = .fin e

end A64Leaf

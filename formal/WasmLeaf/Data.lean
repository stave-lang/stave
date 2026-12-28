import IrRun.Image
import IrRun.Patch
import WasmLeaf.Meets

set_option autoImplicit false

namespace Wasm

def Module.memory0 (M : Module) : Memory :=
  M.data.foldl (fun m d => m.put d.offset.toNat d.bytes.data.toList) ⟨∅, (M.memory.map (·.min)).getD 0⟩

def Module.global0 (g : Global) : Option Value :=
  match g.type, g.init with
  | .i32, .i32Const v => some (.i32 v)
  | .i64, .i64Const v => some (.i64 v)
  | .f32, .f32Const v => some (.f32 v)
  | .f64, .f64Const v => some (.f64 v)
  | _, _ => none

def Module.globals0 (M : Module) : Option (List Value) := M.globals.mapM Module.global0

def Module.dataInside (M : Module) : Bool :=
  M.data.all fun d => decide (d.offset.toNat + d.bytes.size ≤ (M.memory.map (·.min)).getD 0 * pageSize)

end Wasm

namespace WasmLeaf

open Ir (Region Piece Mem Tables)

def fixed (P : Prog) : Ir.Fixed :=
  { Ir.fixU with
    strAddr := fun i => BitVec.ofNat 64 ((P.strs i).getD 0)
    staticAddr := fun i => BitVec.ofNat 64 ((P.statics i).getD 0) }

def strPieces (P : Prog) (T : Tables) : List Piece :=
  T.strs.toList.zipIdx.filterMap fun s => (P.strs s.2).map fun a => ⟨BitVec.ofNat 64 a, .text, s.1⟩

def room (T : Tables) (s : Ir.Static) : Nat := max 1 (T.types.lay s.ty).size

def staticPieces (P : Prog) (T : Tables) : List Piece :=
  T.statics.toList.zipIdx.filterMap fun s => (P.statics s.2).map fun a =>
    ⟨BitVec.ofNat 64 a, .static, s.1.image (fixed P) (room T s.1)⟩

def noSites : List UInt8 := Ir.siteTable [] (fun _ => 0) fun _ => 0

def sitePiece (P : Prog) : List Piece :=
  match P.tables .site with
  | some a => [⟨BitVec.ofNat 64 a, .text, noSites⟩]
  | none => []

def pieces (P : Prog) (T : Tables) : List Piece := strPieces P T ++ (sitePiece P ++ staticPieces P T)

def same (g : Wasm.Memory) : Nat → List UInt8 → Bool
  | _, [] => true
  | a, b :: bs => g.get a == b && same g (a + 1) bs

def holds (g : Wasm.Memory) (p : Piece) : Bool :=
  decide (p.base.toNat + p.data.length ≤ g.size) && same g p.base.toNat p.data

def knows (P : Prog) (s : Ir.Static) : Bool := s.refs.all fun r =>
  match r.target with
  | .inl i => (P.strs i).isSome
  | .inr i => (P.statics i).isSome

def dataOk (P : Prog) (T : Tables) : Bool :=
  let g := P.mod.memory0
  let ps := pieces P T
  P.mod.dataInside && decide (P.hi ≤ g.size) && decide (g.size ≤ 2 ^ 32) && Ir.ordered P.hi ps && ps.all (holds g) &&
    T.statics.toList.zipIdx.all fun s => (P.statics s.2).isNone || knows P s.1

theorem same_get {g : Wasm.Memory} (bs : List UInt8) : ∀ (a k : Nat) (b : UInt8), same g a bs = true → bs[k]? = some b →
    g.get (a + k) = b := by
  induction bs with
  | nil => intro a k b _ h; simp at h
  | cons c bs ih =>
    intro a k b h hk
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => rw [List.getElem?_cons_zero] at hk; exact h.1.trans (Option.some.inj hk)
    | succ k =>
      rw [List.getElem?_cons_succ] at hk
      have := ih (a + 1) k b h.2 hk
      rwa [show a + 1 + k = a + (k + 1) by omega] at this

theorem holds_fn {g : Wasm.Memory} {p : Piece} (h : holds g p = true) (hg : g.size ≤ 2 ^ 32) {k : Nat} {b : UInt8}
    (hk : p.data[k]? = some b) : g.fn (p.base + BitVec.ofNat 64 k) = some (BitVec.ofNat 8 b.toNat) := by
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at h
  have hl : k < p.data.length := (List.getElem?_eq_some_iff.mp hk).1
  have ht : (p.base + BitVec.ofNat 64 k).toNat = p.base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold Wasm.Memory.fn
  rw [ht, ite_eq_left (by omega), same_get p.data _ k b h.2 hk]

theorem image_from : ∀ (ps : List Piece) (r : Region), r ∈ (Ir.image ps).live →
    ∃ p ∈ ps, p.data ≠ [] ∧ r = ⟨p.base, p.data.length, p.kind⟩
  | [], r, h => by simp [Ir.image] at h
  | p :: ps, r, h => by
    simp only [Ir.image, Piece.lay] at h
    split at h
    · obtain ⟨q, hq, e⟩ := image_from ps r h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · rename_i hp
      have h' : r ∈ ⟨p.base, p.data.length, p.kind⟩ :: (Ir.image ps).live := by split at h <;> exact h
      rcases List.mem_cons.mp h' with rfl | h'
      · exact ⟨p, List.mem_cons_self, hp, rfl⟩
      · obtain ⟨q, hq, e⟩ := image_from ps r h'
        exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem image_agree {lo : Nat} {ps : List Piece} {g : Wasm.Memory} (ho : Ir.ordered lo ps = true)
    (hh : ps.all (holds g) = true) (hg : g.size ≤ 2 ^ 32) : Agree (Ir.image ps) g := by
  have L := Ir.image_laid ps lo ho
  intro r hr i hi
  obtain ⟨p, hp, _, rfl⟩ := image_from ps r hr
  have hi : i < p.data.length := hi
  have hk : p.data[i]? = some p.data[i] := List.getElem?_eq_getElem hi
  have hf := holds_fn (List.all_eq_true.mp hh p hp) hg hk
  refine ⟨⟨_, hf⟩, fun b hb => ?_⟩
  have hb' := L.byte p hp i _ hk
  rw [show (⟨p.base, p.data.length, p.kind⟩ : Region).base = p.base from rfl] at hb
  rw [hb'] at hb
  cases hb
  exact hf

structure Loaded (P : Prog) (W : Ir.World) (T : Tables) (m : Mem) : Prop where
  strs : ∀ i s a, T.strs[i]? = some s → P.strs i = some a → s ≠ [] →
    (⟨W.strAddr i, s.length, .text⟩ : Region) ∈ m.live ∧
    ∀ k b, s[k]? = some b → m.byte (W.strAddr i + BitVec.ofNat 64 k) = some b
  statics : ∀ i s a, T.statics[i]? = some s → P.statics i = some a →
    (⟨W.staticAddr i, max 1 (T.types.lay s.ty).size, .static⟩ : Region) ∈ m.live ∧
    ∀ k < (T.types.lay s.ty).size, m.byte (W.staticAddr i + BitVec.ofNat 64 k) = some (s.start W.toFixed k)
  site : ∀ a, P.tables .site = some a → m.Holds (W.table .site) noSites

theorem word_congr {P : Prog} {W : Ir.World} (hW : Placed P W) {s : Ir.Static} (hs : knows P s = true) {r : Ir.Ref}
    (hr : r ∈ s.refs) : Ir.Static.word (fixed P) r = Ir.Static.word W.toFixed r := by
  have h := List.all_eq_true.mp hs r hr
  unfold Ir.Static.word
  cases ht : r.target with
  | inl i =>
    rw [ht] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    simp only [fixed, ha, Option.getD_some, hW.strs i a ha]
  | inr i =>
    rw [ht] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    simp only [fixed, ha, Option.getD_some, hW.statics i a ha]

theorem image_congr {P : Prog} {W : Ir.World} (hW : Placed P W) {s : Ir.Static} (hs : knows P s = true) (n : Nat) :
    s.image (fixed P) n = s.image W.toFixed n := by
  unfold Ir.Static.image
  rw [List.map_congr_left fun r hr => by rw [word_congr hW hs hr]]

theorem str_piece {P : Prog} {T : Tables} {i a : Nat} {s : List UInt8} (hs : T.strs[i]? = some s) (ha : P.strs i = some a) :
    (⟨BitVec.ofNat 64 a, .text, s⟩ : Piece) ∈ pieces P T := by
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, i), ?_, ?_⟩)
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)
  · simp only [ha, Option.map_some]

theorem static_piece {P : Prog} {T : Tables} {i a : Nat} {s : Ir.Static} (hs : T.statics[i]? = some s)
    (ha : P.statics i = some a) :
    (⟨BitVec.ofNat 64 a, .static, s.image (fixed P) (room T s)⟩ : Piece) ∈ pieces P T := by
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨(s, i), ?_, ?_⟩))
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)
  · simp only [ha, Option.map_some]

theorem dataOk_loads {P : Prog} {W : Ir.World} {T : Tables} {top : Nat} (h : dataOk P T = true) (hW : Placed P W)
    (ht : top ≤ P.hi) : MemOk P top (Ir.image (pieces P T)) P.mod.memory0 ∧ Loaded P W T (Ir.image (pieces P T)) := by
  simp only [dataOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have L := Ir.image_laid _ _ h3
  have A := image_agree h3 h4 h2
  refine ⟨⟨L.ok, A, ⟨h1, h2⟩, fun r hr => ?_⟩, ⟨fun i s a hs ha hn => ?_, fun i s a hs ha => ?_, fun a ha => ?_⟩⟩
  · have h6 := L.low r hr
    obtain ⟨p, _, h7, rfl⟩ := image_from _ _ hr
    exact ⟨Nat.le_trans ht h6, A.inside L.ok hr (List.length_pos_iff.mpr h7)⟩
  · have hp := str_piece hs ha
    rw [hW.strs i a ha]
    exact ⟨L.live _ hp hn, L.byte _ hp⟩
  · have hp := static_piece hs ha
    have hk : knows P s = true := by
      have := List.all_eq_true.mp h5 (s, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs))
      simpa [ha] using this
    rw [image_congr hW hk, Ir.Static.image_eq] at hp
    rw [hW.statics i a ha]
    have hl : ((List.range (room T s)).map (s.start W.toFixed)).length = room T s := by
      rw [List.length_map, List.length_range]
    have hr : 0 < room T s := by unfold room; omega
    have h6 := L.live _ hp (fun he => by simp only at he; rw [he] at hl; simp at hl; omega)
    simp only [hl] at h6
    refine ⟨h6, fun k hk => L.byte _ hp k _ ?_⟩
    simp only
    rw [List.getElem?_map, List.getElem?_range (by unfold room; omega)]
    rfl
  · rw [hW.tables _ a ha]
    refine L.holds (p := ⟨BitVec.ofNat 64 a, .text, noSites⟩) ?_
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    unfold sitePiece
    rw [ha]
    exact List.mem_singleton.mpr rfl

def stackOk (P : Prog) : Bool :=
  decide (P.hi < 2 ^ 32) && decide (P.lo + 0x100000 ≤ P.hi) && decide (P.hi % 16 = 0) &&
    decide (P.mod.globals = [⟨.i32, true, .i32Const (BitVec.ofNat 32 P.hi)⟩]) &&
    decide (P.mod.data.map (·.offset.toNat) = [P.hi])

theorem stackOk_start {P : Prog} (h : stackOk P = true) : ∃ gs, P.mod.globals0 = some gs ∧ ∀ a : Wasm.State,
    a.globals = gs → sp a = P.hi ∧ sp a % 16 = 0 ∧ P.lo ≤ sp a ∧ sp a ≤ P.hi ∧ ∃ v gs, a.globals = .i32 v :: gs := by
  simp only [stackOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := h
  refine ⟨[.i32 (BitVec.ofNat 32 P.hi)], by unfold Wasm.Module.globals0; rw [h4]; rfl, fun a ha => ?_⟩
  have e : sp a = P.hi := by
    unfold sp Wasm.State.sp?
    rw [ha]
    show (BitVec.ofNat 32 P.hi).toNat = P.hi
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h1
  exact ⟨e, e ▸ h3, e ▸ Nat.le_trans (Nat.le_add_right _ _) h2, Nat.le_of_eq e, _, _, ha⟩

theorem start_enter {P : Prog} {W : Ir.World} {T : Tables} {a : Wasm.State} (hs : stackOk P = true) (hd : dataOk P T = true)
    (hW : Placed P W) (hm : a.mem = P.mod.memory0) (hg : P.mod.globals0 = some a.globals) :
    (∃ v gs, a.globals = .i32 v :: gs) ∧ sp a % 16 = 0 ∧ P.lo ≤ sp a ∧ sp a ≤ P.hi ∧
      MemOk P (sp a) (Ir.image (pieces P T)) a.mem ∧ Loaded P W T (Ir.image (pieces P T)) := by
  obtain ⟨gs, h1, h2⟩ := stackOk_start hs
  rw [hg] at h1
  obtain ⟨_, h3, h4, h5, h6⟩ := h2 a (Option.some.inj h1)
  obtain ⟨h7, h8⟩ := dataOk_loads hd hW h5
  exact ⟨h6, h3, h4, h5, hm ▸ h7, h8⟩

def slotsOk (P : Prog) (n : Nat) (target : Ir.FnId → Nat → Bool) : Bool :=
  (List.range n).all fun f => match P.slots f with
    | none => true
    | some k => decide (0 < k) && decide (k < P.mod.tableSize) && ((P.mod.slot k).any (target f)) &&
      (List.range n).all fun g => g == f || P.slots g != some k

theorem slotsOk_at {P : Prog} {n : Nat} {target : Ir.FnId → Nat → Bool} (h : slotsOk P n target = true) {f k : Nat}
    (hf : f < n) (hk : P.slots f = some k) : 0 < k ∧ k < P.mod.tableSize ∧ (∃ w, P.mod.slot k = some w ∧ target f w = true) ∧
      ∀ g < n, P.slots g = some k → g = f := by
  have := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  rw [hk] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, ?_, fun g hg e => ?_⟩
  · cases hw : P.mod.slot k with
    | none => rw [hw] at h3; cases h3
    | some w => rw [hw] at h3; exact ⟨w, rfl, h3⟩
  · have := List.all_eq_true.mp h4 g (List.mem_range.mpr hg)
    rw [e] at this
    simpa using this

def silent : Ir.World where
  toFixed := Ir.quiet.toFixed
  outside o as m r seen m' := o ≠ .sys .wasmUnreachable ∧ Ir.quiet.outside o as m r seen m'
  less := fun ⟨h0, h⟩ k =>
    have ⟨n, h1, h2⟩ := Ir.quiet.less h k
    ⟨n, ⟨h0, h1⟩, h2⟩
  slots := fun h => Ir.quiet.slots h.2
  ok := fun h => Ir.quiet.ok h.2

theorem placed_world (P : Prog) (n : Nat) (target : Ir.FnId → Nat → Bool) (h : slotsOk P n target = true)
    (hs : P.mod.tableSize ≤ 2 ^ 32) :
    ∃ W : Ir.World, Placed P W ∧ ∀ f < n, (P.slots f).isSome = true → W.fnAt (W.fnAddr f) = some f := by
  let F : Ir.Fixed := { fixed P with
    fnAddr := fun f => BitVec.ofNat 64 ((P.slots f).getD 0)
    fnAt := fun a => (List.range n).find? fun f => P.slots f == some a.toNat
    table := fun t => BitVec.ofNat 64 ((P.tables t).getD 0) }
  refine ⟨{ silent with toFixed := F }, ⟨?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ h => h.1 rfl⟩, ?_⟩
  · intro i a ha; show BitVec.ofNat 64 ((P.strs i).getD 0) = _; rw [ha]; rfl
  · intro i a ha; show BitVec.ofNat 64 ((P.statics i).getD 0) = _; rw [ha]; rfl
  · intro t a ha; show BitVec.ofNat 64 ((P.tables t).getD 0) = _; rw [ha]; rfl
  · intro f k hk; show BitVec.ofNat 64 ((P.slots f).getD 0) = _; rw [hk]; rfl
  · intro a f hf
    have hf : (List.range n).find? (fun f => P.slots f == some a.toNat) = some f := hf
    refine ⟨a.toNat, by simpa using List.find?_some hf, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  · intro f hf hi
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨_, h2, _, h4⟩ := slotsOk_at h hf hk
    show (List.range n).find? (fun g => P.slots g == some (BitVec.ofNat 64 ((P.slots f).getD 0)).toNat) = some f
    have e : (BitVec.ofNat 64 ((P.slots f).getD 0)).toNat = k := by
      rw [hk, Option.getD_some, BitVec.toNat_ofNat]; omega
    rw [e]
    cases hq : (List.range n).find? fun g => P.slots g == some k with
    | none =>
      have := List.find?_eq_none.mp hq f (List.mem_range.mpr hf)
      simp [hk] at this
    | some g =>
      have h5 := List.find?_some hq
      have h6 := List.mem_range.mp (List.mem_of_find?_eq_some hq)
      rw [h4 g h6 (by simpa using h5)]

end WasmLeaf

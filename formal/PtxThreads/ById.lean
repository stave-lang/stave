import PtxThreads.Tour
import PtxThreads.Grid
import Ptx.Good

namespace PtxThreads.Kernel.ById

open Ptx

abbrev rd (i : Nat) : Reg := ⟨.b64, i⟩
abbrev r0 : Reg := ⟨.b32, 0⟩

def fn : Func where
  head := { kind := .entry, visible := true, name := "byid", rets := [], params := [{ ty := .u64, name := "p" }] }
  regs := [(.b32, 1), (.b64, 3)]
  vars := []
  body := #[
    .instr none (.ld none .param .u64 [rd 0] { base := .sym "p" }),
    .instr none (.mov .u32 r0 (.sreg .tidX)),
    .instr none (.barSync (.imm (.dec 0)) none),
    .instr none (.cvt none .u64 .u32 (rd 1) (.reg r0)),
    .instr none (.tern .madLo .u64 (rd 2) (.reg (rd 1)) (.imm (.dec 4)) (.reg (rd 0))),
    .instr none (.st none .glob .u32 { base := .reg (rd 2) } [.reg r0]),
    .instr none .ret]

def mod : Module := { major := 7, minor := 1, target := "sm_86", addressSize := 64, items := [.define fn] }

theorem reads : Ptx.read (Ptx.print mod) = .ok mod := Ptx.read_print mod (by decide +kernel)

def put (r : Reg) (v : BitVec 64) (R : Reg → Option (BitVec 64)) : Reg → Option (BitVec 64) :=
  fun q => if q = r then some (keep r.cls.bits v) else R q

structure Given where
  p : Mem
  d : BitVec 64
  load : p.load 0#64 8 = some d

def slot (g : Given) (i : Nat) : BitVec 64 := g.d + BitVec.ofNat 64 (4 * i)

def regs (g : Given) (i : Nat) : Nat → Reg → Option (BitVec 64)
  | 0 => fun _ => none
  | 1 => put (rd 0) g.d (fun _ => none)
  | 2 | 3 => put r0 (BitVec.ofNat 64 i) (put (rd 0) g.d (fun _ => none))
  | 4 => put (rd 1) (BitVec.ofNat 64 i) (put r0 (BitVec.ofNat 64 i) (put (rd 0) g.d (fun _ => none)))
  | _ => put (rd 2) (slot g i) (put (rd 1) (BitVec.ofNat 64 i) (put r0 (BitVec.ofNat 64 i) (put (rd 0) g.d (fun _ => none))))

def at_ (g : Given) (i pc : Nat) : Thread where
  fn := fn
  pc := pc
  regs := regs g i pc
  param s := if s = "p" then some g.p else none
  sreg r := if r = .tidX then some (BitVec.ofNat 64 i) else none

variable (e : Env) (g : Given) (i : Nat) (c : Common)

theorem step0 : step e (on (at_ g i 0) c) = .next (on (at_ g i 1) c) := by
  have h : loads g.p .u64 0#64 1 = some [g.d] := by
    simp [loads, Ty.bytes, Ty.bits, g.load, Ty.ext, Ty.signed, keep]
  refine step_next ?_
  show execLd e (on (at_ g i 0) c) .param .u64 [rd 0] { base := .sym "p" } = _
  unfold execLd
  show (match loads g.p .u64 0#64 1 with | none => _ | some vs => _) = _
  rw [h]
  rfl

theorem step1 : step e (on (at_ g i 1) c) = .next (on (at_ g i 2) c) := rfl

theorem step2 : step e (on (at_ g i 2) c) = .ask (.barSync 0#32 none) (on (at_ g i 2) c) := rfl

theorem step3 (h : i < 2 ^ 32) : step e (on (at_ g i 3) c) = .next (on (at_ g i 4) c) := by
  have hv : Ty.u64.ext (Ty.u32.ext (keep 32 (keep 32 (BitVec.ofNat 64 i)))) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [Ty.ext, Ty.signed, Ty.bits, keep, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  exact congrArg (fun v => Out.next (on { at_ g i 4 with regs := put (rd 1) v (regs g i 3) } c)) hv

theorem step4 : step e (on (at_ g i 4) c) = .next (on (at_ g i 5) c) := by
  have hv : Ty.u64.ext (keep 64 (keep 64 (BitVec.ofNat 64 i)) * 4#64 + keep 64 (keep 64 g.d)) = slot g i := by
    simp only [Ty.ext, Ty.signed, Ty.bits, keep_64, Bool.false_eq_true, ite_false, slot]
    rw [BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  exact congrArg (fun v => Out.next (on { at_ g i 5 with regs := put (rd 2) v (regs g i 4) } c)) hv

theorem place5 (h : (slot g i).toNat % 4 = 0) :
    place e (on (at_ g i 5) c) .glob { base := .reg (rd 2) } 4 = .ok (.space .glob (slot g i)) := by
  have hw : keep 64 (keep 64 (slot g i)) + BitVec.ofNat 64 0 = slot g i := by
    rw [keep_64, keep_64]; exact BitVec.add_zero _
  have ha : Ptx.aligned (slot g i) 4 = true := by unfold Ptx.aligned; rw [h]; rfl
  exact (congrArg (fun w => if Ptx.aligned w 4 then Except.ok (Place.space .glob w) else Except.error (Why.align .glob w 4)) hw).trans
    (ite_eq_left ha)

theorem step5 (h : (slot g i).toNat % 4 = 0) : step e (on (at_ g i 5) c) =
    match c.glob.store (slot g i) 4 (keep 32 (keep 32 (BitVec.ofNat 64 i))) with
    | none => .stuck (.noByte .glob (slot g i))
    | some m => .next (on (at_ g i 6) { c with glob := m }) := by
  have k := st_common (e := e) (t := at_ g i 5) (c := c) (sp := .glob) (ty := .u32) (a := { base := .reg (rd 2) })
    (os := [.reg r0]) (vs := [keep 32 (keep 32 (BitVec.ofNat 64 i))]) rfl (place5 e g i c h) rfl
  refine Eq.trans (show step e (on (at_ g i 5) c) = execSt e (on (at_ g i 5) c) .glob .u32 { base := .reg (rd 2) } [.reg r0] from
      go_live (i := .st none .glob .u32 { base := .reg (rd 2) } [.reg r0]) rfl rfl)
    (k.trans ?_)
  show (match (c.glob.store (slot g i) 4 (keep 32 (keep 32 (BitVec.ofNat 64 i)))).bind some with | none => _ | some m => _) = _
  cases c.glob.store (slot g i) 4 (keep 32 (keep 32 (BitVec.ofNat 64 i))) <;> rfl

theorem step6 : step e (on (at_ g i 6) c) = .ret (on (at_ g i 6) c) := rfl

theorem no_touch {k : Nat} (h : k ≤ 6) (h5 : k ≠ 5) : touch e (at_ g i k) = none := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem touch5 (h : (slot g i).toNat % 4 = 0) : touch e (at_ g i 5) = some ⟨.wr, .glob, slot g i, 4⟩ := by
  show access e (on (at_ g i 5) dummy) (.st none .glob .u32 { base := .reg (rd 2) } [.reg r0]) = _
  unfold access
  rw [show Ty.u32.bytes * [Opnd.reg r0].length = 4 from rfl, place5 e g i dummy h]
  rfl

variable {n : Nat} (Y : Layout n)

structure Sizes (g : Given) (n : Nat) : Prop where
  whole : g.d.toNat % 4 = 0
  room : g.d.toNat + 4 * n ≤ 2 ^ 64
  small : n ≤ 2 ^ 32

theorem Sizes.at_ {g : Given} (h : Sizes g n) (i : Fin n) : (slot g i).toNat = g.d.toNat + 4 * i.val := by
  have := h.room
  have := i.isLt
  simp only [slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Sizes.aligned {g : Given} (h : Sizes g n) (i : Fin n) : (slot g i).toNat % 4 = 0 := by
  have := h.whole
  rw [h.at_]; omega

theorem Sizes.apart {g : Given} (h : Sizes g n) {i j : Fin n} {k k' : Nat} (hk : k < 4) (hk' : k' < 4)
    (e : slot g i + BitVec.ofNat 64 k = slot g j + BitVec.ofNat 64 k') : i = j := by
  have e := congrArg BitVec.toNat e
  have := h.room
  have := h.whole
  have := i.isLt
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h.at_] at e
  apply Fin.ext
  omega

def owned (hs : Sizes g n) : (Y.core e).Owned where
  mine i x := ∃ k, k < 4 ∧ x = .glob (slot g i + BitVec.ofNat 64 k)
  ok i l := ∃ k, k ≤ 6 ∧ l = (i, at_ g i k)
  apart := by
    rintro i j x ne ⟨k, hk, rfl⟩ ⟨k', hk', e⟩
    injection e with e
    exact ne (hs.apart hk hk' e)
  writes := by
    rintro i l x ⟨k, hk, rfl⟩ hw
    by_cases h5 : k = 5
    · subst h5
      cases x with
      | glob a =>
        obtain ⟨ac, h1, _, _, k, h3, h4⟩ := hw
        rw [touch5 e g i (hs.aligned i)] at h1
        cases h1
        exact ⟨k, h3, by rw [h4]⟩
      | shared b a =>
        obtain ⟨_, ac, h1, _, h2, _⟩ := hw
        rw [touch5 e g i (hs.aligned i)] at h1
        cases h1; cases h2
    · cases x with
      | glob a => obtain ⟨ac, h1, _⟩ := hw; rw [no_touch e g i hk h5] at h1; cases h1
      | shared b a => obtain ⟨_, ac, h1, _⟩ := hw; rw [no_touch e g i hk h5] at h1; cases h1
  reads := by
    rintro i l x ⟨k, hk, rfl⟩ hw
    exfalso
    have no : ∀ sp a, ¬ Reads e (at_ g i k) sp a := by
      rintro sp a ⟨ac, h1, h2, _⟩
      by_cases h5 : k = 5
      · subst h5; rw [touch5 e g i (hs.aligned i)] at h1; cases h1; exact h2 rfl
      · rw [no_touch e g i hk h5] at h1; cases h1
    cases x with
    | glob a => exact no _ _ hw
    | shared b a => exact no _ _ hw.2
  step := by
    rintro i l l' m m' ⟨k, hk, rfl⟩ h
    replace h : Y.own e (i, at_ g i k) m = some (l', m') := h
    unfold Layout.own at h
    obtain ⟨⟨t1, c1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    have lt : i.val < 2 ^ 32 := Nat.lt_of_lt_of_le i.isLt hs.small
    unfold act at h1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [step0] at h1; cases h1; exact ⟨1, by decide, rfl⟩
    · rw [step1] at h1; cases h1; exact ⟨2, by decide, rfl⟩
    · rw [step2] at h1; cases h1
    · rw [step3 e g i _ lt] at h1; cases h1; exact ⟨4, by decide, rfl⟩
    · rw [step4] at h1; cases h1; exact ⟨5, by decide, rfl⟩
    · rw [step5 e g i _ (hs.aligned i)] at h1
      split at h1
      · rename_i s hs'
        split at hs'
        · cases hs'
        · cases hs'; cases h1; exact ⟨6, by decide, rfl⟩
      · rename_i hs'; split at hs' <;> cases hs'
      · cases h1
    · rw [step6] at h1; cases h1
  take := by
    rintro i l l' w ⟨k, hk, rfl⟩ h
    replace h : Layout.take e (i, at_ g i k) w = some l' := h
    have lt : i.val < 2 ^ 32 := Nat.lt_of_lt_of_le i.isLt hs.small
    unfold Layout.take at h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [step0] at h; cases h
    · rw [step1] at h; cases h
    · rw [step2] at h
      cases w <;> cases h
      exact ⟨3, by decide, rfl⟩
    · rw [step3 e g i _ lt] at h; cases h
    · rw [step4] at h; cases h
    · rw [step5 e g i _ (hs.aligned i)] at h
      split at h
      · rename_i hs'; split at hs' <;> cases hs'
      · cases h
    · rw [step6] at h; cases h

theorem fixed (hs : Sizes g n) : Core.Fixed (owned e g Y hs) bars := by
  rintro i l r ⟨k, hk, rfl⟩ v ws a ha
  obtain ⟨q, s, h1, h2⟩ := (Y.view_ask dummy).1 v
  have lt : i.val < 2 ^ 32 := Nat.lt_of_lt_of_le i.isLt hs.small
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step0] at h1; cases h1
  · rw [step1] at h1; cases h1
  · rw [step2] at h1; cases h1; cases h2; exact ha
  · rw [step3 e g i _ lt] at h1; cases h1
  · rw [step4] at h1; cases h1
  · rw [step5 e g i _ (hs.aligned i)] at h1; split at h1 <;> cases h1
  · rw [step6] at h1; cases h1

theorem by_id (hs : Sizes g n) {m : Bytes} (hm : ∀ i : Fin n, (sees 0 m).glob.fits (slot g i) 4 = true)
    {ks : List (Lab n)} {c : Block (Y.core e).machine}
    (h : Run (Y.core e).machine ⟨fun i => some (i, at_ g i 0), m⟩ ks c) (fc : Final c) :
    (∀ i : Fin n, (sees 0 c.mem).glob.load (slot g i) 4 = some (BitVec.ofNat 64 i)) ∧
      ∀ x, (∀ i : Fin n, ∀ k < 4, x ≠ .glob (slot g i + BitVec.ofNat 64 k)) → c.mem x = m x := by
  have start : (owned e g Y hs).All ⟨fun i => some (i, at_ g i 0), m⟩ := by
    intro i l t; cases t; exact ⟨0, by decide, rfl⟩
  refine ⟨fun i => ?_, fun x hx => Core.unowned_mem _ h start (fun i => by rintro ⟨k, hk, e⟩; exact hx i k hk e)⟩
  have lt : i.val < 2 ^ 32 := Nat.lt_of_lt_of_le i.isLt hs.small
  let w := keep 32 (keep 32 (BitVec.ofNat 64 i))
  have hw : w = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, keep, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  let c0 := sees (Y.block i) m
  let m1 := c0.glob.put (slot g i) 4 w
  have st : c0.glob.store (slot g i) 4 w = some m1 := ite_eq_left (hm i)
  have s5 : step e (on (at_ g i 5) c0) = .next (on (at_ g i 6) { c0 with glob := m1 }) := by
    rw [step5 e g i _ (hs.aligned i), st]
  have go : ∀ {t t' : Thread} {c c' : Common} {u : State}, step e (on t c) = .next (on t' c') →
      Walk e Y.size (on t' c') u → Walk e Y.size (on t c) u := by
    intro t t' c c' u h k
    refine .own (t := t') (c := c') ?_ k
    show act e t c = _
    unfold act; rw [h]; rfl
  have walk : Walk e Y.size (on (at_ g i 0) c0) (on (at_ g i 6) { c0 with glob := m1 }) :=
    go (step0 ..) (go (step1 ..) (.bar (step2 ..) (fun _ h => by cases h) rfl
      (go (step3 e g i _ lt) (go (step4 ..) (go s5 .here)))))
  have k := (Y.launch_alone e (owned e g Y hs) (fixed e g Y hs) h fc start rfl walk ⟨_, .inr (step6 ..)⟩).1
  have tidy : Tidy m1 := store_tidy (neat_sees _ _).1 st
  have al : Alike (Span (slot g i) 4) m1 (sees 0 c.mem).glob := by
    rintro x ⟨a, ha, rfl⟩
    have e1 := k (slot g i + BitVec.ofNat 64 a) (by
      rintro j ne ⟨b, hb, e⟩
      injection e with e
      exact ne (hs.apart ha hb e).symm)
    have e2 : (sees 0 c.mem).glob.mapped _ = (spots (cell m1)).mapped _ := congrArg Option.isSome e1
    have e3 : (sees 0 c.mem).glob.byte _ = (spots (cell m1)).byte _ := congrArg Option.join e1
    rw [spots_cell tidy] at e2 e3
    exact ⟨e2, e3⟩
  rw [load_alike al (fun x hx => hx), Mem.load_store (by decide) st, hw]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [keep, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem by_id_ends (hs : Sizes g n) {m : Bytes} (hm : ∀ i : Fin n, (sees 0 m).glob.fits (slot g i) 4 = true) :
    ∃ ls f, Run (Y.core e).machine ⟨fun i => some (i, at_ g i 0), m⟩ ls f ∧ Final f ∧
      ∀ js c, Run (Y.core e).machine ⟨fun i => some (i, at_ g i 0), m⟩ js c → js.length ≤ ls.length ∧
        (Final c ∨ ∃ a c', Step (Y.core e).machine c a c') ∧ (Final c → c.mem = f.mem) := by
  refine Y.launch_total e (owned e g Y hs) (fun i => ⟨0, by decide, rfl⟩)
    (ks := fun i => [⟨Y.blockOf i, true, .bar "byid" 2 0#32⟩]) (k := fun _ => 6) (fun i => ?_) (fun i j h => ?_)
  · have lt : i.val < 2 ^ 32 := Nat.lt_of_lt_of_le i.isLt hs.small
    have s5 := step5 e g i (sees (Y.block i) m) (hs.aligned i)
    have st : (sees (Y.block i) m).glob.store (slot g i) 4 (keep 32 (keep 32 (BitVec.ofNat 64 i))) = some _ :=
      ite_eq_left (hm i)
    rw [st] at s5
    exact .next (step0 ..) (.next (step1 ..) (.bar (step2 ..) (fun _ h => by cases h)
      (.next (step3 e g i _ lt) (.next (step4 ..) (.next s5 (.done (.inr (step6 ..))))))))
  · have : Y.blockOf i = Y.blockOf j := by funext x; simp [Layout.blockOf, h]
    simp [this]

end PtxThreads.Kernel.ById

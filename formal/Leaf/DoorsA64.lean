import Leaf.HeedsA64
import Leaf.CallLeafA64
import A64Leaf.Mac

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Event Ask)
open A64Leaf (readReg ValRepAt)

structure Doors where
  types : Ir.Types
  door : FnId → Option (BitVec 64 × List Ir.Ty)

def doorsOf (M : Module) (stubs : List A64Leaf.Mac.Stub) : Doors where
  types := M.tab.types
  door f := (M.head? f).bind fun h => if h.hasBody then none else
    (stubs.find? fun s => s.name == A64Leaf.Mac.cName h && h.library == some s.library).map fun s => (s.addr, h.params)

structure AtDoor (D : Doors) (f : FnId) (ps : List Ir.Ty) (a : A64.State) : Prop where
  pc : D.door f = some (a.pc, ps)
  dark : a.mem a.pc = none

def small (z : Int) : Bool := decide (-(2 ^ 31) ≤ z ∧ z < 2 ^ 32)

def Loose : Val → BitVec 64 → Prop
  | .int z, w => if small z then LowWord .w (.int z) w else w = BitVec.ofInt 64 z
  | .addr x, w => w = x
  | _, _ => False

theorem loose_small {z : Int} {w : BitVec 64} (h : small z = true) : Loose (.int z) w ↔ LowWord .w (.int z) w := by
  show (if small z = true then LowWord .w (.int z) w else w = BitVec.ofInt 64 z) ↔ _
  rw [ite_eq_left h]

def Filled : Val → BitVec 64 → Prop
  | .int z, w => LowWord .w (.int z) w
  | _, _ => True

structure Handed (T : Ir.Types) (ps : List Ir.Ty) (as : List Val) (a : A64.State) : Prop where
  count : ps.length ≤ as.length
  few : ps.length ≤ 8
  named : ∀ (k : Nat) (t : Ir.Ty) (v : Val), ps[k]? = some t → as[k]? = some v →
    ValRepAt .lowBits T t v (readReg a (BitVec.ofNat 5 k))
  filled : ∀ (k : Nat) (t : Ir.Ty) (v : Val), ps[k]? = some t → as[k]? = some v → Filled v (readReg a (BitVec.ofNat 5 k))
  rest : ∀ (k : Nat) (v : Val), as[ps.length + k]? = some v →
    ∃ w, X64.load64 a.mem (a.sp + BitVec.ofNat 64 (8 * k)) = some w ∧ Loose v w

inductive AskingAt (D : Doors) (a : A64.State) : Prop where
  | kernel : Asking a → AskingAt D a
  | door (f : FnId) (ps : List Ir.Ty) : AtDoor D f ps a → AskingAt D a

inductive NamesAt (D : Doors) (o : Ask) (as : List Val) (a : A64.State) : Prop where
  | kernel : Names o as a → NamesAt D o as a
  | door (f : FnId) (ps : List Ir.Ty) : o = .extern f → AtDoor D f ps a → Handed D.types ps as a → NamesAt D o as a

structure HeedsAt (D : Doors) {H : Type} (Q : Ask → List Val → A64.State → Prop)
    (K : H → A64.State → Option (Event × A64.State × H)) : Prop where
  asks : ∀ {h a r}, K h a = some r → AskingAt D a
  answers : ∀ {h a e b h'}, K h a = some (e, b, h') → NamesAt D e.op e.args a
  names : ∀ {o as a}, Q o as a → NamesAt D o as a

def askable (D : Doors) : Ask → Bool
  | .extern f => (D.door f).isSome
  | o => answerable o

theorem AtDoor.dies {D : Doors} {f : FnId} {ps : List Ir.Ty} {a : A64.State} (h : AtDoor D f ps a) :
    A64.step a = .fault .pcAlign a ∨ A64.step a = .fault (.memUnmapped a.pc) a := by
  have h1 : a.readU32 a.pc = none := by simp [A64.State.readU32, h.dark]
  by_cases hal : A64.isAligned a.pc 4 = true
  · exact .inr (by simp [A64.step, hal, h1])
  · exact .inl (by simp [A64.step, hal])

theorem AskingAt.stays {D : Doors} {a : A64.State} (h : AskingAt D a) (b : A64.State) : A64.step a ≠ .next b := by
  cases h with
  | kernel h => exact h.stays b
  | door f ps h =>
    intro e
    rcases h.dies with h1 | h1 <;> (rw [h1] at e; cases e)

section Heard

variable {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)} {D : Doors}

theorem Heeds.anywhere (h : Heeds Q K) (D : Doors) : HeedsAt D Q K :=
  ⟨fun k => .kernel (h.asks k), fun k => .kernel (h.answers k), fun k => .kernel (h.names k)⟩

theorem HeedsAt.shut (h : HeedsAt D Q K) (hd : ∀ f, D.door f = none) : Heeds Q K where
  asks k := by
    cases h.asks k with
    | kernel h => exact h
    | door f _ g => exact absurd (g.pc.symm.trans (hd f)) (fun h => nomatch h)
  answers k := by
    cases h.answers k with
    | kernel h => exact h
    | door f _ _ g _ => exact absurd (g.pc.symm.trans (hd f)) (fun h => nomatch h)
  names k := by
    cases h.names k with
    | kernel h => exact h
    | door f _ _ g _ => exact absurd (g.pc.symm.trans (hd f)) (fun h => nomatch h)

theorem HeedsAt.sole (h : HeedsAt D Q K) (P : Prog A64.Reg) (M : Module) : ((contract P M).heard H Q K).Sole :=
  (contract_sole P M).heard fun k b => (h.asks k).stays b

theorem NamesAt.reached {o : Ask} {as : List Val} {a : A64.State} (h : NamesAt D o as a) : askable D o = true := by
  cases h with
  | kernel h =>
    cases o with
    | extern f => exact absurd (show false = true from h.known) (by decide)
    | sys s => exact h.known
  | door f ps e g _ =>
    subst e
    exact Option.isSome_iff_exists.mpr ⟨_, g.pc⟩

theorem HeedsAt.trace (h : HeedsAt D Q K) {P : Prog A64.Reg} {M : Module} {a b : ((contract P M).heard H Q K).State}
    {tr : List Event} (g : Goes ((contract P M).heard H Q K) a tr b) : ∀ e ∈ tr, askable D e.op = true := by
  induction g with
  | here => intro e he; cases he
  | more _ _ ih => exact ih
  | talk h1 _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (h.answers h1).reached
    · exact ih e he

end Heard

theorem AtDoor.outside {P : Prog A64.Reg} {D : Doors} {f : FnId} {ps : List Ir.Ty} {a : A64.State} (h : AtDoor D f ps a)
    (hc : X64Leaf.CodeLoaded P.code a.mem) : P.code.inBounds a.pc 1 = false := by
  refine Bool.eq_false_iff.mpr fun h1 => ?_
  have h2 := Leaf.X.loaded_at hc h1
  rw [h.dark] at h2
  obtain ⟨d, h3⟩ := Leaf.X.read_some h1
  rw [h3] at h2
  cases h2

namespace Say

def types : Ir.Types := ⟨#[.int false .w8, .ptr false 0, .int true .w32], #[none, none, none], #[⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨4, 4, []⟩]⟩

def doors : Doors := ⟨types, fun f => if f = 7 then some (0x100004000#64, [1]) else none⟩

def ask : A64.State where
  gprs := fun i => if i.val = 0 then 0x100008000#64 else if i.val = 1 then 0xffffffff0000002a#64 else 0#64
  sp := 0x16f000000#64
  pc := 0x100004000#64
  nzcv := A64.Nzcv.zero
  mem := fun x => if x - 0x16f000000#64 < 4#64 then some (if x = 0x16f000000#64 then 42#8 else 0#8)
    else if x - 0x16f000000#64 < 8#64 then some 0xa5#8 else none
  sysregs := fun _ => 0#64

def K (_ : Unit) (a : A64.State) : Option (Event × A64.State × Unit) :=
  if a.pc = 0x100004000#64 ∧ a.mem a.pc = none ∧ readReg a 0#5 = 0x100008000#64 ∧ X64.load64 a.mem a.sp = some 0xa5a5a5a50000002a#64 then
    some (⟨.extern 7, [.addr 0x100008000#64, .int 42], [], []⟩, { a.writeGpr 0#5 .x 2#64 with pc := readReg a 30#5 }, ()) else none

theorem handed {a : A64.State} (h1 : readReg a 0#5 = 0x100008000#64) (h2 : X64.load64 a.mem a.sp = some 0xa5a5a5a50000002a#64) :
    Handed types [1] [.addr 0x100008000#64, .int 42] a where
  count := by decide
  few := by decide
  named k t v h3 h4 := by
    match k with
    | 0 =>
      cases h3; cases h4
      show types.wide 0 = false ∧ readReg a 0#5 = 0x100008000#64
      exact ⟨by decide +kernel, h1⟩
    | k + 1 => cases h3
  filled k t v h3 h4 := by
    match k with
    | 0 => cases h3; cases h4; trivial
    | k + 1 => cases h3
  rest k v h3 := by
    match k with
    | 0 =>
      have h3 : some (Val.int 42) = some v := h3
      cases h3
      refine ⟨0xa5a5a5a50000002a#64, ?_, ?_⟩
      · show X64.load64 a.mem (a.sp + 0#64) = _
        rw [BitVec.add_zero]
        exact h2
      · refine (loose_small (by decide)).mpr ?_
        show A64.maskMemWidth .w _ = A64.maskMemWidth .w _
        decide +kernel
    | k + 1 =>
      have h4 : 1 + (k + 1) < 2 := (List.getElem?_eq_some_iff.mp h3).1
      omega

theorem heeds : HeedsAt doors (NamesAt doors) K where
  asks {_ a _} h := by
    unfold K at h
    split at h
    · rename_i hc
      exact .door 7 [1] ⟨by rw [hc.1]; rfl, hc.2.1⟩
    · cases h
  answers {_ a _ _ _} h := by
    unfold K at h
    split at h
    · rename_i hc
      cases h
      exact .door 7 [1] rfl ⟨by rw [hc.1]; rfl, hc.2.1⟩ (handed hc.2.2.1 hc.2.2.2)
    · cases h
  names h := h

theorem answered : ∃ e b, K () ask = some (e, b, ()) ∧ e.op = .extern 7 ∧ readReg b 0#5 = 2#64 ∧ b.pc = 0#64 := by
  have h : ask.pc = 0x100004000#64 ∧ ask.mem ask.pc = none ∧ readReg ask 0#5 = 0x100008000#64 ∧
      X64.load64 ask.mem ask.sp = some 0xa5a5a5a50000002a#64 := by
    refine ⟨rfl, by decide +kernel, rfl, by decide +kernel⟩
  exact ⟨_, _, ite_eq_left h, rfl, rfl, rfl⟩

theorem not_kernel {as : List Val} {a : A64.State} : ¬ Names (.extern 7) as a := fun h => absurd h.known (by decide)

theorem in_a_register_refused {z : Int} (h : z ≠ 42) (hz : small z = true) :
    ¬ NamesAt doors (.extern 7) [.addr 0x100008000#64, .int z] { ask with gprs := fun i => if i.val = 0 then 0x100008000#64 else BitVec.ofInt 64 z } := by
  intro hn
  cases hn with
  | kernel hn => exact not_kernel hn
  | door f ps e g hh =>
    cases e
    have h1 : (some (0x100004000#64, [1]) : Option (BitVec 64 × List Ir.Ty)) = some (0x100004000#64, ps) := g.pc
    cases h1
    obtain ⟨w, h2, h3⟩ := hh.rest 0 (.int z) rfl
    have h4 : X64.load64 ask.mem ask.sp = some 0xa5a5a5a50000002a#64 := by decide +kernel
    have h2 : X64.load64 ask.mem (ask.sp + 0#64) = some w := h2
    rw [BitVec.add_zero, h4] at h2
    cases h2
    have h3 := (loose_small hz).mp h3
    have h3 : ((0xa5a5a5a50000002a#64 : BitVec 64).setWidth 32).setWidth 64 = ((BitVec.ofInt 64 z).setWidth 32).setWidth 64 := h3
    unfold small at hz
    have hz := of_decide_eq_true hz
    have h5 := congrArg BitVec.toNat h3
    rw [show (((0xa5a5a5a50000002a#64 : BitVec 64).setWidth 32).setWidth 64).toNat = 42 from by decide +kernel] at h5
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at h5
    omega

theorem narrow_refused {T : Ir.Types} {t : Ir.Ty} {a : A64.State} (h : readReg a 0#5 = 0x101a4#64) : ¬ Handed T [t] [.int 420] a := by
  intro hh
  have h1 : Filled (.int 420) (readReg a 0#5) := hh.filled 0 t (.int 420) rfl rfl
  rw [h] at h1
  have h1 : A64.maskMemWidth .w 0x101a4#64 = A64.maskMemWidth .w (BitVec.ofInt 64 420) := h1
  exact absurd h1 (by decide +kernel)

end Say

end Leaf.A

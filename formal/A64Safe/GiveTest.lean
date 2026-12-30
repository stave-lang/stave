import A64Safe.GiveFind
import A64Safe.PassGlue

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Give.Test

open A64 A64Run A64Safe A64Safe.Need A64Safe.Pass A64Safe.Give

def slot (n : Nat) : Blk :=
  ⟨[], .bind .x (.val (.bin .add (.var .x 0) (.shi .lsl (.var .w 1) 3))) <| .ite (.cmp .ult .w (.var .w 1) (.lit n)) (.ret (.var .x 2)) (.ret (.lit 0))⟩

def area : List Lens := [⟨.arg 0, .lit 128⟩]

def Gives1 (b : Blk) (q : Ret) : Prop :=
  ∀ (a : BitVec 64) (h : BitVec 32), BlkT .x (fun _ _ => False) (RetQ [.x a, .w h] [] area q) b [.x a, .w h]

theorem slot_right : Gives1 (slot 16) (.into 0 (.lit 0) (.lit 120) true) := by
  intro a h
  have h1 : ∀ v : BitVec 64, v = a + (h.setWidth 64) <<< 3 → ((h.toNat < (16#32).toNat → (v = 0#64 ∨ (0 ≤ (v - a).toNat ∧ (v - a).toNat ≤ 120))) ∧
      (¬ (h.toNat < (16#32).toNat) → (0#64 = 0#64 ∨ (0 ≤ (0#64 - a).toNat ∧ (0#64 - a).toNat ≤ 120)))) := by
    out_vc
  kernel_exact h1

theorem slot_past : ¬ Gives1 (slot 17) (.into 0 (.lit 0) (.lit 120) true) := by
  intro h
  have h1 : ∀ v : BitVec 64, v = 4096#64 + ((16#32).setWidth 64) <<< 3 → (((16#32).toNat < (17#32).toNat → (v = 0#64 ∨ (0 ≤ (v - 4096#64).toNat ∧ (v - 4096#64).toNat ≤ 120))) ∧
      (¬ ((16#32).toNat < (17#32).toNat) → (0#64 = 0#64 ∨ (0 ≤ (0#64 - 4096#64).toNat ∧ (0#64 - 4096#64).toNat ≤ 120)))) := by
    kernel_exact h 4096#64 16#32
  exact absurd ((h1 _ rfl).1 (by decide)) (by decide)

theorem slot_null : ¬ Gives1 (slot 16) (.into 0 (.lit 0) (.lit 120) false) := by
  intro h
  have h1 : ∀ v : BitVec 64, v = 4096#64 + ((16#32).setWidth 64) <<< 3 → (((16#32).toNat < (16#32).toNat → (0 ≤ (v - 4096#64).toNat ∧ (v - 4096#64).toNat ≤ 120)) ∧
      (¬ ((16#32).toNat < (16#32).toNat) → (0 ≤ (0#64 - 4096#64).toNat ∧ (0#64 - 4096#64).toNat ≤ 120))) := by
    kernel_exact h 4096#64 16#32
  exact absurd ((h1 _ rfl).2 (by decide)) (by decide)

def slots : Contract := ofLens "slots" [.x, .w] true false area

def many : Contract := ofLens "many" [.x, .w] true false [⟨.arg 0, .mul (.lit 8) (.arg 1)⟩]

def backOf (c : Contract) (q : Ret) : Option Back := (dealOf (told c q) .x).map (·.back)

#guard backOf slots .any == some .any
#guard backOf slots (.into 0 (.lit 0) (.lit 120) true) == some (.inside 0 (.add (.lit 120) (.lit 1)))
#guard backOf slots (.into 0 (.lit 0) (.lit 120) false) == some (.into 0 (.add (.lit 120) (.lit 1)))
#guard backOf slots (.into 1 (.lit 0) (.lit 120) true) == some .any
#guard backOf many (.into 0 (.sub (.lit 8) (.mul (.lit 8) (.arg 1))) (.sub (.mul (.lit 8) (.arg 1)) (.lit 8)) true) == some (.inside 0 (.sub (.mul (.lit 8) (.arg 1)) (.lit 7)))
#guard backOf many (.into 0 (.lit 0) (.sub (.mul (.lit 8) (.arg 1)) (.lit 8)) true) == some (.inside 0 (.add (.sub (.mul (.lit 8) (.arg 1)) (.lit 8)) (.lit 1)))
#guard backOf many (.into 0 (.sub (.lit 4) (.mul (.lit 8) (.arg 1))) (.sub (.mul (.lit 8) (.arg 1)) (.lit 8)) true) == some (.inside 0 (.add (.sub (.mul (.lit 8) (.arg 1)) (.lit 8)) (.lit 1)))

example : Made (told slots (.into 0 (.lit 0) (.lit 120) true)) .x { (dealOf slots .x).getD .none_ with back := .inside 0 (.add (.lit 120) (.lit 1)) } := made_of (by kernel_rfl)

#guard dealOf (told slots (.into 0 (.lit 0) (.lit 120) true)) .x != some { (dealOf slots .x).getD .none_ with back := .inside 0 (.lit 120) }
#guard dealOf (told slots (.into 0 (.lit 0) (.lit 120) true)) .x != some { (dealOf slots .x).getD .none_ with back := .into 0 (.add (.lit 120) (.lit 1)) }

#guard retOk area (.into 0 (.lit 0) (.lit 120) true)
#guard !retOk area (.into 1 (.lit 0) (.lit 120) true)
#guard !retOk area (.into 0 (.lit 0) (.first 0) true)
#guard !retOk area (.num (.lit 0) (.cell 0 0 .w))
#guard !retOk area (.signed .w (.lit 4))

def gave (b : Back) (r : BitVec 64) : Bool := Back.said noMem noMem [.val (.x 4096#64), .val (.w 3#32)] r b

#guard gave (.into 0 (.lit 121)) 4216#64
#guard !gave (.into 0 (.lit 121)) 4217#64
#guard !gave (.into 0 (.lit 121)) 0#64
#guard !gave (.into 0 (.lit 121)) 4095#64
#guard gave (.inside 0 (.lit 121)) 0#64
#guard !gave (.inside 0 (.lit 121)) 4217#64

theorem untested : ¬ ∀ v a : BitVec 64, BackP [.val (.x a)] [] v ((v - a).toNat < 121) (.inside 0 (.lit 121)) := by
  intro h
  exact absurd (h 0#64 4096#64 (.inl rfl)) (by decide)

theorem tested (v a : BitVec 64) : BackP [.val (.x a)] [] v (¬ v = 0#64 → (v - a).toNat < 121) (.inside 0 (.lit 121)) := by
  intro h hn
  exact h.resolve_left hn

#guard factorOf 3435973837 34 == some 5
#guard factorOf 3435973837 33 == none
#guard factorOf 3435973836 34 == none
#guard factorOf 2454267027 34 == none

theorem fifth (x : BitVec 32) : (x.setWidth 64 * 0xcccccccd#64) >>> 34 = BitVec.ofNat 64 (x.toNat / 5) := magicL x _ 34 5 (by decide)

theorem not_fifth : ¬ ∀ x : BitVec 32, (x.setWidth 64 * 0xcccccccc#64) >>> 34 = BitVec.ofNat 64 (x.toNat / 5) := fun h => absurd (h 5#32) (by decide)

theorem close (v a : BitVec 64) (h : (v - a).toNat < 121) : (((v + 4#64) - a).toNat + 4 ≤ 128 ∨ False) := by
  give_near

theorem not_close : ¬ ∀ v a : BitVec 64, (v - a).toNat < 122 → (((v + 4#64) - a).toNat + 4 ≤ 128 ∨ False) := fun h => absurd (h 121#64 0#64) (by decide)

end A64Safe.Give.Test

#print axioms A64Safe.Give.told_gives
#print axioms A64Safe.Pass.Made.said
#print axioms A64Safe.Give.Test.slot_right

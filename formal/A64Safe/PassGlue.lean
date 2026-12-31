import A64Safe.PassObeys

set_option autoImplicit false

namespace A64Safe.Pass

open A64 A64Run

def asked (code : List Slot) : List Nat := code.filterMap fun c => match c with
  | .call g | .tail g => some g
  | _ => none

def viaReg0 (u : A64Run.Fn) : Bool := u.outs.isEmpty && u.code.all fun c => match c with
  | .word w => !byReg w
  | _ => true

def Each {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: t => P a ∧ Each P t

theorem Each.all {α : Type} {P : α → Prop} : ∀ {l : List α}, Each P l → ∀ a, a ∈ l → P a
  | [], _, _, h => by cases h
  | _ :: _, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | h1
    · exact h.1
    · exact h.2.all a h1

theorem asked_mem {code : List Slot} {g : Nat} (h : .call g ∈ code ∨ .tail g ∈ code) : g ∈ asked code := by
  unfold asked
  rw [List.mem_filterMap]
  rcases h with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {M : Mem} {s : State} {d below : Nat}

def noHands (u : Fn) : Bool := u.deals.all fun p => !p.2.heapy

theorem calm_of (h : noHands o.u = true) : o.loose.h = false := by
  show (o.free && o.u.deals.any (·.2.heapy)) = false
  rw [show o.u.deals.any (·.2.heapy) = false from List.any_eq_false.2 fun p hp => by simpa using List.all_eq_true.1 h p hp, Bool.and_false]

theorem quiet_of (h : noHands o.u = true) : Quiet (shelf noBlocks o s M []) M where
  own := fun _ _ h => h
  keep := fun _ => rfl
  stays := fun _ => .inl (by show (!o.loose.h) = true; rw [calm_of h]; rfl)
  has := fun _ h => h.1

theorem strange_on {l : List Nat} (hl : ((asked o.u.code).all fun g => l.contains g) = true) (_ : noHands o.u = true)
    (h : Each (fun g => Obeys img (callee g) o.room s (shelf noBlocks o s M []) (o.u.dealOf g)) l)
    (hh : ∀ (pc : Nat) w i rn, o.u.code[pc]? = some (.word w) → decode w = some i → outReg o.u pc i = some rn →
      Returns1 img (pcOf base pc) o.room s (shelf noBlocks o s M []) (o.u.dealOf (regBase + pc))) : Strange img base callee o M s :=
  .plain (fun g hg _ => h.all g (List.contains_iff_mem.1 (List.all_eq_true.1 hl g (asked_mem hg)))) hh

theorem strange_of {l : List Nat} (hr : viaReg0 o.u = true) (hl : ((asked o.u.code).all fun g => l.contains g) = true) (hn : noHands o.u = true)
    (h : Each (fun g => Obeys img (callee g) o.room s (shelf noBlocks o s M []) (o.u.dealOf g)) l) : Strange img base callee o M s := by
  refine strange_on hl hn h fun pc w i rn h1 h2 h3 => ?_
  unfold viaReg0 at hr
  rw [Bool.and_eq_true] at hr
  have h4 := List.all_eq_true.1 hr.2 _ (List.mem_of_getElem? h1)
  unfold outReg at h3
  split at h3
  · dsimp only at h4
    unfold byReg at h4
    rw [h2] at h4
    cases h4
  · rw [List.isEmpty_iff.1 hr.1] at h3
    cases h3
  · cases h3

theorem in_less {sp a : BitVec 64} (hl : d + below < 2 ^ 64) (h : InStack sp d a) : InStack sp (d + below) a := by
  unfold InStack bottom at *
  have e1 : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 (d + below)).toNat = d + below := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 d = dd at *
  generalize BitVec.ofNat 64 (d + below) = ee at *
  bv_omega

theorem pre_less (h : Pre img base (d + below) s) (hl : d + below < 2 ^ 64) : Pre img base d s :=
  ⟨h.pc, h.pcAligned, h.spAligned, h.code, fun a b hb hi => h.apart a b hb (in_less hl hi), fun a ha => h.stack a (in_less hl ha)⟩

theorem lends_less (h : Lends img (d + below) s M) (hl : d + below < 2 ^ 64) : Lends img d s M :=
  ⟨h.mapped, fun a ha hi => h.frame a ha (in_less hl hi), h.code⟩

end

theorem keeps_all {D : Deal} {keep : List Nat} (h : (D.held.all fun r => keep.contains r) = true) : ∀ r, r ∈ D.held → r ∈ keep :=
  fun r hr => List.contains_iff_mem.1 (List.all_eq_true.1 h r hr)

theorem no_globs {gs : List (BitVec 64)} {ps : List Need.Part} {M : Mem} (h : globs gs ps = []) :
    ∀ b, b ∈ globs gs ps → ∀ y : BitVec 64, (y - b.1).toNat < b.2 → (M y).isSome = true := by
  rw [h]
  exact fun _ hb => nomatch hb

theorem some_globs {gs : List (BitVec 64)} {ps : List Need.Part} {M : Mem} {B : Bufs} (h : globs gs ps = B.map fun b => (b.1 + 0#64, b.2)) (hc : Covers B M) :
    ∀ b, b ∈ globs gs ps → ∀ y : BitVec 64, (y - b.1).toNat < b.2 → (M y).isSome = true := by
  rw [h]
  intro b hb
  obtain ⟨c, h1, rfl⟩ := List.mem_map.1 hb
  dsimp only
  rw [BitVec.add_zero]
  exact hc c h1

end A64Safe.Pass

#print axioms A64Safe.Pass.strange_of
#print axioms A64Safe.Pass.own_obeys

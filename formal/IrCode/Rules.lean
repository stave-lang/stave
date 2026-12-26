import IrCode.Must
import IrCode.Wp
import Ir.Eval
import Ir.Sim
set_option autoImplicit false

namespace Ir.Code

open Ir

structure Mem.Eqv (m n : Mem) : Prop where
  byte : ∀ a, m.byte a = n.byte a
  live : m.live = n.live
  thread : m.thread = n.thread

theorem Mem.Eqv.refl (m : Mem) : Mem.Eqv m m := ⟨fun _ => rfl, rfl, rfl⟩
theorem Mem.Eqv.symm {m n : Mem} (h : Mem.Eqv m n) : Mem.Eqv n m :=
  ⟨fun a => (h.byte a).symm, h.live.symm, h.thread.symm⟩
theorem Mem.Eqv.trans {a b c : Mem} (h1 : Mem.Eqv a b) (h2 : Mem.Eqv b c) : Mem.Eqv a c :=
  ⟨fun x => (h1.byte x).trans (h2.byte x), h1.live.trans h2.live, h1.thread.trans h2.thread⟩

def HasSlotRoom (M : Module) (f : FnId) (m : Mem) : Prop :=
  ∃ b ws, M.block? f 0 = some b ∧ (place (slotLays M.tab.types b) ws m.live).isSome

theorem Region.apart_comm (a b : Region) : a.apart b = b.apart a := by
  unfold Region.apart
  have h1 : (a.base != b.base) = (b.base != a.base) := bne_comm
  rw [h1, Bool.or_comm]

theorem Region.apart_ne {a b : Region} (h : a.apart b = true) : a ≠ b := by
  intro he; subst he
  simp [Region.apart] at h

theorem Region.apart_no_byte {a b : Region} (h : a.apart b = true) {x : Word}
    (ha : a.base.toNat ≤ x.toNat ∧ x.toNat < a.base.toNat + a.size)
    (hb : b.has x 1 = true) : False := by
  simp only [Region.apart, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hb
  omega

theorem place_ok {ls : List Lay} {ws : List Word} {live rs : List Region}
    (hl : live.Pairwise fun a b => a.apart b = true)
    (hfits : ∀ s ∈ live, s.base.toNat + s.size ≤ 2 ^ 64)
    (hp : place ls ws live = some rs) :
    (∀ r ∈ rs, r.kind = .slot ∧ r.base ≠ 0 ∧ r.base.toNat + r.size < 2 ^ 64) ∧
    (∀ r ∈ rs, ∀ s ∈ live, r.apart s = true) ∧
    rs.Pairwise (fun a b => a.apart b = true) ∧
    (rs ++ live).Pairwise (fun a b => a.apart b = true) ∧
    (∀ r ∈ rs ++ live, r.base.toNat + r.size ≤ 2 ^ 64) := by
  induction ls generalizing ws live rs with
  | nil =>
    cases ws with
    | nil =>
      simp only [place, Option.some.injEq] at hp
      subst hp
      exact ⟨by simp, by simp, .nil, hl, hfits⟩
    | cons _ _ => simp [place] at hp
  | cons l ls ih =>
    cases ws with
    | nil => simp [place] at hp
    | cons a as =>
      simp only [place] at hp
      split at hp
      · rename_i hcond
        have hcond' : a ≠ 0 ∧ a.toNat % l.align = 0 ∧ a.toNat + l.size < 2 ^ 64 ∧
            ∀ s ∈ live, (⟨a, l.size, .slot⟩ : Region).apart s = true := by
          simpa [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] using hcond
        have hane : a ≠ 0 := hcond'.1
        have hlt : a.toNat + l.size < 2 ^ 64 := hcond'.2.2.1
        have hlive : ∀ s ∈ live, (⟨a, l.size, .slot⟩ : Region).apart s = true := hcond'.2.2.2
        cases hp' : place ls as (⟨a, l.size, .slot⟩ :: live) with
        | none => rw [hp'] at hp; cases hp
        | some rest =>
          rw [hp'] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          subst hp
          have hnew_pw : ((⟨a, l.size, .slot⟩ : Region) :: live).Pairwise fun x y => x.apart y = true :=
            List.pairwise_cons.mpr ⟨hlive, hl⟩
          have hnew_fits : ∀ s ∈ (⟨a, l.size, .slot⟩ : Region) :: live, s.base.toNat + s.size ≤ 2 ^ 64 := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · dsimp only; omega
            · exact hfits s hs
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnew_pw hnew_fits hp'
          have hrest_live : (rest ++ live).Pairwise fun x y => x.apart y = true :=
            h4.sublist (List.Sublist.append (List.Sublist.refl rest) (List.sublist_cons_self _ live))
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact ⟨rfl, hane, hlt⟩
            · exact h1 r hr
          · intro r hr s hs
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hlive s hs
            · exact h2 r hr s (List.mem_cons_of_mem _ hs)
          · refine List.pairwise_cons.mpr ⟨?_, h3⟩
            intro s hs
            rw [Region.apart_comm]
            exact h2 s hs ⟨a, l.size, .slot⟩ List.mem_cons_self
          · refine List.pairwise_cons.mpr ⟨?_, hrest_live⟩
            intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · rw [Region.apart_comm]
              exact h2 s hs ⟨a, l.size, .slot⟩ List.mem_cons_self
            · exact hlive s hs
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · rcases List.mem_cons.mp hs with rfl | hs
              · dsimp only; omega
              · exact h5 s (List.mem_append_left _ hs)
            · exact hfits s hs
      · cases hp

theorem Mem.open_live (m : Mem) (rs : List Region) : (m.open rs).live = rs ++ m.live := rfl
theorem Mem.open_byte (m : Mem) (rs : List Region) (a : Word) : (m.open rs).byte a = m.byte a := rfl
theorem Mem.open_thread (m : Mem) (rs : List Region) : (m.open rs).thread = m.thread := rfl

theorem Mem.open_ok {m : Mem} (hm : m.Ok) {ls : List Lay} {ws : List Word} {rs : List Region}
    (hp : place ls ws m.live = some rs) : (m.open rs).Ok := by
  obtain ⟨_, _, _, hpw, hfits⟩ := place_ok hm.apart hm.fits hp
  exact ⟨hpw, hfits, fun a b hb => by
    obtain ⟨r, hr, hhas⟩ := hm.tidy a b hb
    exact ⟨r, List.mem_append_right _ hr, hhas⟩⟩

theorem Mem.open_reach {m : Mem} {rs : List Region} {a : Word} {n : Nat} {w : Bool}
    (hr : m.reach a n w = none) : (m.open rs).reach a n w = none := by
  unfold Mem.reach at hr ⊢
  rw [Mem.open_live]
  split
  · rfl
  · rename_i hn
    rw [ite_eq_right hn] at hr
    split at hr
    · rename_i h
      obtain ⟨r, hmem, hok⟩ := List.any_eq_true.mp h
      rw [ite_eq_left (List.any_eq_true.mpr ⟨r, List.mem_append_right rs hmem, hok⟩)]
    · split at hr <;> cases hr

theorem Mem.open_reach_slot {m : Mem} {rs : List Region} {r : Region} {a : Word} {n : Nat} {w : Bool}
    (hmem : r ∈ rs) (hk : r.kind = .slot) (hhas : r.has a n = true) :
    (m.open rs).reach a n w = none := by
  unfold Mem.reach
  rw [Mem.open_live]
  split
  · rfl
  · rw [ite_eq_left (List.any_eq_true.mpr ⟨r, List.mem_append_left _ hmem, by simp [hhas, hk]⟩)]

theorem Mem.open_holds {m : Mem} {rs : List Region} {a : Word} {bs : List UInt8}
    (h : m.Holds a bs) : (m.open rs).Holds a bs :=
  ⟨Mem.open_reach h.1, h.2⟩

theorem Mem.write_live_eq (m : Mem) (ptr : Word) (cs : Cells) :
    (m.write ptr cs).live = m.live := Mem.write_live m ptr cs

theorem Mem.write_thread_eq (m : Mem) (ptr : Word) (cs : Cells) :
    (m.write ptr cs).thread = m.thread := by
  induction cs generalizing m ptr with
  | nil => rfl
  | cons c cs ih => exact (ih _ _).trans (Mem.poke_thread m ptr c)

private theorem word_sub_add_one (x ptr : Word) (hne : ptr ≠ x) :
    (x - (ptr + 1)).toNat = (x - ptr).toNat - 1 := by
  have h1n : (1 : Word).toNat = 1 := rfl
  have hne' : ptr.toNat ≠ x.toNat := fun he => hne (BitVec.eq_of_toNat_eq he)
  have hx := x.isLt
  have hp := ptr.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, h1n]
  omega

theorem Mem.write_byte_outside {m : Mem} {ptr x : Word} {cs : Cells}
    (hout : cs.length ≤ (x - ptr).toNat) :
    (m.write ptr cs).byte x = m.byte x := by
  induction cs generalizing m ptr with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at hout
    have hne : ptr ≠ x := by
      intro he; subst he
      simp at hout
    rw [Mem.write, ih (by rw [word_sub_add_one x ptr hne]; omega), Mem.poke_byte, ite_eq_right hne]

private theorem word_sub_self_add_one (ptr : Word) :
    (ptr - (ptr + 1)).toNat = 2 ^ 64 - 1 := by
  have h1 : (1 : Word).toNat = 1 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_add, h1]
  omega

theorem Mem.write_byte_at {m : Mem} {ptr : Word} {cs : Cells} {i : Nat}
    (hlt : i < cs.length) (hfit : cs.length ≤ 2 ^ 64) :
    (m.write ptr cs).byte (ptr + BitVec.ofNat 64 i) = (cs[i]?).join := by
  induction cs generalizing m ptr i with
  | nil => simp at hlt
  | cons c cs ih =>
    simp only [List.length_cons] at hlt hfit
    cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem?_cons_zero, Option.join_some]
      rw [Mem.write, Mem.write_byte_outside (by rw [word_sub_self_add_one]; omega), Mem.poke_byte, ite_eq_left rfl]
    | succ j =>
      have heq : ptr + BitVec.ofNat 64 (j + 1) = (ptr + 1) + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (1 : Word).toNat = 1 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
        omega
      rw [Mem.write, heq, ih (by omega) (by omega)]
      simp

theorem Mem.write_holds {m : Mem} {ptr a : Word} {cs : Cells} {bs : List UInt8}
    (h : m.Holds a bs)
    (hout : ∀ i < bs.length, cs.length ≤ (a + BitVec.ofNat 64 i - ptr).toNat) :
    (m.write ptr cs).Holds a bs := by
  refine ⟨?_, ?_⟩
  · unfold Mem.reach; rw [Mem.write_live_eq]; exact h.1
  · intro k b hk
    have hlt : k < bs.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [Mem.write_byte_outside (hout k hlt)]
    exact h.2 k b hk

theorem Mem.close_live_eq (m : Mem) (rs : List Region) :
    (m.close rs).live = m.live.filter (· ∉ rs) := rfl

theorem Mem.close_thread_eq (m : Mem) (rs : List Region) :
    (m.close rs).thread = m.thread := rfl

private theorem erase_range_get (b : Bytes) (base n x : Nat) :
    ((List.range n).foldl (fun b i => b.erase (base + i)) b)[x]? =
      if base ≤ x ∧ x < base + n then none else b[x]? := by
  suffices ∀ (k : Nat) (b : Bytes),
      ((List.range k).foldl (fun b i => b.erase (base + i)) b)[x]? =
        if base ≤ x ∧ x < base + k then none else b[x]? from this n b
  intro k
  induction k with
  | zero => intro b; rw [List.range_zero, List.foldl_nil, ite_eq_right (by omega)]
  | succ k ih =>
    intro b
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Bytes.getElem?_erase, ih]
    by_cases h1 : base + k = x
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : base ≤ x ∧ x < base + k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem Mem.close_byte_eq (m : Mem) (rs : List Region) (x : Word) :
    (m.close rs).byte x =
      if rs.any (fun r => decide (r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size)) then none
      else m.byte x := by
  unfold Mem.close Mem.byte
  dsimp only
  suffices ∀ (b : Bytes) (rs : List Region),
      (rs.foldl (fun b r => (List.range r.size).foldl (fun b i => b.erase (r.base.toNat + i)) b) b)[x.toNat]? =
        if rs.any (fun r => decide (r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size)) then none
        else b[x.toNat]? from this m.bytes rs
  intro b rs
  induction rs generalizing b with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    rw [ih, erase_range_get]
    by_cases h1 : rs.any (fun r => decide (r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size)) = true
    · simp only [List.any_eq_true, decide_eq_true_eq] at h1
      simp [h1]
    · have hnot : ∀ s ∈ rs, ¬(s.base.toNat ≤ x.toNat ∧ x.toNat < s.base.toNat + s.size) := by
        intro s hs hxs
        exact h1 (List.any_eq_true.mpr ⟨s, hs, decide_eq_true hxs⟩)
      rw [ite_eq_right h1]
      by_cases h2 : r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size
      · rw [ite_eq_left h2, ite_eq_left (Or.inl h2)]
      · rw [ite_eq_right h2, ite_eq_right]
        rintro (h | h)
        · exact h2 h
        · obtain ⟨s, hs, hxs⟩ := List.any_eq_true.mp h
          exact hnot s hs (of_decide_eq_true hxs)

theorem Mem.close_open_eqv {m : Mem} {rs : List Region}
    (hm : m.Ok) (hfresh : ∀ r ∈ rs, ∀ s ∈ m.live, r.apart s = true) :
    Mem.Eqv ((m.open rs).close rs) m where
  byte x := by
    rw [Mem.close_byte_eq, Mem.open_byte]
    split
    · rename_i hany
      simp only [List.any_eq_true, decide_eq_true_eq] at hany
      obtain ⟨r, hr, hrx⟩ := hany
      cases hb : m.byte x with
      | none => rfl
      | some v =>
        obtain ⟨s, hs, hhas⟩ := hm.tidy x v hb
        exact absurd (Region.apart_no_byte (hfresh r hr s hs) hrx hhas) id
    · rfl
  live := by
    rw [Mem.close_live_eq, Mem.open_live, List.filter_append]
    have h1 : rs.filter (fun x => decide (x ∉ rs)) = [] :=
      List.filter_eq_nil_iff.mpr fun r hr => by simp [hr]
    have h2 : m.live.filter (fun x => decide (x ∉ rs)) = m.live :=
      List.filter_eq_self.mpr fun s hs => by
        simp only [decide_eq_true_eq]
        intro hsr
        exact Region.apart_ne (hfresh s hsr s hs) rfl
    rw [h1, h2, List.nil_append]
  thread := rfl

private theorem word_add_sub_cancel (ptr x : Word) : ptr + BitVec.ofNat 64 (x - ptr).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

theorem Mem.close_write_inside_eqv {m : Mem} {rs : List Region} {ptr : Word} {cs : Cells}
    (hm : m.Ok) (hfresh : ∀ r ∈ rs, ∀ s ∈ m.live, r.apart s = true)
    (hinside : ∀ i < cs.length, ∃ r ∈ rs,
      r.base.toNat ≤ (ptr + BitVec.ofNat 64 i).toNat ∧
      (ptr + BitVec.ofNat 64 i).toNat < r.base.toNat + r.size) :
    Mem.Eqv (((m.open rs).write ptr cs).close rs) m where
  byte x := by
    rw [Mem.close_byte_eq]
    split
    · rename_i hany
      simp only [List.any_eq_true, decide_eq_true_eq] at hany
      obtain ⟨r, hr, hrx⟩ := hany
      cases hb : m.byte x with
      | none => rfl
      | some v =>
        obtain ⟨s, hs, hhas⟩ := hm.tidy x v hb
        exact absurd (Region.apart_no_byte (hfresh r hr s hs) hrx hhas) id
    · rename_i hnot
      have hout : cs.length ≤ (x - ptr).toNat := by
        cases hcmp : decide ((x - ptr).toNat < cs.length) with
        | false => exact Nat.le_of_not_lt (of_decide_eq_false hcmp)
        | true =>
          obtain ⟨r, hr, hrx⟩ := hinside (x - ptr).toNat (of_decide_eq_true hcmp)
          rw [word_add_sub_cancel] at hrx
          exact absurd (List.any_eq_true.mpr ⟨r, hr, decide_eq_true hrx⟩) hnot
      rw [Mem.write_byte_outside hout, Mem.open_byte]
  live := by
    rw [Mem.close_live_eq, Mem.write_live_eq, Mem.open_live, List.filter_append]
    have h1 : rs.filter (fun x => decide (x ∉ rs)) = [] :=
      List.filter_eq_nil_iff.mpr fun r hr => by simp [hr]
    have h2 : m.live.filter (fun x => decide (x ∉ rs)) = m.live :=
      List.filter_eq_self.mpr fun s hs => by
        simp only [decide_eq_true_eq]
        intro hsr
        exact Region.apart_ne (hfresh s hsr s hs) rfl
    rw [h1, h2, List.nil_append]
  thread := by
    rw [Mem.close_thread_eq, Mem.write_thread_eq, Mem.open_thread]

theorem Step.silent_at {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {c : Choice} {s' : State}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (h : stepInst W.toFixed M c fr rest m i = .next s') :
    Step W M ⟨fr :: rest, m⟩ [] s' :=
  .silent (by unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; exact h)

theorem Step.silent_all {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m m' : Mem} {b : Block} {i : Inst} {v : Option Val}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hns : i.op ≠ .slot)
    (ha : ∀ fill, act W.toFixed M.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed M.tab fr.env)) = .val v m') :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .next ⟨fr.after i.res v :: rest, m'⟩ := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right hns, ha c.fill]; rfl

theorem Step.br_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b bt : Block} {t : Target}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .br t) (hbt : M.block? fr.fn t.blk = some bt) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨{ fr with blk := t.blk, pos := 0,
                        env := bind bt.params (t.args.map (opnd W.toFixed M.tab fr.env)) fr.env } :: rest, m⟩ := by
  intro c
  unfold step; simp [hb, hi, ht, stepTerm, jump, hbt]

theorem Step.cbr_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b bt : Block} {cond : Opnd} {t f : Target}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .cbr cond t f)
    (hbt : M.block? fr.fn (if (opnd W.toFixed M.tab fr.env cond).isTrue then t else f).blk = some bt) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨{ fr with blk := (if (opnd W.toFixed M.tab fr.env cond).isTrue then t else f).blk,
                        pos := 0,
                        env := bind bt.params
                          ((if (opnd W.toFixed M.tab fr.env cond).isTrue then t else f).args.map
                            (opnd W.toFixed M.tab fr.env)) fr.env } :: rest, m⟩ := by
  intro c
  unfold step; simp [hb, hi, ht, stepTerm, jump, hbt]

theorem Step.slot_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {r : Region}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .slot) (hr : fr.slots[fr.pos]? = some r) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (.addr r.base)) :: rest, m⟩ := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst; rw [ite_eq_left hop, hr]

theorem Step.ret_top {W : World} {M : Module} {fr : Frame} {m : Mem}
    {b : Block} {o : Option Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .ret o) :
    ∀ c, step W.toFixed M c ⟨[fr], m⟩ =
      .fin (.ret (o.map (opnd W.toFixed M.tab fr.env)) (m.close fr.slots)) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi, ht]; rfl

theorem Step.ret_pop {W : World} {M : Module} {fr g : Frame} {tl : List Frame}
    {m : Mem} {b : Block} {o : Option Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .ret o) :
    ∀ c, step W.toFixed M c ⟨fr :: g :: tl, m⟩ =
      .next ⟨{ g with env := give g.env fr.dest (o.map (opnd W.toFixed M.tab fr.env)) } :: tl,
             m.close fr.slots⟩ := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi, ht]; rfl

theorem Must.back_ret {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {o : Option Opnd} {d : Dest} {post : Option Val → Mem → Prop}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .ret o) (hd : fr.dest = d)
    (hp : post (o.map (opnd W.toFixed M.tab fr.env)) (m.close fr.slots)) :
    Must W M (Back W M rest d post) ⟨fr :: rest, m⟩ :=
  .here ⟨fr, b, o, rfl, hd, hb, hi, ht, hp⟩

theorem Step.load_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {t : Ty} {a : Opnd} {ptr : Word} {c : Choice}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .load) (hty : i.ty = some t) (hargs : i.args = [a])
    (hptr : (opnd W.toFixed M.tab fr.env a).word = ptr)
    (hr : m.reach ptr (M.tab.types.lay t).size false = none) :
    step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (M.tab.types.load t (m.raw ptr c.fill))) :: rest, m⟩ := by
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by rw [hop]; decide)]
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.false_or,
    Option.getD_some, List.getD_cons_zero, hptr, loadAt, hr]
  rfl

theorem Step.load_holds_indep {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {t : Ty} {a : Opnd} {ptr : Word} {bs : List UInt8}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .load) (hty : i.ty = some t) (hargs : i.args = [a])
    (hptr : (opnd W.toFixed M.tab fr.env a).word = ptr)
    (hholds : m.Holds ptr bs) (hlen : bs.length = (M.tab.types.lay t).size)
    (hdep : ∀ f1 f2 : Raw, (∀ j < (M.tab.types.lay t).size, f1 j = f2 j) →
      M.tab.types.load t f1 = M.tab.types.load t f2) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (M.tab.types.load t fun j => bs.getD j 0)) :: rest, m⟩ := by
  intro c
  rw [Step.load_ok hb hi hop hty hargs hptr (hlen ▸ hholds.1)]
  have heq : M.tab.types.load t (m.raw ptr c.fill) = M.tab.types.load t fun j => bs.getD j 0 := by
    apply hdep
    intro j hj
    rw [← hlen] at hj
    have hget : bs[j]? = some (bs.getD j 0) := by
      rw [List.getElem?_eq_getElem hj]
      simp [List.getD_eq_getElem?_getD, hj]
    simp only [Mem.raw, hholds.2 j (bs.getD j 0) hget, Option.getD_some]
  rw [heq]

theorem Step.load_u8 {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {t : Ty} {a : Opnd} {ptr : Word} {byte : UInt8}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .load) (hty : i.ty = some t) (hargs : i.args = [a])
    (hk : M.tab.types.key t = .int false .w8) (hl : (M.tab.types.lay t).size = 1)
    (hptr : (opnd W.toFixed M.tab fr.env a).word = ptr)
    (hr : m.reach ptr 1 false = none) (hbyte : m.byte ptr = some byte) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (.int (byte.toNat : Int))) :: rest, m⟩ := by
  intro c
  have hholds : m.Holds ptr [byte] := ⟨by simpa using hr, fun k x hx => by
    cases k with
    | zero => simp at hx; subst hx; simpa using hbyte
    | succ k => simp at hx⟩
  have hstep := Step.load_holds_indep (rest := rest) (bs := [byte]) hb hi hop hty hargs hptr hholds
    (by simp [hl])
    (fun f1 f2 heq => by
      unfold Types.load Types.depth
      simp only [Types.decode, hk, Raw.nat, Raw.at, IntW.bits, Nat.reduceDiv, List.range_one,
        List.map_cons, List.map_nil, Nat.add_zero, nat, heq 0 (by omega)])
    c
  rw [hstep]
  have hval : M.tab.types.load t (fun j => ([byte] : List UInt8).getD j 0) = .int (byte.toNat : Int) := by
    unfold Types.load Types.depth
    simp only [Types.decode, hk, Raw.nat, Raw.at, IntW.bits, Nat.reduceDiv, List.range_one,
      List.map_cons, List.map_nil, Nat.add_zero, List.getD_cons_zero, nat, IT.wrap, IT.rep]
    have hlt : byte.toNat < 256 := byte.toNat_lt
    change Val.int (if (false = true ∧ _) then _ else (((byte.toNat : Int) % 256).toNat : Int)) = Val.int (byte.toNat : Int)
    rw [ite_eq_right (by simp)]
    congr 1
    omega
  rw [hval]

theorem Ends.load_wrong {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {t : Ty} {a : Opnd} {ptr : Word} {w : Wrong}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .load) (hty : i.ty = some t) (hargs : i.args = [a])
    (hptr : (opnd W.toFixed M.tab fr.env a).word = ptr)
    (hr : m.reach ptr (M.tab.types.lay t).size false = some w) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.wrong w) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by rw [hop]; decide)]
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.false_or,
    Option.getD_some, List.getD_cons_zero, hptr, loadAt, hr]
  rfl

theorem Step.store_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {ta : Ty} {pa va : Opnd} {restTys : List (Option Ty)}
    {ptr : Word}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .store ∨ i.op = .storeStream)
    (hargs : i.args = [pa, va]) (htys : i.tys = some ta :: restTys)
    (hptr : (opnd W.toFixed M.tab fr.env pa).word = ptr)
    (hr : m.reach ptr (M.tab.types.lay (M.tab.types.pointee ta)).size true = none) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res none :: rest,
             m.write ptr (M.tab.types.store (M.tab.types.pointee ta) (opnd W.toFixed M.tab fr.env va))⟩ := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rcases hop with hop | hop <;>
    (rw [ite_eq_right (by rw [hop]; decide)]
     simp only [hop, hargs, htys, List.map_cons, List.map_nil]
     unfold act
     simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.false_or,
       List.getD_cons_zero, List.getD_cons_succ, Option.getD_some, hptr, storeAt, hr]
     rfl)

theorem Ends.store_wrong {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {ta : Ty} {pa va : Opnd} {restTys : List (Option Ty)}
    {ptr : Word} {w : Wrong}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .store ∨ i.op = .storeStream)
    (hargs : i.args = [pa, va]) (htys : i.tys = some ta :: restTys)
    (hptr : (opnd W.toFixed M.tab fr.env pa).word = ptr)
    (hr : m.reach ptr (M.tab.types.lay (M.tab.types.pointee ta)).size true = some w) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.wrong w) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rcases hop with hop | hop <;>
    (rw [ite_eq_right (by rw [hop]; decide)]
     simp only [hop, hargs, htys, List.map_cons, List.map_nil]
     unfold act
     simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.false_or,
       List.getD_cons_zero, Option.getD_some, hptr, storeAt, hr]
     rfl)

theorem Step.checkBounds_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {a1 a2 : Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .checkBounds) (hargs : i.args = [a1, a2])
    (hlt : (opnd W.toFixed M.tab fr.env a1).toInt < (opnd W.toFixed M.tab fr.env a2).toInt) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .next ⟨fr.after i.res none :: rest, m⟩ := by
  refine Step.silent_all hb hi (by rw [hop]; decide) fun fill => ?_
  simp only [hop, hargs, List.map_cons, List.map_nil]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, hlt]

theorem Ends.checkBounds_trap {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {a1 a2 : Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .checkBounds) (hargs : i.args = [a1, a2])
    (hge : (opnd W.toFixed M.tab fr.env a2).toInt ≤ (opnd W.toFixed M.tab fr.env a1).toInt) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.trap .bounds i.site m) := by
  intro c
  have hnot : ¬ (opnd W.toFixed M.tab fr.env a1).toInt < (opnd W.toFixed M.tab fr.env a2).toInt := by omega
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by rw [hop]; decide)]
  simp only [hop, hargs, List.map_cons, List.map_nil]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, hnot, stepAct]

theorem Ends.panic {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {k : TrapKind}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .panic k) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.trap k i.site m) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by simp [hop])]
  simp only [hop]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, stepAct]

theorem Ends.arith_trap {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {o : Arith} {t : Ty} {a1 a2 : Opnd} {k : TrapKind}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .arith o) (hty : i.ty = some t) (hargs : i.args = [a1, a2])
    (hnp : M.tab.types.param (.arith o) t (M.tab.types.keysOf i.tys) = false)
    (htrap : o.run (M.tab.types.key t).it
      (opnd W.toFixed M.tab fr.env a1).toInt (opnd W.toFixed M.tab fr.env a2).toInt = .trap k) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.trap k i.site m) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by simp [hop])]
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  have hp : M.tab.types.param (.arith o) t (i.tys.map fun u => match u with | some u => M.tab.types.key u | none => .int true .w64) = false := hnp
  simp only [Option.getD_some]
  rw [ite_eq_right (by intro he; have := he.symm.trans hp; cases this)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, htrap, stepAct]

theorem Ends.unreachable_wrong {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none)
    (ht : b.term = .unreachable) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.wrong .unreachable) := by
  intro c
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi, ht]; rfl

theorem Step.sliceLen_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {a : Opnd} {ptr len : Word}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .sliceLen) (hargs : i.args = [a])
    (hval : opnd W.toFixed M.tab fr.env a = .fat ptr len) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .next ⟨fr.after i.res (some (.int len.toNat)) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by rw [hop]; decide) fun fill => ?_
  simp only [hop, hargs, List.map_cons, List.map_nil]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, hval]

theorem Step.slicePtr_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {a : Opnd} {ptr : Word}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .slicePtr) (hargs : i.args = [a])
    (hval : (opnd W.toFixed M.tab fr.env a).word = ptr) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = .next ⟨fr.after i.res (some (.addr ptr)) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by rw [hop]; decide) fun fill => ?_
  simp only [hop, hargs, List.map_cons, List.map_nil]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, hval]

theorem Step.addrElem_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {pa ia : Opnd} {ta : Ty} {restTys : List (Option Ty)}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .addrElem) (hargs : i.args = [pa, ia]) (htys : i.tys = some ta :: restTys) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (.addr ((opnd W.toFixed M.tab fr.env pa).word +
        BitVec.ofInt 64 ((opnd W.toFixed M.tab fr.env ia).toInt * M.tab.types.elem ta)))) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by simp [hop]) fun fill => ?_
  simp only [hop, hargs, htys, List.map_cons, List.map_nil]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar]

theorem Step.cast_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {ca : Cast} {t : Ty} {a : Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .cast ca) (hty : i.ty = some t) (hargs : i.args = [a])
    (hnp : M.tab.types.param (.cast ca) t (M.tab.types.keysOf i.tys) = false) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (ca.run M.tab.types t (opnd W.toFixed M.tab fr.env a))) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by simp [hop]) fun fill => ?_
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  have hp : M.tab.types.param (.cast ca) t (i.tys.map fun u => match u with | some u => M.tab.types.key u | none => .int true .w64) = false := hnp
  simp only [Option.getD_some]
  rw [ite_eq_right (by intro he; have := he.symm.trans hp; cases this)]
  simp only [List.getD_cons_zero]

theorem Step.total_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {o : Total} {t : Ty} {a1 a2 : Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .total o) (hty : i.ty = some t) (hargs : i.args = [a1, a2])
    (hnp : M.tab.types.param (.total o) t (M.tab.types.keysOf i.tys) = false) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (o.run M.tab.types t ((i.tys.getD 0 none).getD 0)
        (opnd W.toFixed M.tab fr.env a1) (opnd W.toFixed M.tab fr.env a2))) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by simp [hop]) fun fill => ?_
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  have hp : M.tab.types.param (.total o) t (i.tys.map fun u => match u with | some u => M.tab.types.key u | none => .int true .w64) = false := hnp
  simp only [Option.getD_some]
  rw [ite_eq_right (by intro he; have := he.symm.trans hp; cases this)]
  simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem Step.enumMake_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {v : Nat}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .enumMake v) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some (.enm v (i.args.map (opnd W.toFixed M.tab fr.env)))) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by simp [hop]) fun fill => ?_
  simp only [hop]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar]

theorem Step.arith_ok {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {o : Arith} {t : Ty} {a1 a2 : Opnd} {z : Int}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .arith o) (hty : i.ty = some t) (hargs : i.args = [a1, a2])
    (hnp : M.tab.types.param (.arith o) t (M.tab.types.keysOf i.tys) = false)
    (hok : o.run (M.tab.types.key t).it
      (opnd W.toFixed M.tab fr.env a1).toInt (opnd W.toFixed M.tab fr.env a2).toInt = .ok z) :
    ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      .next ⟨fr.after i.res (some ((M.tab.types.key t).val z)) :: rest, m⟩ := by
  refine Step.silent_all hb hi (by simp [hop]) fun fill => ?_
  simp only [hop, hty, hargs, List.map_cons, List.map_nil]
  unfold act
  have hp : M.tab.types.param (.arith o) t (i.tys.map fun u => match u with | some u => M.tab.types.key u | none => .int true .w64) = false := hnp
  simp only [Option.getD_some]
  rw [ite_eq_right (by intro he; have := he.symm.trans hp; cases this)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, hok]

private theorem step_cons_map {F : Fixed} {M : Module} {c : Choice}
    {fr1 fr2 : Frame} {tl1 : List Frame} {m : Mem}
    (hfn : fr2.fn = fr1.fn) (hblk : fr2.blk = fr1.blk) (hpos : fr2.pos = fr1.pos)
    (henv : fr2.env = fr1.env) (hsl : fr2.slots = fr1.slots) :
    (∀ frs' m', step F M c ⟨fr1 :: tl1, m⟩ = .next ⟨frs', m'⟩ →
      (∃ x, frs' = x :: tl1 ∧ x.dest = fr1.dest ∧ (∀ (tl : List Frame),
        step F M c ⟨fr2 :: tl, m⟩ =
          .next ⟨{ x with dest := fr2.dest } :: tl, m'⟩)) ∨
      (∃ x1 x2, frs' = x1 :: x2 :: tl1 ∧ x2.dest = fr1.dest ∧ (∀ (tl : List Frame),
        step F M c ⟨fr2 :: tl, m⟩ =
          .next ⟨x1 :: { x2 with dest := fr2.dest } :: tl, m'⟩)) ∨
      (∃ g tl0 v, tl1 = g :: tl0 ∧ frs' = { g with env := give g.env fr1.dest v } :: tl0 ∧
        ∀ (g2 : Frame) (tl2 : List Frame),
          step F M c ⟨fr2 :: g2 :: tl2, m⟩ =
            .next ⟨{ g2 with env := give g2.env fr2.dest v } :: tl2, m'⟩)) := by
  intro frs' m' h
  unfold step at h; dsimp only at h
  cases hb : M.block? fr1.fn fr1.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h; dsimp only at h
    cases hi : b.insts[fr1.pos]? with
    | some i =>
      rw [hi] at h; dsimp only at h
      unfold stepInst at h
      by_cases hslot : i.op = .slot
      · rw [ite_eq_left hslot] at h
        cases hs : fr1.slots[fr1.pos]? with
        | none => rw [hs] at h; cases h
        | some r =>
          rw [hs] at h; cases h
          refine .inl ⟨fr1.after i.res (some (.addr r.base)), rfl, rfl, fun tl => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi]; dsimp only
          unfold stepInst; rw [ite_eq_left hslot, hsl, hpos, hs]
          congr 2; simp [Frame.after, henv, hsl, hfn, hblk, hpos]
      · rw [ite_eq_right hslot] at h
        cases ha : act F M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr1.env)) with
        | val v m1 =>
          rw [ha] at h; cases h
          refine .inl ⟨fr1.after i.res v, rfl, rfl, fun tl => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi]; dsimp only
          unfold stepInst; rw [ite_eq_right hslot, henv, ha]
          simp only [stepAct, Frame.after, henv, hsl, hfn, hblk, hpos]
        | trap k => rw [ha] at h; cases h
        | wrong w => rw [ha] at h; cases h
        | ask o as => rw [ha] at h; cases h
        | call f as st =>
          rw [ha] at h
          unfold stepAct at h; dsimp only at h
          by_cases hov : c.overflow = true
          · rw [ite_eq_left hov] at h; cases h
          · rw [ite_eq_right hov] at h
            cases hf : M.fn? f with
            | none => rw [hf] at h; cases h
            | some g0 =>
              rw [hf] at h; dsimp only at h
              cases hbd : g0.body with
              | none => rw [hbd] at h; cases h
              | some bs =>
                rw [hbd] at h; dsimp only at h
                by_cases hfit : g0.head.fits M.tab.types as (wants i st) = true
                · rw [ite_eq_left hfit] at h
                  cases he : enter M c f as (dest i.res st) m with
                  | go x1 m1 =>
                    rw [he] at h; cases h
                    refine .inr (.inl ⟨x1, fr1.after none none, rfl, rfl, fun tl => ?_⟩)
                    unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi]; dsimp only
                    unfold stepInst; rw [ite_eq_right hslot, henv, ha]
                    unfold stepAct; dsimp only
                    rw [ite_eq_right hov, hf]; dsimp only; rw [hbd]; dsimp only
                    rw [ite_eq_left hfit, he]
                    congr 2; simp [Frame.after, henv, hsl, hfn, hblk, hpos]
                  | noRoom => rw [he] at h; cases h
                  | bad => rw [he] at h; cases h
                · rw [ite_eq_right hfit] at h; cases h
    | none =>
      rw [hi] at h; dsimp only at h
      cases ht : b.term with
      | br t =>
        rw [ht] at h; dsimp only [stepTerm, jump] at h
        cases hbt : M.block? fr1.fn t.blk with
        | none => simp [hbt] at h
        | some bt =>
          simp only [hbt] at h; cases h
          refine .inl ⟨_, rfl, rfl, fun tl => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi, ht]
          simp only [stepTerm, jump, hfn, henv, hbt, hsl]
      | cbr cond t f =>
        rw [ht] at h; dsimp only [stepTerm, jump] at h
        cases hbt : M.block? fr1.fn (if (opnd F M.tab fr1.env cond).isTrue then t else f).blk with
        | none => simp [hbt] at h
        | some bt =>
          simp only [hbt] at h; cases h
          refine .inl ⟨_, rfl, rfl, fun tl => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi, ht]
          simp only [stepTerm, jump, hfn, henv, hbt, hsl]
      | switch cond cs d' =>
        rw [ht] at h; dsimp only [stepTerm, jump] at h
        cases hbt : M.block? fr1.fn (((cs.find? (·.1 == (opnd F M.tab fr1.env cond).toInt)).map (·.2)).getD d').blk with
        | none => simp [hbt] at h
        | some bt =>
          simp only [hbt] at h; cases h
          refine .inl ⟨_, rfl, rfl, fun tl => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi, ht]
          simp only [stepTerm, jump, hfn, henv, hbt, hsl]
      | unreachable => rw [ht] at h; cases h
      | ret o =>
        rw [ht] at h
        cases tl1 with
        | nil => simp [stepTerm] at h
        | cons g tl0 =>
          simp only [stepTerm] at h; cases h
          refine .inr (.inr ⟨g, tl0, o.map (opnd F M.tab fr1.env), rfl, rfl, fun g2 tl2 => ?_⟩)
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi, ht]
          simp only [stepTerm, henv, hsl]

private theorem step_cons_ask_exact {F : Fixed} {M : Module} {c : Choice}
    {fr1 fr2 : Frame} {tl1 : List Frame} {m : Mem} {o : Ask} {as : List Val} {k : List UInt8 → Mem → State}
    (hfn : fr2.fn = fr1.fn) (hblk : fr2.blk = fr1.blk) (hpos : fr2.pos = fr1.pos)
    (henv : fr2.env = fr1.env)
    (h : step F M c ⟨fr1 :: tl1, m⟩ = .ask o as k) :
    ∃ (res : Option Vid) (ty : Option Ty),
      (∀ r m', k r m' = ⟨fr1.after res (answer M.tab.types ty r) :: tl1, m'⟩) ∧
      (∀ (tl2 : List Frame),
        step F M c ⟨fr2 :: tl2, m⟩ =
          .ask o as fun r m' => ⟨fr2.after res (answer M.tab.types ty r) :: tl2, m'⟩) := by
  unfold step at h; dsimp only at h
  cases hb : M.block? fr1.fn fr1.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h; dsimp only at h
    cases hi : b.insts[fr1.pos]? with
    | some i =>
      rw [hi] at h; dsimp only at h
      unfold stepInst at h
      by_cases hslot : i.op = .slot
      · rw [ite_eq_left hslot] at h
        cases hs : fr1.slots[fr1.pos]? with
        | none => rw [hs] at h; cases h
        | some r => rw [hs] at h; cases h
      · rw [ite_eq_right hslot] at h
        cases ha : act F M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr1.env)) with
        | val _ _ => rw [ha] at h; cases h
        | trap _ => rw [ha] at h; cases h
        | wrong _ => rw [ha] at h; cases h
        | ask o' as' =>
          rw [ha] at h; cases h
          refine ⟨i.res, i.ty, fun _ _ => rfl, fun tl2 => ?_⟩
          unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi]; dsimp only
          unfold stepInst; rw [ite_eq_right hslot, henv, ha]; rfl
        | call f as' st =>
          rw [ha] at h
          unfold stepAct at h; dsimp only at h
          by_cases hov : c.overflow = true
          · rw [ite_eq_left hov] at h; cases h
          · rw [ite_eq_right hov] at h
            cases hf : M.fn? f with
            | none => rw [hf] at h; cases h
            | some g0 =>
              rw [hf] at h; dsimp only at h
              cases hbd : g0.body with
              | none =>
                rw [hbd] at h; cases h
                refine ⟨i.res, i.ty, fun _ _ => rfl, fun tl2 => ?_⟩
                unfold step; dsimp only; rw [hfn, hblk, hb]; dsimp only; rw [hpos, hi]; dsimp only
                unfold stepInst; rw [ite_eq_right hslot, henv, ha]
                unfold stepAct; dsimp only; rw [ite_eq_right hov, hf]; dsimp only; rw [hbd]
              | some bs =>
                rw [hbd] at h; dsimp only at h
                by_cases hfit : g0.head.fits M.tab.types as' (wants i st) = true
                · rw [ite_eq_left hfit] at h
                  cases he : enter M c f as' (dest i.res st) m <;> rw [he] at h <;> cases h
                · rw [ite_eq_right hfit] at h; cases h
    | none =>
      rw [hi] at h; dsimp only at h
      cases ht : b.term with
      | br t => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | cbr cond t f => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | switch cond cs d' => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | unreachable => rw [ht] at h; cases h
      | ret o => rw [ht] at h; cases tl1 <;> simp [stepTerm] at h

private theorem step_cons_trap {F : Fixed} {M : Module} {c : Choice}
    {fr1 fr2 : Frame} {tl1 : List Frame} {m m1 : Mem} {k : TrapKind} {site : Option Nat}
    (hfn : fr2.fn = fr1.fn) (hblk : fr2.blk = fr1.blk) (hpos : fr2.pos = fr1.pos)
    (henv : fr2.env = fr1.env) (hsl : fr2.slots = fr1.slots)
    (h : step F M c ⟨fr1 :: tl1, m⟩ = .fin (.trap k site m1)) :
    ∀ tl2, step F M c ⟨fr2 :: tl2, m⟩ = .fin (.trap k site m1) := by
  intro tl2
  unfold step at h ⊢; dsimp only at h ⊢
  rw [hfn, hblk]
  cases hb : M.block? fr1.fn fr1.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    simp only [hb] at h; dsimp only at h ⊢
    rw [hpos]
    cases hi : b.insts[fr1.pos]? with
    | some i =>
      simp only [hi] at h; dsimp only at h ⊢
      unfold stepInst at h ⊢
      rw [hsl, henv]
      by_cases hslot : i.op = .slot
      · simp only [hslot, ite_true] at h
        cases hs : fr1.slots[fr1.pos]? <;> rw [hs] at h <;> cases h
      · simp only [hslot, ite_false] at h ⊢
        cases ha : act F M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr1.env)) with
        | val _ _ => rw [ha] at h; cases h
        | trap k' => rw [ha] at h; exact h
        | wrong _ => rw [ha] at h; cases h
        | ask _ _ => rw [ha] at h; cases h
        | call f as' st =>
          rw [ha] at h
          unfold stepAct at h ⊢; dsimp only at h ⊢
          by_cases hov : c.overflow = true
          · rw [ite_eq_left hov] at h ⊢; exact h
          · rw [ite_eq_right hov] at h
            cases hf : M.fn? f with
            | none => rw [hf] at h; cases h
            | some g0 =>
              rw [hf] at h; dsimp only at h
              cases hbd : g0.body with
              | none => rw [hbd] at h; cases h
              | some bs =>
                rw [hbd] at h; dsimp only at h
                by_cases hfit : g0.head.fits M.tab.types as' (wants i st) = true
                · rw [ite_eq_left hfit] at h
                  cases he : enter M c f as' (dest i.res st) m <;> rw [he] at h <;> cases h
                · rw [ite_eq_right hfit] at h; cases h
    | none =>
      rw [hi] at h; dsimp only at h
      cases ht : b.term with
      | br t => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | cbr cond t f => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | switch cond cs d' => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | unreachable => rw [ht] at h; cases h
      | ret o => rw [ht] at h; cases tl1 <;> simp [stepTerm] at h

private theorem step_singleton_ret {F : Fixed} {M : Module} {c : Choice}
    {fr1 : Frame} {m m1 : Mem} {v : Option Val} {d : Dest} {g : Frame} {rest : List Frame}
    (h : step F M c ⟨[fr1], m⟩ = .fin (.ret v m1)) :
    step F M c ⟨{ fr1 with dest := d } :: g :: rest, m⟩ =
      .next ⟨{ g with env := give g.env d v } :: rest, m1⟩ := by
  unfold step at h ⊢; dsimp only at h ⊢
  cases hb : M.block? fr1.fn fr1.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    simp only [hb] at h; dsimp only at h ⊢
    cases hi : b.insts[fr1.pos]? with
    | some i =>
      simp only [hi] at h
      unfold stepInst at h
      by_cases hslot : i.op = .slot
      · simp only [hslot, ite_true] at h
        cases hs : fr1.slots[fr1.pos]? <;> rw [hs] at h <;> cases h
      · simp only [hslot, ite_false] at h
        cases ha : act F M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr1.env)) with
        | val _ _ => rw [ha] at h; cases h
        | trap _ => rw [ha] at h; cases h
        | wrong _ => rw [ha] at h; cases h
        | ask _ _ => rw [ha] at h; cases h
        | call f as' st =>
          rw [ha] at h
          unfold stepAct at h; dsimp only at h
          by_cases hov : c.overflow = true
          · rw [ite_eq_left hov] at h; cases h
          · rw [ite_eq_right hov] at h
            cases hf : M.fn? f with
            | none => rw [hf] at h; cases h
            | some g0 =>
              rw [hf] at h; dsimp only at h
              cases hbd : g0.body with
              | none => rw [hbd] at h; cases h
              | some bs =>
                rw [hbd] at h; dsimp only at h
                by_cases hfit : g0.head.fits M.tab.types as' (wants i st) = true
                · rw [ite_eq_left hfit] at h
                  cases he : enter M c f as' (dest i.res st) m <;> rw [he] at h <;> cases h
                · rw [ite_eq_right hfit] at h; cases h
    | none =>
      simp only [hi] at h; dsimp only at h ⊢
      cases ht : b.term with
      | br t => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | cbr cond t f => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | switch cond cs d' => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
      | unreachable => rw [ht] at h; cases h
      | ret o =>
        rw [ht] at h
        simp only [stepTerm] at h ⊢
        cases h; rfl

private theorem step_frame {W : World} {M : Module} {c : Choice} {frs frs' rest : List Frame}
    {m m' : Mem} (h : step W.toFixed M c ⟨frs, m⟩ = .next ⟨frs', m'⟩) :
    step W.toFixed M c ⟨frs ++ rest, m⟩ = .next ⟨frs' ++ rest, m'⟩ := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    rcases step_cons_map (fr1 := fr) (fr2 := fr) (tl1 := tl) rfl rfl rfl rfl rfl frs' m' h with
      ⟨x, rfl, hxd, hx⟩ | ⟨x1, x2, rfl, hx2d, hx⟩ | ⟨g, tl0, v, rfl, rfl, hx⟩
    · have := hx (tl ++ rest); rw [← hxd] at this; exact this
    · have := hx (tl ++ rest); rw [← hx2d] at this; exact this
    · have := hx g (tl0 ++ rest); exact this

private theorem step_frame_ask {W : World} {M : Module} {c : Choice} {frs rest : List Frame}
    {m : Mem} {o : Ask} {as : List Val} {k : List UInt8 → Mem → State}
    (h : step W.toFixed M c ⟨frs, m⟩ = .ask o as k) :
    ∃ k', step W.toFixed M c ⟨frs ++ rest, m⟩ = .ask o as k' ∧
      ∀ r m', k' r m' = ⟨(k r m').frames ++ rest, (k r m').mem⟩ := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    obtain ⟨res, ty, hk, hst⟩ := step_cons_ask_exact (fr1 := fr) (fr2 := fr) rfl rfl rfl rfl h
    exact ⟨fun r m' => ⟨fr.after res (answer M.tab.types ty r) :: tl ++ rest, m'⟩,
      hst (tl ++ rest), fun r m' => by simp [hk r m']⟩

theorem Runs.frame {W : World} {M : Module} {frs frs' rest : List Frame}
    {m m' : Mem} {tr : List Event}
    (h : Runs W M ⟨frs, m⟩ tr ⟨frs', m'⟩) :
    Runs W M ⟨frs ++ rest, m⟩ tr ⟨frs' ++ rest, m'⟩ := by
  generalize hs1 : (⟨frs, m⟩ : State) = s1 at h
  generalize hs2 : (⟨frs', m'⟩ : State) = s2 at h
  induction h generalizing frs m frs' m' with
  | here s =>
    cases hs1; cases hs2
    exact .here _
  | @more s1 tr1 sm tr2 s2 hstep hrest ih =>
    cases hs1; cases hs2
    cases hstep with
    | silent hs =>
      obtain ⟨fmid, mmid⟩ := sm
      exact .more (.silent (step_frame hs)) (ih rfl rfl)
    | @outside c _ o as k r seen m1 hs hout =>
      obtain ⟨k', hk', heq⟩ := step_frame_ask (rest := rest) hs
      refine .more (.outside hk' hout) ?_
      rw [heq]
      exact ih rfl rfl

private def patchBottom (d : Dest) (g : Frame) (rest : List Frame) : List Frame → List Frame
  | [] => g :: rest
  | [fr] => { fr with dest := d } :: g :: rest
  | fr :: tl => fr :: patchBottom d g rest tl

private theorem patchBottom_head {d : Dest} {g : Frame} {rest : List Frame} {fr : Frame} {tl : List Frame} :
    ∃ fr' tl', patchBottom d g rest (fr :: tl) = fr' :: tl' ∧
      fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pos = fr.pos ∧ fr'.env = fr.env ∧ fr'.slots = fr.slots ∧
      (∀ x : Frame, x.dest = fr.dest → patchBottom d g rest (x :: tl) = { x with dest := fr'.dest } :: tl') ∧
      (∀ x1 x2 : Frame, x2.dest = fr.dest → patchBottom d g rest (x1 :: x2 :: tl) = x1 :: { x2 with dest := fr'.dest } :: tl') := by
  cases tl with
  | nil =>
    exact ⟨{ fr with dest := d }, g :: rest, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons a as =>
    exact ⟨fr, patchBottom d g rest (a :: as), rfl, rfl, rfl, rfl, rfl, rfl,
      fun x hx => by cases x; simp only [patchBottom]; simp only at hx; subst hx; rfl,
      fun x1 x2 hx => by cases x2; simp only [patchBottom]; simp only at hx; subst hx; rfl⟩

private theorem step_patchBottom {W : World} {M : Module} {c : Choice} {frs frs' : List Frame}
    {m m' : Mem} {d : Dest} {g : Frame} {rest : List Frame}
    (h : step W.toFixed M c ⟨frs, m⟩ = .next ⟨frs', m'⟩) :
    step W.toFixed M c ⟨patchBottom d g rest frs, m⟩ = .next ⟨patchBottom d g rest frs', m'⟩ := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    obtain ⟨fr', tl', heq, hfn, hblk, hpos, henv, hsl, h1, h2⟩ :=
      patchBottom_head (d := d) (g := g) (rest := rest) (fr := fr) (tl := tl)
    rw [heq]
    rcases step_cons_map (fr1 := fr) (fr2 := fr') (tl1 := tl) hfn hblk hpos henv hsl frs' m' h with
      ⟨x, rfl, hxd, hx⟩ | ⟨x1, x2, rfl, hx2d, hx⟩ | ⟨g0, tl0, v, rfl, rfl, hx⟩
    · rw [h1 x hxd]; exact hx tl'
    · rw [h2 x1 x2 hx2d]; exact hx tl'
    · cases tl0 with
      | nil =>
        simp only [patchBottom] at heq ⊢
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact hx { g0 with dest := d } (g :: rest)
      | cons b bs =>
        simp only [patchBottom] at heq ⊢
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact hx g0 (patchBottom d g rest (b :: bs))

private theorem step_patchBottom_ask {W : World} {M : Module} {c : Choice} {frs : List Frame}
    {m : Mem} {o : Ask} {as : List Val} {k : List UInt8 → Mem → State} {d : Dest} {g : Frame} {rest : List Frame}
    (h : step W.toFixed M c ⟨frs, m⟩ = .ask o as k) :
    ∃ k', step W.toFixed M c ⟨patchBottom d g rest frs, m⟩ = .ask o as k' ∧
      ∀ r m', k' r m' = ⟨patchBottom d g rest (k r m').frames, (k r m').mem⟩ := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    obtain ⟨fr', tl', heq, hfn, hblk, hpos, henv, hsl, h1, _⟩ :=
      patchBottom_head (d := d) (g := g) (rest := rest) (fr := fr) (tl := tl)
    obtain ⟨res, ty, hk, hst⟩ := step_cons_ask_exact hfn hblk hpos henv h
    rw [heq]
    refine ⟨_, hst tl', fun r m' => ?_⟩
    rw [hk r m']; dsimp only; rw [h1 (fr.after res (answer M.tab.types ty r)) rfl]
    simp only [Frame.after, hfn, hblk, hpos, henv, hsl]

private theorem step_patchBottom_trap {W : World} {M : Module} {c : Choice} {frs : List Frame}
    {m m1 : Mem} {k : TrapKind} {site : Option Nat} {d : Dest} {g : Frame} {rest : List Frame}
    (h : step W.toFixed M c ⟨frs, m⟩ = .fin (.trap k site m1)) :
    step W.toFixed M c ⟨patchBottom d g rest frs, m⟩ = .fin (.trap k site m1) := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    obtain ⟨fr', tl', heq, hfn, hblk, hpos, henv, hsl, _, _⟩ :=
      patchBottom_head (d := d) (g := g) (rest := rest) (fr := fr) (tl := tl)
    rw [heq]
    exact step_cons_trap hfn hblk hpos henv hsl h tl'

private theorem step_patchBottom_ret {W : World} {M : Module} {c : Choice} {frs : List Frame}
    {m m1 : Mem} {v : Option Val} {d : Dest} {g : Frame} {rest : List Frame}
    (h : step W.toFixed M c ⟨frs, m⟩ = .fin (.ret v m1)) :
    step W.toFixed M c ⟨patchBottom d g rest frs, m⟩ =
      .next ⟨{ g with env := give g.env d v } :: rest, m1⟩ := by
  cases frs with
  | nil => simp [step] at h
  | cons fr tl =>
    cases tl with
    | nil => exact step_singleton_ret h
    | cons a as =>
      exfalso
      unfold step at h; dsimp only at h
      cases hb : M.block? fr.fn fr.blk with
      | none => rw [hb] at h; cases h
      | some b =>
        simp only [hb] at h
        cases hi : b.insts[fr.pos]? with
        | some i =>
          simp only [hi] at h
          unfold stepInst at h
          by_cases hslot : i.op = .slot
          · simp only [hslot, ite_true] at h
            cases hs : fr.slots[fr.pos]? <;> rw [hs] at h <;> cases h
          · simp only [hslot, ite_false] at h
            cases ha : act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed M.tab fr.env)) with
            | val _ _ => rw [ha] at h; cases h
            | trap _ => rw [ha] at h; cases h
            | wrong _ => rw [ha] at h; cases h
            | ask _ _ => rw [ha] at h; cases h
            | call f as' st =>
              rw [ha] at h; unfold stepAct at h; dsimp only at h
              by_cases hov : c.overflow = true
              · rw [ite_eq_left hov] at h; cases h
              · rw [ite_eq_right hov] at h
                cases hf : M.fn? f with
                | none => rw [hf] at h; cases h
                | some g0 =>
                  rw [hf] at h; dsimp only at h
                  cases hbd : g0.body with
                  | none => rw [hbd] at h; cases h
                  | some _ =>
                    rw [hbd] at h; dsimp only at h
                    by_cases hfit : g0.head.fits M.tab.types as' (wants i st) = true
                    · rw [ite_eq_left hfit] at h
                      cases he : enter M c f as' (dest i.res st) m <;> rw [he] at h <;> cases h
                    · rw [ite_eq_right hfit] at h; cases h
        | none =>
          simp only [hi] at h
          cases ht : b.term with
          | br t => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
          | cbr cond t f => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
          | switch cond cs d' => rw [ht] at h; dsimp only [stepTerm, jump] at h; split at h <;> cases h
          | unreachable => rw [ht] at h; cases h
          | ret o => rw [ht] at h; simp [stepTerm] at h

private theorem runs_patchBottom {W : World} {M : Module} {s s' : State} {tr : List Event}
    {d : Dest} {g : Frame} {rest : List Frame} (h : Runs W M s tr s') :
    Runs W M ⟨patchBottom d g rest s.frames, s.mem⟩ tr ⟨patchBottom d g rest s'.frames, s'.mem⟩ := by
  induction h with
  | here s => exact .here _
  | more hs _ ih =>
    cases hs with
    | silent hs => exact .more (.silent (step_patchBottom hs)) ih
    | outside hs hout =>
      obtain ⟨k', hk', heq⟩ := step_patchBottom_ask (d := d) (g := g) (rest := rest) hs
      refine .more (.outside hk' hout) ?_
      rw [heq]
      exact ih

theorem Ends.with_dest {W : World} {M : Module} {fr0 g : Frame} {tl : List Frame}
    {m0 m1 : Mem} {tr : List Event} {v : Option Val} {d : Dest}
    (h : Ends W M ⟨[fr0], m0⟩ tr (.ret v m1)) :
    Runs W M ⟨{ fr0 with dest := d } :: g :: tl, m0⟩ tr
      ⟨{ g with env := give g.env d v } :: tl, m1⟩ := by
  obtain ⟨s', c, hrun, hfin⟩ := h
  have h1 := runs_patchBottom (d := d) (g := g) (rest := tl) hrun
  have h2 := step_patchBottom_ret (d := d) (g := g) (rest := tl) hfin
  exact by simpa [patchBottom] using h1.append (Runs.one (.silent h2))

private theorem call_step_eq {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {f : FnId} {g : Fn} {bs : Array Block} {c : Choice}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f) (hno : c.overflow = false)
    (hf : M.fn? f = some g) (hbody : g.body = some bs)
    (hfits : g.head.fits M.tab.types (i.args.map (opnd W.toFixed M.tab fr.env)) (wants i false) = true) :
    step W.toFixed M c ⟨fr :: rest, m⟩ =
      match enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) (dest i.res false) m with
      | .go fr' m' => .next ⟨fr' :: fr.after none none :: rest, m'⟩
      | .noRoom => .noChoice
      | .bad => .fin (.wrong .badFn) := by
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by simp [hop])]
  simp only [hop]
  unfold act
  simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.false_or]
  unfold stepAct
  simp [hno, hf, hbody, wants] at hfits ⊢
  rw [ite_eq_left hfits]
  cases enter M c f (List.map (opnd W.toFixed M.tab fr.env) i.args) (dest i.res false) m <;> rfl

private theorem enter_with_dest {M : Module} {c : Choice} {f : FnId} {as : List Val}
    {m m' : Mem} {fr' : Frame} {d : Dest}
    (he : enter M c f as .none m = .go fr' m') :
    enter M c f as d m = .go { fr' with dest := d } m' := by
  unfold enter at he ⊢
  cases hbl : M.block? f 0 with
  | none => rw [hbl] at he; cases he
  | some b0 =>
    simp only [hbl] at he ⊢
    by_cases hlt : as.length < b0.params.length
    · rw [ite_eq_left hlt] at he; cases he
    · rw [ite_eq_right hlt] at he ⊢
      cases hp : place (slotLays M.tab.types b0) c.slots m.live with
      | none => rw [hp] at he; cases he
      | some rs => simp only [hp] at he ⊢; cases he; rfl

theorem Runs.call_ret {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m m1 : Mem} {b : Block} {i : Inst} {f : FnId} {g : Fn} {bs : Array Block}
    {c : Choice} {s0 : State} {tr : List Event} {v : Option Val}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f) (hno : c.overflow = false)
    (hf : M.fn? f = some g) (hbody : g.body = some bs)
    (hfits : g.head.fits M.tab.types (i.args.map (opnd W.toFixed M.tab fr.env)) (wants i false) = true)
    (hstart : start M c f (i.args.map (opnd W.toFixed M.tab fr.env)) m = some s0)
    (hend : Ends W M s0 tr (.ret v m1)) :
    Runs W M ⟨fr :: rest, m⟩ tr
      ⟨{ fr.after none none with env := give fr.env (dest i.res false) v } :: rest, m1⟩ := by
  unfold start at hstart
  cases he : enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) .none m with
  | noRoom => rw [he] at hstart; cases hstart
  | bad => rw [he] at hstart; cases hstart
  | go fr' m' =>
    rw [he] at hstart; cases hstart
    have hstep : step W.toFixed M c ⟨fr :: rest, m⟩ =
        .next ⟨{ fr' with dest := dest i.res false } :: fr.after none none :: rest, m'⟩ := by
      rw [call_step_eq hb hi hop hno hf hbody hfits, enter_with_dest he]
    have hrest := Ends.with_dest (g := fr.after none none) (tl := rest) (d := dest i.res false) hend
    have henv : (fr.after none none).env = fr.env := by simp [Frame.after, Env.set]
    rw [henv] at hrest
    exact by simpa using Runs.more (.silent hstep) hrest

theorem Ends.call_trap {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m m1 : Mem} {b : Block} {i : Inst} {f : FnId} {g : Fn} {bs : Array Block}
    {c : Choice} {s0 : State} {tr : List Event} {k : TrapKind} {site : Option Nat}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f) (hno : c.overflow = false)
    (hf : M.fn? f = some g) (hbody : g.body = some bs)
    (hfits : g.head.fits M.tab.types (i.args.map (opnd W.toFixed M.tab fr.env)) (wants i false) = true)
    (hstart : start M c f (i.args.map (opnd W.toFixed M.tab fr.env)) m = some s0)
    (hend : Ends W M s0 tr (.trap k site m1)) :
    Ends W M ⟨fr :: rest, m⟩ tr (.trap k site m1) := by
  unfold start at hstart
  cases he : enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) .none m with
  | noRoom => rw [he] at hstart; cases hstart
  | bad => rw [he] at hstart; cases hstart
  | go fr' m' =>
    rw [he] at hstart; cases hstart
    have hstep : step W.toFixed M c ⟨fr :: rest, m⟩ =
        .next ⟨{ fr' with dest := dest i.res false } :: fr.after none none :: rest, m'⟩ := by
      rw [call_step_eq hb hi hop hno hf hbody hfits, enter_with_dest he]
    obtain ⟨s', c', hrun, hfin⟩ := hend
    have h1 := runs_patchBottom (d := dest i.res false) (g := fr.after none none) (rest := rest) hrun
    have h2 := step_patchBottom_trap (d := dest i.res false) (g := fr.after none none) (rest := rest) hfin
    exact ⟨_, c', by simpa [patchBottom] using Runs.more (.silent hstep) h1, h2⟩

theorem Ends.call_overflow {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {f : FnId} {c : Choice}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f) (hov : c.overflow = true) :
    step W.toFixed M c ⟨fr :: rest, m⟩ = .fin (.trap .stackOverflow none m) := by
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by simp [hop])]
  simp only [hop]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, stepAct, hov]

theorem Step.call_extern {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m m' : Mem} {b : Block} {i : Inst} {f : FnId} {g : Fn} {c : Choice}
    {r seen : List UInt8}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f) (hno : c.overflow = false)
    (hf : M.fn? f = some g) (hbody : g.body = none)
    (hout : W.outside (.extern f) (i.args.map (opnd W.toFixed M.tab fr.env)) m r seen m') :
    Step W M ⟨fr :: rest, m⟩
      [⟨.extern f, i.args.map (opnd W.toFixed M.tab fr.env), r, seen⟩]
      ⟨fr.after i.res (answer M.tab.types i.ty r) :: rest, m'⟩ := by
  refine .outside (c := c) (M := M) (s := ⟨fr :: rest, m⟩)
    (k := fun r m' => ⟨fr.after i.res (answer M.tab.types i.ty r) :: rest, m'⟩) ?_ hout
  unfold step; dsimp only; rw [hb]; dsimp only; rw [hi]; dsimp only; unfold stepInst
  rw [ite_eq_right (by simp [hop])]
  simp only [hop]
  unfold act
  simp [Types.param, Op.lanewise, Op.scalar, stepAct, hno, hf, hbody]

theorem Must.call_spec {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {m : Mem} {b : Block} {i : Inst} {f : FnId} {g : Fn} {bs : Array Block}
    {K : Option Val → Mem → Prop} {Q : State → Prop}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (hop : i.op = .call f)
    (hf : M.fn? f = some g) (hbody : g.body = some bs)
    (hfits : g.head.fits M.tab.types (i.args.map (opnd W.toFixed M.tab fr.env)) (wants i false) = true)
    (hspec : Spec W M f (i.args.map (opnd W.toFixed M.tab fr.env)) m K)
    (hk : ∀ v m', K v m' →
      Must W M Q ⟨{ fr.after none none with env := give fr.env (dest i.res false) v } :: rest, m'⟩) :
    Must W M Q ⟨fr :: rest, m⟩ := by
  have run : ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ =
      if c.overflow then .fin (.trap .stackOverflow none m)
      else match enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) (dest i.res false) m with
        | .go fr' m' => .next ⟨fr' :: fr.after none none :: rest, m'⟩
        | .noRoom => .noChoice
        | .bad => .fin (.wrong .badFn) := by
    intro c
    by_cases hov : c.overflow = true
    · rw [ite_eq_left hov]; exact Ends.call_overflow hb hi hop hov
    · rw [ite_eq_right hov]; exact call_step_eq hb hi hop (Bool.eq_false_iff.mpr hov) hf hbody hfits
  refine .more ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := hspec.enters
    obtain ⟨fr', m', he⟩ := hc (dest i.res false)
    refine ⟨⟨false, c.slots, fun _ => 0⟩, ⟨fr' :: fr.after none none :: rest, m'⟩, ?_⟩
    rw [run]; simp only [Bool.false_eq_true, ite_false]
    have he' : enter M ⟨false, c.slots, fun _ => 0⟩ f (i.args.map (opnd W.toFixed M.tab fr.env)) (dest i.res false) m = .go fr' m' := he
    rw [he']
  · intro c
    rw [run]
    by_cases hov : c.overflow = true
    · rw [ite_eq_left hov]; exact .inr (.inl ⟨m, rfl⟩)
    · rw [ite_eq_right hov]
      cases he : enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) (dest i.res false) m with
      | bad => exact absurd he (hspec.good _ _)
      | noRoom => exact .inl rfl
      | go fr' m' => exact .inr (.inr ⟨_, rfl⟩)
  · intro c s' hs'
    rw [run] at hs'
    by_cases hov : c.overflow = true
    · rw [ite_eq_left hov] at hs'; cases hs'
    · rw [ite_eq_right hov] at hs'
      cases he : enter M c f (i.args.map (opnd W.toFixed M.tab fr.env)) (dest i.res false) m with
      | bad => exact absurd he (hspec.good _ _)
      | noRoom => rw [he] at hs'; cases hs'
      | go fr' m' =>
        rw [he] at hs'; cases hs'
        refine (hspec.runs c (dest i.res false) fr' m' (fr.after none none :: rest) he).then ?_
        rintro ⟨_, mem⟩ ⟨fr'', b', o, rfl, hdest, hbf, hif, htf, hK⟩
        refine .one (Step.ret_pop hbf hif htf) ?_
        rw [hdest]
        have henv : (fr.after none none).env = fr.env := by simp [Frame.after, Env.set]
        rw [henv]
        exact hk _ _ hK

theorem Runs.loop_nat {W : World} {M : Module} {S : Type} {st : S → State}
    {Inv : S → Prop} {μ : S → Nat} {Post : S → List Event → State → Prop}
    (iter : ∀ x, Inv x →
      (∃ y tr, Inv y ∧ μ y < μ x ∧ Runs W M (st x) tr (st y) ∧
        ∀ tr' s', Post y tr' s' → Post x (tr ++ tr') s') ∨
      (∃ tr s', Runs W M (st x) tr s' ∧ Post x tr s')) :
    ∀ x, Inv x → ∃ tr s', Runs W M (st x) tr s' ∧ Post x tr s' := by
  intro x
  induction h : μ x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro hinv
    rcases iter x hinv with ⟨y, tr, hy, hlt, hrun, hpost⟩ | hdone
    · obtain ⟨tr', s', hrun', hp'⟩ := ih (μ y) (h ▸ hlt) y rfl hy
      exact ⟨tr ++ tr', s', hrun.append hrun', hpost tr' s' hp'⟩
    · exact hdone

theorem Runs.loop_trap_nat {W : World} {M : Module} {S : Type} {st : S → State}
    {Inv : S → Prop} {μ : S → Nat} {k : TrapKind} {site : Option Nat} {Pm : Mem → Prop}
    (iter : ∀ x, Inv x →
      (∃ y tr, Inv y ∧ μ y < μ x ∧ Runs W M (st x) tr (st y)) ∨
      (∃ tr m', Ends W M (st x) tr (.trap k site m') ∧ Pm m')) :
    ∀ x, Inv x → ∃ tr m', Ends W M (st x) tr (.trap k site m') ∧ Pm m' := by
  intro x
  induction h : μ x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro hinv
    rcases iter x hinv with ⟨y, tr, hy, hlt, hrun⟩ | hdone
    · obtain ⟨tr', m', hend, hp⟩ := ih (μ y) (h ▸ hlt) y rfl hy
      exact ⟨tr ++ tr', m', hend.pre hrun, hp⟩
    · exact hdone

theorem Must.loop_wf {W : World} {M : Module} {S : Type} {R : S → S → Prop}
    (hwf : WellFounded R) {st : S → State} {Inv : S → Prop} {Q : State → Prop}
    (iter : ∀ x, Inv x →
      Must W M (fun s => (∃ y, Inv y ∧ R y x ∧ s = st y) ∨ Q s) (st x)) :
    ∀ x, Inv x → Must W M Q (st x) := by
  intro x
  induction x using hwf.induction with
  | h x ih =>
    intro hinv
    exact (iter x hinv).then fun s hs => by
      rcases hs with ⟨y, hy, hlt, rfl⟩ | hq
      · exact ih y hlt hy
      · exact .here hq

theorem Must.loop_nat {W : World} {M : Module} {S : Type} {st : S → State}
    {Inv : S → Prop} {μ : S → Nat} {Q : State → Prop}
    (iter : ∀ x, Inv x →
      Must W M (fun s => (∃ y, Inv y ∧ μ y < μ x ∧ s = st y) ∨ Q s) (st x)) :
    ∀ x, Inv x → Must W M Q (st x) :=
  Must.loop_wf (InvImage.wf μ Nat.lt_wfRel.wf) iter

theorem Must.block_loop {W : World} {M : Module} {fr : Frame} {rest : List Frame}
    {hdr : Bid} {bh : Block}
    {S : Type} {args : S → List Val} {mem : S → Mem} {env : S → Env}
    {Inv : S → Prop} {μ : S → Nat} {Q : State → Prop}
    (iter : ∀ x, Inv x →
      Must W M
        (fun s =>
          (∃ y, Inv y ∧ μ y < μ x ∧
            s = ⟨{ fr with blk := hdr, pos := 0, env := bind bh.params (args y) (env y) } :: rest, mem y⟩)
          ∨ Q s)
        ⟨{ fr with blk := hdr, pos := 0, env := bind bh.params (args x) (env x) } :: rest, mem x⟩) :
    ∀ x, Inv x →
      Must W M Q
        ⟨{ fr with blk := hdr, pos := 0, env := bind bh.params (args x) (env x) } :: rest, mem x⟩ :=
  Must.loop_nat (st := fun x => ⟨{ fr with blk := hdr, pos := 0, env := bind bh.params (args x) (env x) } :: rest, mem x⟩) iter

theorem Forever.loop {W : World} {M : Module} {S : Type} {st : S → State}
    {Inv : S → Prop}
    (iter : ∀ x, Inv x → ∃ y, Inv y ∧ Plus W M (st x) (st y)) :
    ∀ x, Inv x → Forever W M (st x) := by
  intro x hinv
  refine forever_of (P := fun s => ∃ z, Inv z ∧ s = st z) ?_ ⟨x, hinv, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hp⟩ := iter z hz
  exact ⟨st y, hp, y, hy, rfl⟩

theorem Must.no_trap {W : World} {M : Module} {s : State} {post : Option Val → Mem → Prop}
    (hm : Must W M (Done W M post) s) {tr : List Event} {k : TrapKind} {site : Option Nat} {m' : Mem}
    (he : Ends W M s tr (.trap k site m')) :
    k = .stackOverflow ∧ site = none := by
  obtain ⟨s', c, hrun, hfin⟩ := he
  rcases (hm.runs hrun).2.last (c := c) with (h | ⟨m, h⟩ | ⟨s1, h⟩) | ⟨v, n, h, _⟩
  · rw [h] at hfin; cases hfin
  · rw [h] at hfin; cases hfin; exact ⟨rfl, rfl⟩
  · rw [h] at hfin; cases hfin
  · rw [h] at hfin; cases hfin

theorem _root_.Ir.Gives.eval_exists {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem}
    {post : Option Val → Mem → Prop} (h : Gives W M f as m post) :
    ∃ c t v n choose resp fuel,
      start M c f as m = some t ∧ RespOk W resp ∧
      eval W.toFixed M choose resp fuel t = .fin [] (.ret v n) ∧ post v n := by
  obtain ⟨c, t, v, n, hst, hend, hpost⟩ := h.some_run
  obtain ⟨choose, resp, fuel, hok, hev⟩ := eval_fin_complete hend
  exact ⟨c, t, v, n, choose, resp, fuel, hst, hok, hev, hpost⟩

theorem Spec.of_must_slots {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem}
    {post : Option Val → Mem → Prop} {b0 : Block}
    (hb0 : M.block? f 0 = some b0)
    (hlen : b0.params.length ≤ as.length)
    (hroom : HasSlotRoom M f m)
    (hbody : ∀ (ws : List Word) (d : Dest) (rs : List Region),
      place (slotLays M.tab.types b0) ws m.live = some rs →
      ∀ rest, Must W M (Back W M rest d post) ⟨⟨f, 0, 0, bind b0.params as ∅, rs, d⟩ :: rest, m.open rs⟩) :
    Spec W M f as m post := by
  have heq : ∀ c d, enter M c f as d m = match place (slotLays M.tab.types b0) c.slots m.live with
      | none => .noRoom
      | some rs => .go ⟨f, 0, 0, bind b0.params as ∅, rs, d⟩ (m.open rs) := by
    intro c d
    unfold enter
    rw [hb0]
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr hlen)]
    rfl
  constructor
  · obtain ⟨b', ws, hb', hpl⟩ := hroom
    rw [hb0] at hb'; cases hb'
    cases hp : place (slotLays M.tab.types b0) ws m.live with
    | none => rw [hp] at hpl; cases hpl
    | some rs =>
      exact ⟨⟨false, ws, fun _ => 0⟩, fun d => ⟨⟨f, 0, 0, bind b0.params as ∅, rs, d⟩, m.open rs, by rw [heq]; simp [hp]⟩⟩
  · intro c d
    rw [heq]
    split <;> simp
  · intro c d fr n rest he
    rw [heq] at he
    split at he
    · cases he
    · rename_i rs hp
      cases he
      exact hbody c.slots d rs hp rest

end Ir.Code

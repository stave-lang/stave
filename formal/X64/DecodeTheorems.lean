import X64.Decode

set_option autoImplicit false

namespace X64

structure Local {α : Type} (d : Dec α) : Prop where
  cut : ∀ bs x rest, d bs = some (x, rest) →
    ∃ used, bs = used ++ rest ∧ ∀ more, d (used ++ more) = some (x, more)

namespace Local

variable {α β : Type}

theorem fail : Local (Dec.fail : Dec α) := ⟨fun _ _ _ h => by simp [Dec.fail] at h⟩

theorem pure (x : α) : Local (Pure.pure x : Dec α) := by
  refine ⟨fun bs y rest h => ⟨[], ?_, ?_⟩⟩
  · simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]
  · intro more
    simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    simp [Pure.pure, StateT.pure, h.1]

theorem byte : Local Dec.byte := by
  refine ⟨fun bs x rest h => ?_⟩
  cases bs with
  | nil => simp [Dec.byte] at h
  | cons b t =>
    simp only [Dec.byte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[b], rfl, fun _ => rfl⟩

theorem bind {d : Dec α} {f : α → Dec β} (hd : Local d) (hf : ∀ x, Local (f x)) : Local (d >>= f) := by
  refine ⟨fun bs y rest h => ?_⟩
  simp only [Bind.bind, StateT.bind] at h
  cases h1 : d bs with
  | none => simp [h1] at h
  | some r =>
    obtain ⟨x, mid⟩ := r
    simp only [h1, Option.bind_some] at h
    obtain ⟨u1, rfl, k1⟩ := hd.cut _ _ _ h1
    obtain ⟨u2, rfl, k2⟩ := (hf x).cut _ _ _ h
    refine ⟨u1 ++ u2, by simp, fun more => ?_⟩
    simp only [Bind.bind, StateT.bind, List.append_assoc, k1, Option.bind_some, k2]

theorem ite {c : Prop} [Decidable c] {a b : Dec α} (ha : Local a) (hb : Local b) : Local (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem le : ∀ n, Local (Dec.le n)
  | 0 => pure 0
  | n + 1 => bind byte fun _ => bind (le n) fun _ => pure _

theorem imm (n : Nat) : Local (Dec.imm n) := bind (le n) fun _ => pure _

theorem prefixes_cut : ∀ (bs : List (BitVec 8)) (p : Pre) x rest, X64.prefixes p bs = some (x, rest) →
    ∃ used, bs = used ++ rest ∧ ∀ more, X64.prefixes p (used ++ more) = some (x, more)
  | [], p, x, rest, h => by simp [X64.prefixes] at h
  | b :: bs, p, x, rest, h => by
    unfold X64.prefixes at h
    split at h
    · obtain ⟨u, rfl, k⟩ := prefixes_cut _ _ _ _ h
      refine ⟨b :: u, rfl, fun more => ?_⟩
      rw [List.cons_append, X64.prefixes.eq_def]; dsimp only; rw [ite_eq_left ‹_›, k]
    split at h
    · obtain ⟨u, rfl, k⟩ := prefixes_cut _ _ _ _ h
      refine ⟨b :: u, rfl, fun more => ?_⟩
      rw [List.cons_append, X64.prefixes.eq_def]; dsimp only; rw [ite_eq_right ‹_›, ite_eq_left ‹_›, k]
    split at h
    · split at h
      · cases h
      obtain ⟨u, rfl, k⟩ := prefixes_cut _ _ _ _ h
      refine ⟨b :: u, rfl, fun more => ?_⟩
      rw [List.cons_append, X64.prefixes.eq_def]; dsimp only; rw [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_left ‹_›, ite_eq_right ‹_›, k]
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rename_i op _
        refine ⟨[b, op], rfl, fun more => ?_⟩
        rw [List.cons_append, X64.prefixes.eq_def]; dsimp only; rw [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_left ‹_›]
        rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[b], rfl, fun more => ?_⟩
      rw [List.cons_append, X64.prefixes.eq_def]; dsimp only; rw [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›]
      rfl

theorem prefixes (p : Pre) : Local (X64.prefixes p) := ⟨fun bs x rest => prefixes_cut bs p x rest⟩

macro "local_step" : tactic => `(tactic| first
  | exact Local.fail
  | exact Local.pure _
  | exact Local.byte
  | exact Local.imm _
  | assumption
  | refine Local.bind ?_ (fun _ => ?_)
  | refine Local.ite ?_ ?_
  | split)

theorem sib (p : Pre) (mod : Nat) : Local (X64.sib p mod) := by
  unfold X64.sib; repeat' local_step

theorem ea (p : Pre) (mod rm : Nat) : Local (X64.ea p mod rm) := by
  have := sib p mod
  unfold X64.ea; repeat' local_step

theorem modrm (p : Pre) : Local (X64.modrm p) := by
  have := ea p
  unfold X64.modrm
  refine bind byte fun m => ?_
  exact ite (pure _) (bind (this _ _) fun _ => pure _)

theorem shiftGroup (wd : Width) (m : RM) (n : Count) : Local (X64.shiftGroup wd m n) := by
  unfold X64.shiftGroup X64.shift; repeat' local_step

theorem group3 (wd : Width) (m : RM) : Local (X64.group3 wd m) := by
  unfold X64.group3 X64.shift X64.alu; repeat' local_step

theorem group5 (wd : Width) (b : Nat) (p : Pre) (m : RM) : Local (X64.group5 wd b p m) := by
  unfold X64.group5 X64.mem X64.alu; repeat' local_step

theorem group0 (wd : Width) (b : Nat) (p : Pre) : Local (X64.group0 wd b p) := by
  have := modrm p
  unfold X64.group0 X64.alu; repeat' local_step

theorem oneRM (wd : Width) (b : Nat) (p : Pre) : Local (X64.oneRM wd b p) := by
  have h1 := modrm p
  have h2 := shiftGroup wd
  have h3 := group3 wd
  have h4 := group5 wd b p
  unfold X64.oneRM X64.alu X64.shift X64.mem
  repeat' first | exact h2 _ _ | exact h3 _ | exact h4 _ | local_step

theorem near (b : Nat) : Local (X64.near b) := by
  unfold X64.near X64.flow X64.mem; repeat' local_step

theorem oneByte (p : Pre) (b : Nat) : Local (X64.oneByte p b) := by
  have h1 := near b
  unfold X64.oneByte X64.alu X64.shift X64.mem X64.flow
  repeat' first | exact oneRM _ _ _ | exact group0 _ _ _ | local_step

theorem twoRep (p : Pre) (b : Nat) : Local (X64.twoRep p b) := by
  have h1 := modrm p
  unfold X64.twoRep X64.mem X64.flow; repeat' local_step

theorem twoOpsz (p : Pre) (b : Nat) : Local (X64.twoOpsz p b) := by
  have h1 := modrm p
  unfold X64.twoOpsz X64.mem; repeat' local_step

theorem twoPlain (p : Pre) (b : Nat) : Local (X64.twoPlain p b) := by
  have h1 := modrm p
  unfold X64.twoPlain X64.mem X64.flow X64.shift X64.alu; repeat' local_step

theorem twoSized (p : Pre) (b : Nat) : Local (X64.twoSized p b) := by
  have h1 := modrm p
  unfold X64.twoSized X64.shift X64.alu; repeat' local_step

theorem twoByte (p : Pre) (b : Nat) : Local (X64.twoByte p b) := by
  have h1 := modrm p
  unfold X64.twoByte X64.shift X64.flow
  repeat' first | exact twoRep _ _ | exact twoOpsz _ _ | exact twoPlain _ _ | exact twoSized _ _ | local_step

theorem vex : Local X64.vex := by
  unfold X64.vex X64.shift
  repeat' first | exact modrm _ | local_step

theorem fs : Local X64.fs := by
  unfold X64.fs X64.mem
  repeat' local_step

theorem instr : Local X64.instr := by
  unfold X64.instr X64.flow
  repeat' first | exact prefixes _ | exact vex | exact fs | exact oneByte _ _ | exact twoByte _ _ | local_step

end Local

theorem instr_nil : instr [] = none := rfl

theorem decode_cut {bs : List (BitVec 8)} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    1 ≤ n ∧ n ≤ 15 ∧ n ≤ bs.length ∧ ∀ more, instr (bs.take n ++ more) = some (i, more) := by
  unfold decode at h
  split at h
  case h_2 => cases h
  case h_1 j rest hj =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨used, hu, hk⟩ := Local.instr.cut _ _ _ hj
    have hlen : (bs.take 15).length - rest.length = used.length := by rw [hu]; simp
    have h15 : used.length ≤ (bs.take 15).length := by rw [hu]; simp
    have hpos : used ≠ [] := by
      rintro rfl
      have := hk []
      simp [instr_nil] at this
    have hne : 1 ≤ used.length := List.length_pos_iff.mpr hpos
    simp only [List.length_take] at h15
    have htake : bs.take used.length = used := by
      have h1 : (bs.take 15).take used.length = used := by rw [hu]; simp
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    rw [hlen, htake]
    exact ⟨hne, by omega, by omega, hk⟩

theorem decode_of_instr {bs : List (BitVec 8)} {i : Instr} {n : Nat} (hn : n ≤ 15) (hb : n ≤ bs.length)
    (h : ∀ more, instr (bs.take n ++ more) = some (i, more)) : decode bs = some (i, n) := by
  have e : bs.take 15 = bs.take n ++ (bs.take 15).drop n := by
    conv => lhs; rw [← List.take_append_drop n (bs.take 15)]
    rw [List.take_take, Nat.min_eq_left hn]
  unfold decode
  rw [e, h]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.length_append, List.length_take, List.length_drop]
  omega

theorem decode_eq_of_take {bs cs : List (BitVec 8)} {i : Instr} {n : Nat} (h : decode bs = some (i, n))
    (hc : cs.take n = bs.take n) : decode cs = some (i, n) := by
  obtain ⟨_, h2, h3, h4⟩ := decode_cut h
  refine decode_of_instr h2 ?_ (by rw [hc]; exact h4)
  have := congrArg List.length hc
  simp only [List.length_take] at this
  omega

theorem decode_append {bs : List (BitVec 8)} {i : Instr} {n : Nat} (h : decode bs = some (i, n))
    (more : List (BitVec 8)) : decode (bs ++ more) = some (i, n) :=
  decode_eq_of_take h (List.take_append_of_le_length (decode_cut h).2.2.1)

theorem decode_take {bs : List (BitVec 8)} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    decode (bs.take n) = some (i, n) :=
  decode_eq_of_take h (by rw [List.take_take, Nat.min_self])

theorem decode_nil : decode [] = none := rfl

theorem decode_len {bs : List (BitVec 8)} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    1 ≤ n ∧ n ≤ 15 ∧ n ≤ bs.length :=
  ⟨(decode_cut h).1, (decode_cut h).2.1, (decode_cut h).2.2.1⟩

theorem decode_prefix_free {bs cs : List (BitVec 8)} {i j : Instr} {n k : Nat} (h : decode bs = some (i, n))
    (hc : decode cs = some (j, k)) (hp : cs.take n = bs.take n) : i = j ∧ n = k := by
  have := decode_eq_of_take h hp
  rw [this] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  exact hc

end X64

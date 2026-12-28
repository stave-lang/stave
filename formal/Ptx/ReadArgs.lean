import Ptx.ReadWord

namespace Ptx

theorem toksOf_append (a b : List Piece) : toksOf (a ++ b) = toksOf a ++ toksOf b := by
  simp [toksOf]

theorem toksOf_w (cs : List Char) (r : List Piece) : toksOf (.w cs :: r) = .w cs :: toksOf r := rfl
theorem toksOf_p (c : Char) (r : List Piece) : toksOf (.p c :: r) = .p c :: toksOf r := rfl
theorem toksOf_sp (r : List Piece) : toksOf (.sp :: r) = toksOf r := rfl
theorem toksOf_nil : toksOf [] = [] := rfl

def Mark (c : Char) : Prop := isPunct c = true ∧ isWord c = false ∧ c ≠ ' '

def Fits (f : List Piece) : Prop := ∀ (c : Char) (r : List Piece), Mark c → Spaced false r → Spaced false (f ++ .p c :: r)

theorem fits_word {cs : List Char} (h : Word cs) : Fits [.w cs] := by
  intro c r hc hr
  exact ⟨rfl, h.1, h.2, hc, hr⟩

theorem fits_sepBy {α : Type} (f : α → List Piece) (as : List α) (hn : as ≠ []) (h : ∀ a ∈ as, Fits (f a)) :
    Fits (sepBy f as) := by
  intro c r hc hr
  have comma : Mark ',' := by unfold Mark; decide
  induction as with
  | nil => exact absurd rfl hn
  | cons a as ih =>
    cases as with
    | nil => exact h a List.mem_cons_self c r hc hr
    | cons b bs =>
      show Spaced false ((f a ++ .p ',' :: .sp :: sepBy f (b :: bs)) ++ .p c :: r)
      rw [List.append_assoc]
      apply h a List.mem_cons_self ',' _ comma
      show Spaced false (sepBy f (b :: bs) ++ .p c :: r)
      exact ih (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx))

def Arg.good : Arg → Prop
  | .opnd o => o.good
  | .addr a => a.base.good
  | .brace os => os ≠ [] ∧ ∀ o ∈ os, o.good
  | .paren ns => ∀ n ∈ ns, goodName n.toList = true

theorem fits_wrap {f : List Piece} (o e : Char) (ho : Mark o) (he : Mark e) (h : f = [] ∨ Fits f) :
    Fits (.p o :: (f ++ [.p e])) := by
  intro c r hc hr
  refine ⟨ho, ?_⟩
  show Spaced false ((f ++ [.p e]) ++ .p c :: r)
  rw [List.append_assoc]
  have h1 : Spaced false (.p e :: (.p c :: r)) := ⟨he, hc, hr⟩
  rcases h with rfl | h
  · exact h1
  · exact h e _ he h1.2

theorem fits_arg (a : Arg) (h : a.good) : Fits a.pieces := by
  cases a with
  | opnd o => exact fits_word (word_opnd o h)
  | addr a =>
    obtain ⟨b, n⟩ := a
    have hb := word_base b h
    intro c r hc hr
    cases n with
    | zero => exact ⟨by decide, rfl, hb.1, hb.2, by decide, hc, hr⟩
    | succ n =>
      have hn := word_dec (n + 1)
      exact ⟨by decide, rfl, hb.1, hb.2, by decide, rfl, hn.1, hn.2, by decide, hc, hr⟩
  | brace os =>
    exact fits_wrap '{' '}' (by unfold Mark; decide) (by unfold Mark; decide)
      (.inr (fits_sepBy _ os h.1 fun o ho => fits_word (word_opnd o (h.2 o ho))))
  | paren ns =>
    apply fits_wrap '(' ')' (by unfold Mark; decide) (by unfold Mark; decide)
    cases ns with
    | nil => exact .inl rfl
    | cons n ns => exact .inr (fits_sepBy _ _ (List.cons_ne_nil _ _) fun n hn => fits_word (word_name (h n hn)))

theorem readGroup_words {α : Type} (e : Char) (he : e ≠ ',') (f : α → List Char) (as : List α) (hn : as ≠ [])
    (r : List Tok) :
    readGroup e (toksOf (sepBy (fun a => [.w (f a)]) as) ++ .p e :: r) = some (as.map f, r) := by
  induction as with
  | nil => exact absurd rfl hn
  | cons a as ih =>
    cases as with
    | nil =>
      show readGroup e (.w (f a) :: .p e :: r) = _
      simp [readGroup]
    | cons b bs =>
      have h := ih (List.cons_ne_nil _ _)
      show readGroup e (.w (f a) :: .p ',' :: (toksOf (sepBy _ (b :: bs)) ++ .p e :: r)) = _
      have he' : ¬ ',' = e := fun x => he x.symm
      simp only [readGroup, he', ite_false, ite_true, h, Option.map_some, List.map_cons]

theorem readArg_pieces (a : Arg) (h : a.good) (r : List Tok) : readArg (toksOf a.pieces ++ r) = some (a, r) := by
  cases a with
  | opnd o =>
    show readArg (.w o.text :: r) = _
    simp only [readArg, readOpnd_text o h, Option.map_some]
  | addr a =>
    obtain ⟨b, n⟩ := a
    have hb := readBase_text b h
    cases n with
    | zero =>
      show readArg (.p '[' :: .w b.text :: .p ']' :: r) = _
      simp [readArg, hb]
    | succ n =>
      show readArg (.p '[' :: .w b.text :: .p '+' :: .w (dec (n + 1)) :: .p ']' :: r) = _
      simp [readArg, hb, readDec_dec]
  | brace os =>
    have hg := readGroup_words '}' (by decide) Opnd.text os h.1 r
    show readArg (.p '{' :: (toksOf (sepBy (fun o => [.w o.text]) os ++ [.p '}']) ++ r)) = _
    rw [toksOf_append, List.append_assoc]
    show readArg (.p '{' :: (toksOf (sepBy (fun o => [.w o.text]) os) ++ .p '}' :: r)) = _
    have hm := readAll_map readOpnd Opnd.text os (fun o ho => readOpnd_text o (h.2 o ho))
    simp only [readArg, hg, Option.bind_some, hm, Option.map_some]
    rfl
  | paren ns =>
    show readArg (.p '(' :: (toksOf (sepBy (fun n => [.w n.toList]) ns ++ [.p ')']) ++ r)) = _
    rw [toksOf_append, List.append_assoc]
    show readArg (.p '(' :: (toksOf (sepBy (fun n => [.w n.toList]) ns) ++ .p ')' :: r)) = _
    cases ns with
    | nil => rfl
    | cons n ns =>
      have hg := readGroup_words ')' (by decide) String.toList (n :: ns) (List.cons_ne_nil _ _) r
      have hm := readAll_map readName String.toList (n :: ns) (fun n hn => readName_name (h n hn))
      cases ht : toksOf (sepBy (fun n => [.w n.toList]) (n :: ns)) ++ .p ')' :: r with
      | nil => simp at ht
      | cons t ts =>
        have hw : ∃ q, t = .w q := by
          cases ns with
          | nil => exact ⟨n.toList, by have := congrArg List.head? ht; simpa [sepBy, toksOf, Piece.tok] using this.symm⟩
          | cons m ms => exact ⟨n.toList, by have := congrArg List.head? ht; simpa [sepBy, toksOf, Piece.tok] using this.symm⟩
        obtain ⟨q, rfl⟩ := hw
        rw [ht] at hg
        have hm' : readAll readName (n.toList :: ns.map String.toList) = some (n :: ns) := hm
        simp [readArg, hg, hm']

theorem readArgs_pieces (as : List Arg) (hn : as ≠ []) (h : ∀ a ∈ as, a.good) (n : Nat) (hl : as.length ≤ n) :
    readArgs n (toksOf (sepBy Arg.pieces as) ++ [.p ';']) = some as := by
  induction as generalizing n with
  | nil => exact absurd rfl hn
  | cons a as ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      cases as with
      | nil =>
        show readArgs (n + 1) (toksOf a.pieces ++ [.p ';']) = _
        simp [readArgs, readArg_pieces a (h a List.mem_cons_self)]
      | cons b bs =>
        have hi := ih (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx)) n (by simpa using hl)
        have e : toksOf (sepBy Arg.pieces (a :: b :: bs)) ++ [.p ';'] =
            toksOf a.pieces ++ .p ',' :: (toksOf (sepBy Arg.pieces (b :: bs)) ++ [.p ';']) := by
          show toksOf (a.pieces ++ .p ',' :: .sp :: sepBy Arg.pieces (b :: bs)) ++ _ = _
          rw [toksOf_append, List.append_assoc]; rfl
        rw [e]
        cases ht : toksOf (sepBy Arg.pieces (b :: bs)) ++ [.p ';'] with
        | nil => simp at ht
        | cons t ts =>
          rw [ht] at hi
          simp [readArgs, readArg_pieces a (h a List.mem_cons_self), hi]

theorem arg_toks (a : Arg) : ∃ t ts, toksOf a.pieces = t :: ts ∧ t ≠ .p ':' ∧ t ≠ .p ';' ∧ t ≠ .p '=' := by
  cases a with
  | opnd o => exact ⟨_, _, rfl, Tok.noConfusion, Tok.noConfusion, Tok.noConfusion⟩
  | addr a =>
    obtain ⟨b, n⟩ := a
    cases n <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | brace os => exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | paren ns => exact ⟨_, _, rfl, by decide, by decide, by decide⟩

theorem length_sepBy {α : Type} (f : α → List Piece) (as : List α) (h : ∀ a ∈ as, 1 ≤ (toksOf (f a)).length) :
    as.length ≤ (toksOf (sepBy f as)).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => exact h a List.mem_cons_self
    | cons b bs =>
      have h1 := h a List.mem_cons_self
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      show _ ≤ (toksOf (f a ++ .p ',' :: .sp :: sepBy f (b :: bs))).length
      rw [toksOf_append, List.length_append]
      show _ ≤ _ + ((toksOf (sepBy f (b :: bs))).length + 1)
      simp only [List.length_cons] at h2 ⊢
      omega

def Instr.good (i : Instr) : Prop := i.code.good ∧ ∀ a ∈ i.args, a.good

theorem readAll_regs (ds : List Reg) :
    readAll regOf (ds.map Opnd.reg) = some ds :=
  readAll_map _ _ ds fun _ _ => rfl

theorem build_code (i : Instr) (h : i.code.good) : build i.code i.args = some i := by
  cases i with
  | ld o sp t ds a =>
    match ds with
    | [] => rcases h with h | h | h <;> simp at h
    | [d] => rfl
    | d :: e :: ds =>
      show build (.ld o sp (d :: e :: ds).length t) [.brace ((d :: e :: ds).map .reg), .addr a] = _
      simp only [build, readAll_regs, Option.bind_some, ite_true]
  | st o sp t a vs =>
    match vs with
    | [] => rcases h with h | h | h <;> simp at h
    | [d] => rfl
    | d :: e :: ds => simp [Instr.code, Instr.args, vals, build]
  | call r f as => cases r <;> cases f <;> rfl
  | barSync i n => cases n <;> rfl
  | atom o sp op t d a b c => cases c <;> rfl
  | un op t d a => rfl
  | mov t d a => cases t <;> rfl
  | other s => exact absurd h id
  | _ => rfl

end Ptx

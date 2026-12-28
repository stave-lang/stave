import Ptx.ReadArgs

namespace Ptx

theorem readInstr_toks (i : Instr) (h : i.good) :
    readInstr (joinDot (i.code.parts.map String.toList)) (toksOf (Instr.argPieces i.args ++ [.p ';'])) = some i := by
  unfold readInstr
  rw [readCode_word _ h.1]
  simp only [Option.bind_some]
  have hb := build_code i h.1
  cases ha : i.args with
  | nil => rw [ha] at hb; exact hb
  | cons a as =>
    rw [ha] at hb
    have hg := h.2
    rw [ha] at hg
    have e : toksOf (Instr.argPieces (a :: as) ++ [.p ';']) = toksOf (sepBy Arg.pieces (a :: as)) ++ [Tok.p ';'] := by
      rw [toksOf_append]; rfl
    rw [e]
    have hl := length_sepBy Arg.pieces (a :: as) (fun x _ => by
      obtain ⟨t, ts, ht, _⟩ := arg_toks x
      rw [ht]; simp)
    have hr := readArgs_pieces (a :: as) (List.cons_ne_nil _ _) hg
      (toksOf (sepBy Arg.pieces (a :: as)) ++ [Tok.p ';']).length (by rw [List.length_append]; omega)
    generalize ht : toksOf (sepBy Arg.pieces (a :: as)) = ts at hr hl
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      cases ts with
      | nil => simp only [List.cons_append, List.nil_append] at hr ⊢; rw [hr]; exact hb
      | cons u us => simp only [List.cons_append] at hr ⊢; rw [hr]; exact hb

theorem spaced_instr (i : Instr) (h : i.good) : Spaced false i.pieces := by
  have hw : Word (joinDot (i.code.parts.map String.toList)) := by
    obtain ⟨c, r, e, _⟩ := joinDot_head _ (parts_ne i.code) (okParts _ h.1)
    exact ⟨by rw [e]; exact List.cons_ne_nil _ _, joinDot_word _ (okParts _ h.1)⟩
  refine ⟨rfl, hw.1, hw.2, ?_⟩
  have semi : Mark ';' := by unfold Mark; decide
  cases ha : i.args with
  | nil => exact ⟨semi, trivial⟩
  | cons a as =>
    show Spaced false (sepBy Arg.pieces (a :: as) ++ [.p ';'])
    have hg := h.2
    rw [ha] at hg
    exact fits_sepBy Arg.pieces _ (List.cons_ne_nil _ _) (fun x hx => fits_arg x (hg x hx)) ';' [] semi trivial

def ParamDecl.good (d : ParamDecl) : Prop := goodName d.name.toList = true

def VarDecl.good (d : VarDecl) : Prop :=
  d.space ≠ .param ∧ goodName d.name.toList = true ∧
    ∀ i ∈ d.init, match i with | .word _ => True | .generic n _ => goodName n.toList = true

theorem fits_app {f g : List Piece} (hf : ∀ r, Spaced false r → Spaced false (f ++ r)) (hg : Fits g) : Fits (f ++ g) := by
  intro c r hc hr
  rw [List.append_assoc]
  exact hf _ (hg c r hc hr)

theorem fits_typed (k : List Char) (al : Option Nat) (t : Ty) (n : String) (len : Option Nat) (hk : Word k)
    (h : goodName n.toList = true) :
    Fits (.w k :: .sp :: (alignPieces al ++ .w (dotted t.text) :: .sp :: .w n.toList :: lenPieces len)) := by
  have hn := word_name h
  have ht := word_dotted (okPart_ty t)
  have ha := word_dotted (s := "align") (by decide)
  intro c r hc hr
  refine ⟨rfl, hk.1, hk.2, ?_⟩
  have tail : Spaced false (.w (dotted t.text) :: .sp :: .w n.toList :: (lenPieces len ++ .p c :: r)) := by
    refine ⟨rfl, ht.1, ht.2, rfl, hn.1, hn.2, ?_⟩
    cases len with
    | none => exact ⟨hc, hr⟩
    | some m =>
      have hm := word_dec m
      exact ⟨by decide, rfl, hm.1, hm.2, by decide, hc, hr⟩
  cases al with
  | none => exact tail
  | some m =>
    have hm := word_dec m
    exact ⟨rfl, ha.1, ha.2, rfl, hm.1, hm.2, tail⟩

theorem fits_param (d : ParamDecl) (h : d.good) : Fits d.pieces :=
  fits_typed _ _ _ _ _ (word_dotted (by decide)) h

theorem dotted_inj {a b : String} (h : dotted a = dotted b) : a = b := by
  have : a.toList = b.toList := by simpa [dotted] using h
  exact String.toList_inj.mp this

theorem readDotted_dotted (s : String) : readDotted (dotted s) = some s := by simp [readDotted, dotted]

def Closed (r : List Tok) : Prop := ∀ q, r ≠ .p '[' :: q

theorem readLen_toks (len : Option Nat) (r : List Tok) (h : Closed r) :
    readLen (toksOf (lenPieces len) ++ r) = some (len, r) := by
  cases len with
  | none =>
    show readLen r = _
    unfold readLen
    split
    · rename_i o q
      have : o ≠ '[' := by rintro rfl; exact h q rfl
      simp only [this, ite_false]
    · rfl
  | some n =>
    show readLen (.p '[' :: .w (dec n) :: .p ']' :: r) = _
    simp [readLen, readDec_dec]

theorem readTyped_toks (al : Option Nat) (t : Ty) (n : String) (len : Option Nat) (r : List Tok)
    (h : goodName n.toList = true) (hr : Closed r) :
    readTyped (toksOf (alignPieces al ++ .w (dotted t.text) :: .sp :: .w n.toList :: lenPieces len) ++ r)
      = some (al, t, n, len, r) := by
  have hlen := readLen_toks len r hr
  have ht : dotted t.text ≠ dotted "align" := by
    intro e
    have := dotted_inj e
    cases t <;> exact absurd this (by decide)
  cases al with
  | none =>
    show readTyped (.w (dotted t.text) :: .w n.toList :: (toksOf (lenPieces len) ++ r)) = _
    simp only [readTyped, readAlign, ht, ite_false, Option.bind_some, readDotted_dotted, readTy_text,
      readName_name h, hlen, Option.map_some]
  | some m =>
    show readTyped (.w (dotted "align") :: .w (dec m) :: .w (dotted t.text) :: .w n.toList
      :: (toksOf (lenPieces len) ++ r)) = _
    simp only [readTyped, readAlign, ite_true, readDec_dec, Option.map_some, Option.bind_some, readDotted_dotted,
      readTy_text, readName_name h, hlen]

theorem readParam_toks (d : ParamDecl) (h : d.good) (r : List Tok) (hr : Closed r) :
    readParam (toksOf d.pieces ++ r) = some (d, r) := by
  obtain ⟨al, t, n, len⟩ := d
  have := readTyped_toks al t n len r h hr
  show readParam (.w (dotted "param") :: (toksOf (alignPieces al ++ .w (dotted t.text) :: .sp :: .w n.toList
    :: lenPieces len) ++ r)) = _
  simp only [readParam, ite_true, this, Option.map_some]

theorem closed_p {c : Char} (r : List Tok) (h : c ≠ '[') : Closed (.p c :: r) := by
  intro q e
  simp only [List.cons.injEq, Tok.p.injEq] at e
  exact h e.1

theorem param_toks (d : ParamDecl) : ∃ ts, toksOf d.pieces = .w (dotted "param") :: ts := ⟨_, rfl⟩

theorem readParamList_toks (ds : List ParamDecl) (hn : ds ≠ []) (h : ∀ d ∈ ds, d.good) (r : List Tok) (n : Nat)
    (hl : ds.length ≤ n) :
    readParamList n (toksOf (sepBy ParamDecl.pieces ds) ++ .p ')' :: r) = some (ds, r) := by
  induction ds generalizing n with
  | nil => exact absurd rfl hn
  | cons d ds ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      cases ds with
      | nil =>
        have h1 := readParam_toks d (h d List.mem_cons_self) (.p ')' :: r) (closed_p (c := ')') r (by decide))
        show readParamList (n + 1) (toksOf d.pieces ++ .p ')' :: r) = _
        simp [readParamList, h1]
      | cons e es =>
        have hi := ih (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx)) n (by simpa using hl)
        have eq : toksOf (sepBy ParamDecl.pieces (d :: e :: es)) ++ .p ')' :: r =
            toksOf d.pieces ++ .p ',' :: (toksOf (sepBy ParamDecl.pieces (e :: es)) ++ .p ')' :: r) := by
          show toksOf (d.pieces ++ .p ',' :: .sp :: sepBy ParamDecl.pieces (e :: es)) ++ _ = _
          rw [toksOf_append, List.append_assoc]; rfl
        rw [eq]
        have h1 := readParam_toks d (h d List.mem_cons_self) _ (closed_p (c := ',')
          (toksOf (sepBy ParamDecl.pieces (e :: es)) ++ .p ')' :: r) (by decide))
        simp [readParamList, h1, hi]

theorem readParams_toks (ds : List ParamDecl) (h : ∀ d ∈ ds, d.good) (r : List Tok) :
    readParams (toksOf (paramsPieces ds) ++ r) = some (ds, r) := by
  have e : toksOf (paramsPieces ds) ++ r = .p '(' :: (toksOf (sepBy ParamDecl.pieces ds) ++ .p ')' :: r) := by
    show toksOf (.p '(' :: (_ ++ [.p ')'])) ++ r = _
    rw [toksOf_p, toksOf_append, List.cons_append, List.append_assoc]; rfl
  rw [e]
  cases ds with
  | nil => rfl
  | cons d ds =>
    have hl := length_sepBy ParamDecl.pieces (d :: ds) (fun x _ => by
      obtain ⟨ts, ht⟩ := param_toks x
      rw [ht]; simp)
    have hr := readParamList_toks (d :: ds) (List.cons_ne_nil _ _) h r
      (toksOf (sepBy ParamDecl.pieces (d :: ds)) ++ .p ')' :: r).length (by rw [List.length_append]; omega)
    have hw : ∃ ts, toksOf (sepBy ParamDecl.pieces (d :: ds)) ++ .p ')' :: r = .w (dotted "param") :: ts := by
      cases ds with
      | nil => exact ⟨_, rfl⟩
      | cons e es => exact ⟨_, rfl⟩
    obtain ⟨ts, hw⟩ := hw
    rw [hw] at hr ⊢
    simp only [readParams, ite_true]
    exact hr

theorem fits_params (ds : List ParamDecl) (h : ∀ d ∈ ds, d.good) : Fits (paramsPieces ds) := by
  apply fits_wrap '(' ')' (by unfold Mark; decide) (by unfold Mark; decide)
  cases ds with
  | nil => exact .inl rfl
  | cons d ds => exact .inr (fits_sepBy _ _ (List.cons_ne_nil _ _) fun d hd => fits_param d (h d hd))

theorem spaced_params_sp (ds : List ParamDecl) (h : ∀ d ∈ ds, d.good) (r : List Piece) (hr : Spaced false r) :
    Spaced false (paramsPieces ds ++ r) := by
  have semi : Mark ')' := by unfold Mark; decide
  show Spaced false (.p '(' :: ((sepBy ParamDecl.pieces ds ++ [.p ')']) ++ r))
  refine ⟨by decide, ?_⟩
  rw [List.append_assoc]
  cases ds with
  | nil => exact ⟨semi, hr⟩
  | cons d ds =>
    exact fits_sepBy _ _ (List.cons_ne_nil _ _) (fun d hd => fits_param d (h d hd)) ')' r semi hr

end Ptx

import Ptx.ReadLine

namespace Ptx

def Init.good : Init → Prop
  | .word _ => True
  | .generic n _ => goodName n.toList = true

theorem init_toks (i : Init) : ∃ t ts, toksOf i.pieces = t :: ts := by
  match i with
  | .word v => exact ⟨_, _, rfl⟩
  | .generic n 0 => exact ⟨_, _, rfl⟩
  | .generic n (k + 1) => exact ⟨_, _, rfl⟩

theorem fits_init (i : Init) (h : i.good) : Fits i.pieces := by
  have hg : Word "generic".toList := ⟨by decide, by decide⟩
  match i, h with
  | .word v, _ => exact fits_word (word_dec v)
  | .generic n 0, h =>
    have hn := word_name (n := n) h
    intro c r hc hr
    exact ⟨rfl, hg.1, hg.2, by decide, rfl, hn.1, hn.2, by decide, hc, hr⟩
  | .generic n (k + 1), h =>
    have hn := word_name (n := n) h
    have hk := word_dec (k + 1)
    intro c r hc hr
    exact ⟨rfl, hg.1, hg.2, by decide, rfl, hn.1, hn.2, by decide, by decide, rfl, hk.1, hk.2, hc, hr⟩

theorem readInit_toks (i : Init) (h : i.good) (c : Char) (hc : c = ',' ∨ c = '}') (r : List Tok) :
    readInit (toksOf i.pieces ++ .p c :: r) = some (i, .p c :: r) := by
  have h1 : c ≠ '(' := by rcases hc with rfl | rfl <;> decide
  have h2 : c ≠ '+' := by rcases hc with rfl | rfl <;> decide
  match i, h with
  | .word v, _ =>
    show readInit (.w (dec v) :: .p c :: r) = _
    unfold readInit
    split
    · rename_i e
      simp only [List.cons.injEq, Tok.w.injEq, Tok.p.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [h1, ite_false, readDec_dec, Option.map_some]
    · rename_i e
      simp only [List.cons.injEq, Tok.w.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [readDec_dec, Option.map_some]
    · rename_i e; exact absurd rfl (e _ _)
  | .generic n 0, h =>
    show readInit (.w "generic".toList :: .p '(' :: .w n.toList :: .p ')' :: .p c :: r) = _
    simp only [readInit, ite_true, and_self, readName_name (n := n) h, Option.bind_some]
    split
    · rename_i e
      simp only [List.cons.injEq, Tok.p.injEq] at e
      obtain ⟨rfl, _⟩ := e
      simp only [h2, ite_false]
    · rfl
  | .generic n (k + 1), h =>
    show readInit (.w "generic".toList :: .p '(' :: .w n.toList :: .p ')' :: .p '+' :: .w (dec (k + 1)) :: .p c :: r) = _
    simp only [readInit, ite_true, and_self, readName_name (n := n) h, Option.bind_some, readDec_dec, Option.map_some]

theorem readInits_toks (is : List Init) (hn : is ≠ []) (h : ∀ i ∈ is, i.good) (r : List Tok) (n : Nat)
    (hl : is.length ≤ n) :
    readInits n (toksOf (sepBy Init.pieces is) ++ .p '}' :: r) = some (is, r) := by
  induction is generalizing n with
  | nil => exact absurd rfl hn
  | cons d ds ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      cases ds with
      | nil =>
        have h1 := readInit_toks d (h d List.mem_cons_self) '}' (.inr rfl) r
        show readInits (n + 1) (toksOf d.pieces ++ .p '}' :: r) = _
        simp [readInits, h1]
      | cons e es =>
        have hi := ih (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx)) n (by simpa using hl)
        have eq : toksOf (sepBy Init.pieces (d :: e :: es)) ++ .p '}' :: r =
            toksOf d.pieces ++ .p ',' :: (toksOf (sepBy Init.pieces (e :: es)) ++ .p '}' :: r) := by
          show toksOf (d.pieces ++ .p ',' :: .sp :: sepBy Init.pieces (e :: es)) ++ _ = _
          rw [toksOf_append, List.append_assoc]; rfl
        rw [eq]
        have h1 := readInit_toks d (h d List.mem_cons_self) ',' (.inl rfl)
          (toksOf (sepBy Init.pieces (e :: es)) ++ .p '}' :: r)
        simp [readInits, h1, hi]

theorem readInitList_toks (is : List Init) (h : ∀ i ∈ is, i.good) :
    readInitList (toksOf (initPieces is) ++ [.p ';']) = some (is, [.p ';']) := by
  cases is with
  | nil => rfl
  | cons i is =>
    have e : toksOf (initPieces (i :: is)) ++ [Tok.p ';'] =
        .p '=' :: .p '{' :: (toksOf (sepBy Init.pieces (i :: is)) ++ .p '}' :: [.p ';']) := by
      show toksOf (.sp :: .p '=' :: .sp :: .p '{' :: (sepBy Init.pieces (i :: is) ++ [.p '}'])) ++ _ = _
      rw [toksOf_sp, toksOf_p, toksOf_sp, toksOf_p, toksOf_append]
      simp [toksOf_p, toksOf_nil]
    have hl := length_sepBy Init.pieces (i :: is) (fun x _ => by
      obtain ⟨t, ts, ht⟩ := init_toks x
      rw [ht]; simp)
    rw [e]
    show readInits _ _ = _
    exact readInits_toks (i :: is) (List.cons_ne_nil _ _) h _ _ (by rw [List.length_append]; omega)

theorem closed_init (is : List Init) : Closed (toksOf (initPieces is) ++ [.p ';']) := by
  cases is with
  | nil => exact closed_p (c := ';') [] (by decide)
  | cons i is => exact closed_p (c := '=') _ (by decide)

theorem readVar_toks (d : VarDecl) (h1 : goodName d.name.toList = true) (h2 : ∀ i ∈ d.init, i.good) :
    readVar d.space (toksOf (alignPieces d.align ++ .w (dotted d.ty.text) :: .sp :: .w d.name.toList
      :: (lenPieces d.len ++ initPieces d.init)) ++ [.p ';']) = some d := by
  obtain ⟨sp, al, t, n, len, is⟩ := d
  have h := readTyped_toks al t n len _ h1 (closed_init is)
  have e : toksOf (alignPieces al ++ .w (dotted t.text) :: .sp :: .w n.toList :: (lenPieces len ++ initPieces is))
        ++ [Tok.p ';'] =
      toksOf (alignPieces al ++ .w (dotted t.text) :: .sp :: .w n.toList :: lenPieces len)
        ++ (toksOf (initPieces is) ++ [.p ';']) := by
    simp [toksOf_append, toksOf_w, toksOf_sp]
  simp only
  rw [e]
  simp only [readVar, h, Option.bind_some, readInitList_toks is h2]
  rfl

def Stmt.good : Stmt → Prop
  | .label n => goodName n.toList = true
  | .instr _ i => i.good
  | .openScope | .closeScope => True
  | .param d => d.good
  | .proto l rs ps => goodName l.toList = true ∧ (∀ d ∈ rs, d.good) ∧ ∀ d ∈ ps, d.good

def Ln.good : Ln → Prop
  | .version _ _ | .size _ | .reg _ _ | .eclose => True
  | .target n => goodName n.toList = true
  | .var d => d.space ≠ .param ∧ goodName d.name.toList = true ∧ ∀ i ∈ d.init, i.good
  | .entry _ n => goodName n.toList = true
  | .eparam d _ => d.good
  | .func _ n rs ps _ => goodName n.toList = true ∧ (∀ d ∈ rs, d.good) ∧ ∀ d ∈ ps, d.good
  | .stmt s => s.good

theorem name_head {n : String} (h : goodName n.toList = true) : n.toList.head? ≠ some '.' := by
  obtain ⟨c, r, e, hs, _⟩ := goodName_head h
  rw [e]
  intro x
  simp only [List.head?_cons, Option.some.injEq] at x
  exact (nameStart_not hs).2.2.2 x

theorem code_head (i : Instr) (h : i.good) :
    (joinDot (i.code.parts.map String.toList)).head? ≠ some '.' := by
  obtain ⟨c, r, e, hc⟩ := joinDot_head _ (parts_ne i.code) (okParts _ h.1)
  rw [e]
  simpa using hc

theorem args_head (i : Instr) : ∃ t ts, toksOf (Instr.argPieces i.args ++ [.p ';']) = t :: ts ∧ t ≠ .p ':' := by
  cases ha : i.args with
  | nil => exact ⟨_, _, rfl, by decide⟩
  | cons a as =>
    obtain ⟨t, ts, ht, h1, _⟩ := arg_toks a
    have : ∃ us, toksOf (Instr.argPieces (a :: as) ++ [.p ';']) = toksOf a.pieces ++ us := by
      cases as with
      | nil => exact ⟨[.p ';'], by rw [toksOf_append]; rfl⟩
      | cons b bs =>
        refine ⟨toksOf (.p ',' :: .sp :: sepBy Arg.pieces (b :: bs)) ++ [.p ';'], ?_⟩
        rw [toksOf_append]
        show toksOf (a.pieces ++ .p ',' :: .sp :: sepBy Arg.pieces (b :: bs)) ++ _ = _
        rw [toksOf_append, List.append_assoc]
        rfl
    obtain ⟨us, hu⟩ := this
    rw [hu, ht]
    exact ⟨t, ts ++ us, rfl, h1⟩

theorem readToks_instr (i : Instr) (h : i.good) : readToks (toksOf i.pieces) = some (.stmt (.instr none i)) := by
  have hr := readInstr_toks i h
  have hh := code_head i h
  obtain ⟨t, ts, ht, hc⟩ := args_head i
  show readToks (.w (joinDot (i.code.parts.map String.toList)) :: toksOf (Instr.argPieces i.args ++ [.p ';'])) = _
  rw [ht] at hr ⊢
  simp only [readToks, hh, ite_false]
  cases t with
  | w cs => simp only [hr, Option.map_some]
  | p c =>
    have : c ≠ ':' := by rintro rfl; exact hc rfl
    simp only [this, ite_false, hr, Option.map_some]

theorem readToks_guard (g : Guard) (i : Instr) (h : i.good) :
    readToks (toksOf (Stmt.guardPieces (some g) ++ i.pieces)) = some (.stmt (.instr (some g) i)) := by
  obtain ⟨n, p⟩ := g
  have hr := readInstr_toks i h
  cases n with
  | false =>
    show readToks (.p '@' :: .w p.text :: .w (joinDot (i.code.parts.map String.toList))
      :: toksOf (Instr.argPieces i.args ++ [.p ';'])) = _
    simp only [readToks, ite_true, readGuarded, readReg_text, Option.bind_some, hr, Option.map_some]
  | true =>
    show readToks (.p '@' :: .p '!' :: .w p.text :: .w (joinDot (i.code.parts.map String.toList))
      :: toksOf (Instr.argPieces i.args ++ [.p ';'])) = _
    simp only [readToks, ite_true, readGuarded, readReg_text, Option.bind_some, hr, Option.map_some]

theorem readParamLn_toks (d : ParamDecl) (h : d.good) (r : List Tok) (hr : Closed r) :
    readParamLn (toksOf d.pieces ++ r) = match (generalizing := false) r with
      | [] => some (.eparam d false)
      | [.p c] => if c = ',' then some (.eparam d true) else if c = ';' then some (.stmt (.param d)) else none
      | _ => none := by
  unfold readParamLn
  rw [readParam_toks d h r hr]
  rfl

theorem readToks_param (d : ParamDecl) (r : List Tok) : readToks (toksOf d.pieces ++ r) = readParamLn (toksOf d.pieces ++ r) := by
  obtain ⟨ts, ht⟩ := param_toks d
  rw [ht]
  have hh : (dotted "param").head? = some '.' := rfl
  simp only [List.cons_append, readToks, hh, ite_true, readDirective]

theorem readProto_toks (l : String) (rs ps : List ParamDecl) (h : (Stmt.proto l rs ps).good) :
    readToks (toksOf (Stmt.proto l rs ps).pieces) = some (.stmt (.proto l rs ps)) := by
  have h1 := readParams_toks ps h.2.2 [.p ';']
  have h2 := readParams_toks rs h.2.1 (.w ['_'] :: (toksOf (paramsPieces ps) ++ [.p ';']))
  have e : toksOf (Stmt.proto l rs ps).pieces = .w l.toList :: .p ':' :: .w (dotted "callprototype")
      :: (toksOf (paramsPieces rs) ++ .w ['_'] :: (toksOf (paramsPieces ps) ++ [.p ';'])) := by
    simp [Stmt.pieces, toksOf_append, toksOf_w, toksOf_p, toksOf_sp, toksOf_nil]
  rw [e]
  simp only [readToks, name_head h.1, ite_false, ite_true, readProto, readName_name h.1, Option.bind_some, h2, h1]
  rfl

theorem readVarLn (d : VarDecl) (h : (Ln.var d).good) : readToks (toksOf (Ln.var d).pieces) = some (.var d) := by
  have hv := readVar_toks d h.2.1 h.2.2
  have e : toksOf (Ln.var d).pieces = .w (dotted d.space.text) :: (toksOf (alignPieces d.align
      ++ .w (dotted d.ty.text) :: .sp :: .w d.name.toList :: (lenPieces d.len ++ initPieces d.init)) ++ [.p ';']) := by
    simp [Ln.pieces, VarDecl.pieces, toksOf_append, toksOf_w, toksOf_p, toksOf_sp, toksOf_nil]
  rw [e]
  have hh : (dotted d.space.text).head? = some '.' := rfl
  have n1 : ∀ s, s ∈ ["param", "reg", "version", "target", "address_size", "visible"] → dotted d.space.text ≠ dotted s := by
    intro s hs e
    have e := dotted_inj e
    subst e
    have := h.1
    cases hsp : d.space <;> rw [hsp] at hs this <;> first | exact this rfl | exact absurd hs (by decide)
  simp only [readToks, hh, ite_true, readDirective, n1 "param" (by decide), n1 "reg" (by decide),
    n1 "version" (by decide), n1 "target" (by decide), n1 "address_size" (by decide), n1 "visible" (by decide),
    ite_false, readDotted_dotted, Option.bind_some, readSpace_text, hv, Option.map_some]

theorem readFuncLn_toks (v : Bool) (n : String) (rs ps : List ParamDecl) (semi : Bool)
    (h : (Ln.func v n rs ps semi).good) :
    readFuncLn v (toksOf (Ln.retPieces rs ++ .w n.toList :: (paramsPieces ps ++ if semi then [.p ';'] else [])))
      = some (.func v n rs ps semi) := by
  have h1 := readParams_toks ps h.2.2 (if semi then [.p ';'] else [])
  have ht : toksOf (paramsPieces ps ++ if semi then [Piece.p ';'] else []) =
      toksOf (paramsPieces ps) ++ if semi then [Tok.p ';'] else [] := by
    cases semi <;> simp [toksOf, Piece.tok]
  cases rs with
  | nil =>
    show readFuncLn v (.w n.toList :: toksOf (paramsPieces ps ++ if semi then [.p ';'] else [])) = _
    rw [ht]
    simp only [readFuncLn, readName_name h.1, Option.bind_some, h1]
    cases semi <;> rfl
  | cons d ds =>
    have h2 := readParams_toks (d :: ds) h.2.1 (.w n.toList :: toksOf (paramsPieces ps ++ if semi then [.p ';'] else []))
    have e : toksOf (Ln.retPieces (d :: ds) ++ .w n.toList :: (paramsPieces ps ++ if semi then [.p ';'] else [])) =
        toksOf (paramsPieces (d :: ds)) ++ .w n.toList :: toksOf (paramsPieces ps ++ if semi then [.p ';'] else []) := by
      simp [Ln.retPieces, toksOf_append, toksOf_w, toksOf_sp]
    rw [e]
    have hp : ∃ q, toksOf (paramsPieces (d :: ds)) = .p '(' :: q := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ := hp
    rw [ht] at h2 ⊢
    rw [hq] at h2 ⊢
    simp only [List.cons_append] at h2 ⊢
    simp only [readFuncLn, h2, Option.bind_some, readName_name h.1, h1]
    cases semi <;> rfl

theorem readToks_ln (l : Ln) (h : l.good) : readToks (toksOf l.pieces) = some l := by
  cases l with
  | version a b =>
    show readVersion (dec a ++ '.' :: dec b) = _
    have hd : ∀ n, '.' ∉ dec n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        unfold dec
        split
        · rename_i hn
          simpa using fun e => (digit_plain ⟨n, by omega⟩).2.2.2.2.2.2 e.symm
        · rename_i hn
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨ih _ (by omega), fun e => (digit_plain ⟨n % 10, by omega⟩).2.2.2.2.2.2 e.symm⟩
    simp only [readVersion, splitDot_app _ _ (hd a), splitDot_one _ (hd b), readDec_dec, Option.bind_some, Option.map_some]
  | target n =>
    show (readName n.toList).map Ln.target = _
    rw [readName_name h]; rfl
  | size n =>
    show (readDec (dec n)).map Ln.size = _
    rw [readDec_dec]; rfl
  | var d => exact readVarLn d h
  | reg c n =>
    show ((readDotted (dotted c.text)).bind readCls).bind (fun c => (readDec (dec n)).map (Ln.reg c)) = _
    simp only [readDotted_dotted, Option.bind_some, readCls_text, readDec_dec, Option.map_some]
  | entry v n =>
    cases v with
    | false =>
      show (readName n.toList).map (Ln.entry false) = _
      rw [readName_name h]; rfl
    | true =>
      show (readName n.toList).map (Ln.entry true) = _
      rw [readName_name h]; rfl
  | eparam d c =>
    cases c with
    | false =>
      show readToks (toksOf (d.pieces ++ [])) = _
      rw [toksOf_append]
      show readToks (toksOf d.pieces ++ []) = _
      rw [readToks_param, readParamLn_toks d h [] (fun q e => by cases e)]
    | true =>
      show readToks (toksOf (d.pieces ++ [.p ','])) = _
      rw [toksOf_append]
      show readToks (toksOf d.pieces ++ [.p ',']) = _
      rw [readToks_param, readParamLn_toks d h _ (closed_p (c := ',') [] (by decide))]
      rfl
  | eclose => rfl
  | func v n rs ps semi =>
    have hf := readFuncLn_toks v n rs ps semi h
    cases v with
    | false => exact hf
    | true => exact hf
  | stmt s =>
    cases s with
    | label n =>
      show readToks [.w n.toList, .p ':'] = _
      simp only [readToks, name_head h, ite_false, ite_true, readName_name h, Option.map_some]
    | instr g i =>
      cases g with
      | none => exact readToks_instr i h
      | some g => exact readToks_guard g i h
    | openScope => rfl
    | closeScope => rfl
    | param d =>
      show readToks (toksOf (d.pieces ++ [.p ';'])) = _
      rw [toksOf_append]
      show readToks (toksOf d.pieces ++ [.p ';']) = _
      rw [readToks_param, readParamLn_toks d h _ (closed_p (c := ';') [] (by decide))]
      rfl
    | proto l rs ps => exact readProto_toks l rs ps h

theorem spaced_ln (l : Ln) (h : l.good) : Spaced false l.pieces := by
  have semi : Mark ';' := by unfold Mark; decide
  have dot : ∀ s, okPart s = true → ∀ r, Spaced true r → Spaced false (.w (dotted s) :: r) := by
    intro s hs r hr
    exact ⟨rfl, (word_dotted hs).1, (word_dotted hs).2, hr⟩
  have wrd : ∀ cs, Word cs → ∀ r, Spaced true r → Spaced false (.w cs :: r) := by
    intro cs hs r hr
    exact ⟨rfl, hs.1, hs.2, hr⟩
  cases l with
  | version a b =>
    apply dot "version" (by decide)
    apply wrd
    · constructor
      · simp
      · rw [List.all_append, List.all_cons, dec_word, dec_word]; decide
    · trivial
  | target n => exact dot "target" (by decide) _ (wrd _ (word_name h) _ trivial)
  | size n => exact dot "address_size" (by decide) _ (wrd _ (word_dec n) _ trivial)
  | var d =>
    have hp : okPart d.space.text = true := okPart_space _
    have hty := word_dotted (okPart_ty d.ty)
    have hn := word_name h.2.1
    have hi : Spaced true (initPieces d.init ++ [.p ';']) := by
      cases hd : d.init with
      | nil => exact ⟨semi, trivial⟩
      | cons i is =>
        have hg := h.2.2
        rw [hd] at hg
        refine ⟨by decide, by decide, ?_⟩
        show Spaced false ((sepBy Init.pieces (i :: is) ++ [.p '}']) ++ [.p ';'])
        rw [List.append_assoc]
        exact fits_sepBy _ _ (List.cons_ne_nil _ _) (fun x hx => fits_init x (hg x hx)) '}' _ (by unfold Mark; decide)
          ⟨semi, trivial⟩
    have hl : Spaced true (lenPieces d.len ++ (initPieces d.init ++ [.p ';'])) := by
      cases d.len with
      | none => exact hi
      | some m =>
        have hm := word_dec m
        refine ⟨by decide, rfl, hm.1, hm.2, by decide, ?_⟩
        cases hd : d.init with
        | nil => exact ⟨semi, trivial⟩
        | cons i is => rw [hd] at hi; exact hi
    show Spaced false (d.pieces ++ [.p ';'])
    have e : d.pieces ++ [.p ';'] = .w (dotted d.space.text) :: .sp :: (alignPieces d.align ++ .w (dotted d.ty.text)
        :: .sp :: .w d.name.toList :: (lenPieces d.len ++ (initPieces d.init ++ [.p ';']))) := by
      simp [VarDecl.pieces]
    rw [e]
    apply dot _ hp
    cases d.align with
    | none => exact ⟨rfl, hty.1, hty.2, rfl, hn.1, hn.2, hl⟩
    | some m =>
      have hm := word_dec m
      have ha := word_dotted (s := "align") (by decide)
      exact ⟨rfl, ha.1, ha.2, rfl, hm.1, hm.2, rfl, hty.1, hty.2, rfl, hn.1, hn.2, hl⟩
  | reg c n =>
    have hc : okPart c.text = true := by cases c <;> decide
    have hm : Word c.mark := by cases c <;> exact ⟨by decide, by decide⟩
    have hn := word_dec n
    exact dot "reg" (by decide) _ (dot _ hc _ ⟨rfl, hm.1, hm.2, by decide, rfl, hn.1, hn.2, by decide, by decide, trivial⟩)
  | entry v n =>
    have hn := word_name h
    have tail : Spaced false (.w (dotted "entry") :: .sp :: .w n.toList :: [.p '(']) :=
      dot "entry" (by decide) _ ⟨rfl, hn.1, hn.2, by decide, trivial⟩
    cases v with
    | false => exact tail
    | true => exact dot "visible" (by decide) _ tail
  | eparam d c =>
    have hf := fits_param d h
    cases c with
    | true => exact hf ',' [] (by unfold Mark; decide) trivial
    | false =>
      show Spaced false (d.pieces ++ [])
      have h1 := hf ',' [] (by unfold Mark; decide) trivial
      rw [List.append_nil]
      have cut : ∀ (b : Bool) (f : List Piece) (r : List Piece), Spaced b (f ++ r) → Spaced b f := by
        intro b f
        induction f generalizing b with
        | nil => intro r _; trivial
        | cons x f ih =>
          intro r hr
          cases x with
          | w cs => exact ⟨hr.1, hr.2.1, hr.2.2.1, ih _ r hr.2.2.2⟩
          | p c => exact ⟨hr.1, ih _ r hr.2⟩
          | sp => exact ih _ r hr
      exact cut _ _ _ h1
  | eclose => exact ⟨by decide, trivial⟩
  | func v n rs ps semi' =>
    have hn := word_name h.1
    have hps : Spaced true (paramsPieces ps ++ if semi' then [.p ';'] else []) := by
      have := spaced_params_sp ps h.2.2 (if semi' then [.p ';'] else []) (by cases semi' <;> first | trivial | exact ⟨semi, trivial⟩)
      exact this
    have tail : Spaced false (.w (dotted "func") :: .sp :: (Ln.retPieces rs ++ .w n.toList
        :: (paramsPieces ps ++ if semi' then [.p ';'] else []))) := by
      apply dot "func" (by decide)
      cases rs with
      | nil => exact ⟨rfl, hn.1, hn.2, hps⟩
      | cons d ds =>
        show Spaced false ((paramsPieces (d :: ds) ++ [.sp]) ++ _)
        rw [List.append_assoc]
        exact spaced_params_sp (d :: ds) h.2.1 _ ⟨rfl, hn.1, hn.2, hps⟩
    cases v with
    | false => exact tail
    | true => exact dot "visible" (by decide) _ tail
  | stmt s =>
    cases s with
    | label n => exact wrd _ (word_name h) _ ⟨by decide, trivial⟩
    | instr g i =>
      have hi := spaced_instr i h
      cases g with
      | none => exact hi
      | some g =>
        obtain ⟨n, p⟩ := g
        have hp := word_reg p
        cases n with
        | false => exact ⟨by decide, rfl, hp.1, hp.2, hi⟩
        | true => exact ⟨by decide, by decide, rfl, hp.1, hp.2, hi⟩
    | openScope => exact ⟨by decide, trivial⟩
    | closeScope => exact ⟨by decide, trivial⟩
    | param d => exact fits_param d h ';' [] semi trivial
    | proto l rs ps =>
      have hl := word_name h.1
      refine ⟨rfl, hl.1, hl.2, by decide, ?_⟩
      apply dot "callprototype" (by decide)
      exact spaced_params_sp rs h.2.1 _ ⟨rfl, by decide, by decide, spaced_params_sp ps h.2.2 _ ⟨semi, trivial⟩⟩

theorem readLine_chars (l : Ln) (h : l.good) : readLine l.chars = some l := by
  unfold readLine Ln.chars
  rw [lex_pieces _ (spaced_ln l h)]
  simp only [readToks_ln l h]
  exact ite_eq_left trivial

end Ptx

import Ptx.ReadRow

namespace Ptx

def notRegVar : List Ln → Prop
  | .reg _ _ :: _ | .var _ :: _ => False
  | _ => True

theorem takeRegs_none (r : List Ln) (h : ∀ c n q, r ≠ .reg c n :: q) : takeRegs r = ([], r) := by
  unfold takeRegs
  split
  · rename_i c n q; exact absurd rfl (h c n q)
  · rfl

theorem takeRegs_lns (rs : List (Cls × Nat)) (r : List Ln) (h : ∀ c n q, r ≠ .reg c n :: q) :
    takeRegs (rs.map (fun (c, n) => .reg c n) ++ r) = (rs, r) := by
  induction rs with
  | nil => exact takeRegs_none r h
  | cons a rs ih =>
    obtain ⟨c, n⟩ := a
    simp only [List.map_cons, List.cons_append, takeRegs, ih]

theorem takeVars_none (r : List Ln) (h : ∀ d q, r ≠ .var d :: q) : takeVars r = ([], r) := by
  unfold takeVars
  split
  · rename_i d q; exact absurd rfl (h d q)
  · rfl

theorem takeVars_lns (vs : List VarDecl) (r : List Ln) (h : ∀ d q, r ≠ .var d :: q) :
    takeVars (vs.map .var ++ r) = (vs, r) := by
  induction vs with
  | nil => exact takeVars_none r h
  | cons a rs ih => simp only [List.map_cons, List.cons_append, takeVars, ih]

def balanced : Nat → List Stmt → Bool
  | d, [] => d == 0
  | d, .openScope :: r => balanced (d + 1) r
  | 0, .closeScope :: _ => false
  | d + 1, .closeScope :: r => balanced d r
  | d, _ :: r => balanced d r

theorem takeBody_lns (b : List Stmt) (r : List Ln) (d : Nat) (h : balanced d b = true) :
    takeBody d (b.map .stmt ++ .stmt .closeScope :: r) = .ok (b, r) := by
  induction b generalizing d with
  | nil =>
    simp only [balanced, beq_iff_eq] at h
    subst h
    rfl
  | cons s b ih =>
    show takeBody d (.stmt s :: (b.map .stmt ++ .stmt .closeScope :: r)) = _
    cases s with
    | openScope => simp only [takeBody, ih (d + 1) h]
    | closeScope =>
      cases d with
      | zero => exact absurd h (by simp [balanced])
      | succ d => simp only [takeBody, Nat.add_sub_cancel, ih d h]
    | label n => simp only [takeBody, ih d h]
    | instr g i => simp only [takeBody, ih d h]
    | param p => simp only [takeBody, ih d h]
    | proto l a b' => simp only [takeBody, ih d h]

theorem takeParams_lns (ps : List ParamDecl) (r : List Ln) :
    takeParams (paramLns ps ++ .eclose :: r) = .ok (ps, r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs =>
      show takeParams (.eparam p true :: (paramLns (q :: qs) ++ .eclose :: r)) = _
      simp only [takeParams, ih]

def Head.good (h : Head) : Prop :=
  goodName h.name.toList = true ∧ (∀ d ∈ h.rets, d.good) ∧ (∀ d ∈ h.params, d.good) ∧ (h.kind = .entry → h.rets = [])

def Func.good (f : Func) : Prop :=
  f.head.good ∧ (∀ d ∈ f.vars, (Ln.var d).good) ∧ (∀ s ∈ f.body.toList, s.good) ∧ balanced 0 f.body.toList = true

def Item.good : Item → Prop
  | .var d => (Ln.var d).good
  | .declare h => h.good ∧ h.kind = .func
  | .define f => f.good

def Module.good (m : Module) : Prop := goodName m.target.toList = true ∧ ∀ i ∈ m.items, i.good

theorem takeFunc_lns (f : Func) (h : balanced 0 f.body.toList = true) (r : List Ln) :
    takeFunc f.head (.stmt .openScope :: (f.decls ++ (f.body.toList.map .stmt ++ [.stmt .closeScope])) ++ r) = .ok (f, r) := by
  obtain ⟨hd, rs, vs, b⟩ := f
  have h1 : takeRegs (rs.map (fun (c, n) => .reg c n) ++ (vs.map .var ++ (b.toList.map .stmt ++ .stmt .closeScope :: r)))
      = (rs, vs.map .var ++ (b.toList.map .stmt ++ .stmt .closeScope :: r)) := by
    apply takeRegs_lns
    intro c n q e
    cases vs with
    | nil => cases hb : b.toList <;> simp [hb] at e
    | cons v vs => simp at e
  have h2 : takeVars (vs.map .var ++ (b.toList.map .stmt ++ .stmt .closeScope :: r))
      = (vs, b.toList.map .stmt ++ .stmt .closeScope :: r) := by
    apply takeVars_lns
    intro d q e
    cases hb : b.toList <;> simp [hb] at e
  have h3 := takeBody_lns b.toList r 0 h
  have e : Ln.stmt .openScope :: (Func.decls ⟨hd, rs, vs, b⟩ ++ (b.toList.map .stmt ++ [.stmt .closeScope])) ++ r =
      .stmt .openScope :: (rs.map (fun (c, n) => .reg c n) ++ (vs.map .var ++ (b.toList.map .stmt ++ .stmt .closeScope :: r))) := by
    simp [Func.decls]
  simp only
  rw [e]
  simp only [takeFunc, h1, h2, h3, Array.toArray_toList]

theorem takeItem_lns (i : Item) (h : i.good) (r : List Ln) : takeItem (i.lns ++ r) = .ok (i, r) := by
  cases i with
  | var d => rfl
  | declare hd =>
    obtain ⟨k, v, n, rs, ps⟩ := hd
    have : k = .func := h.2
    subst this
    rfl
  | define f =>
    have hf := takeFunc_lns f h.2.2.2 r
    obtain ⟨⟨k, v, n, rs, ps⟩, regs, vars, b⟩ := f
    cases k with
    | func =>
      show takeItem (.func v n rs ps false :: (.stmt .openScope :: _ ++ r)) = _
      simp only [takeItem]
      rw [hf]
    | entry =>
      have hr : rs = [] := h.1.2.2.2 rfl
      subst hr
      have hp := takeParams_lns ps (.stmt .openScope :: (Func.decls ⟨⟨.entry, v, n, [], ps⟩, regs, vars, b⟩
        ++ (b.toList.map .stmt ++ [.stmt .closeScope])) ++ r)
      have e : (Item.define ⟨⟨.entry, v, n, [], ps⟩, regs, vars, b⟩).lns ++ r = .entry v n :: (paramLns ps ++ .eclose ::
          (.stmt .openScope :: (Func.decls ⟨⟨.entry, v, n, [], ps⟩, regs, vars, b⟩
            ++ (b.toList.map .stmt ++ [.stmt .closeScope])) ++ r)) := by
        simp [Item.lns, Func.lns, Head.lns]
      rw [e]
      simp only [takeItem, hp]
      rw [hf]

theorem item_lns_ne (i : Item) : 1 ≤ i.lns.length := by
  cases i with
  | var d => simp [Item.lns]
  | declare h =>
    obtain ⟨k, v, n, rs, ps⟩ := h
    cases k <;> simp [Item.lns, Head.lns]
  | define f => simp only [Item.lns, Func.lns, List.length_append, List.length_cons]; omega

theorem takeItems_lns (is : List Item) (h : ∀ i ∈ is, i.good) (n : Nat) (hl : (is.flatMap Item.lns).length ≤ n) :
    takeItems n (is.flatMap Item.lns) = .ok is := by
  induction is generalizing n with
  | nil => unfold takeItems; rfl
  | cons i is ih =>
    have h1 := item_lns_ne i
    rw [List.flatMap_cons, List.length_append] at hl
    cases n with
    | zero => omega
    | succ n =>
      have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) n (by omega)
      have ht := takeItem_lns i (h i List.mem_cons_self) (is.flatMap Item.lns)
      rw [List.flatMap_cons]
      cases hc : i.lns ++ is.flatMap Item.lns with
      | nil =>
        have := congrArg List.length hc
        rw [List.length_append, List.length_nil] at this
        omega
      | cons a as =>
        rw [hc] at ht
        simp only [takeItems, ht, hi]

theorem assemble_lns (m : Module) (h : ∀ i ∈ m.items, i.good) : assemble m.lns = .ok m := by
  obtain ⟨a, b, t, n, is⟩ := m
  have hi := takeItems_lns is h _ (Nat.le_refl _)
  show assemble (.version a b :: .target t :: .size n :: is.flatMap Item.lns) = _
  simp only [assemble, hi]
  exact ite_eq_left rfl

theorem head_lns_good (h : Head) (hg : h.good) (semi : Bool) : ∀ l ∈ h.lns semi, l.good := by
  obtain ⟨k, v, n, rs, ps⟩ := h
  cases k with
  | func =>
    intro l hl
    simp only [Head.lns, List.mem_singleton] at hl
    subst hl
    exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
  | entry =>
    intro l hl
    simp only [Head.lns, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    have hp : ∀ (ps : List ParamDecl), (∀ d ∈ ps, d.good) → ∀ l ∈ paramLns ps, l.good := by
      intro ps
      induction ps with
      | nil => intro _ l hl; cases hl
      | cons p ps ih =>
        intro hg l hl
        cases ps with
        | nil =>
          simp only [paramLns, List.mem_singleton] at hl
          subst hl
          exact hg p List.mem_cons_self
        | cons q qs =>
          simp only [paramLns, List.mem_cons] at hl
          rcases hl with rfl | hl
          · exact hg p List.mem_cons_self
          · exact ih (fun d hd => hg d (List.mem_cons_of_mem _ hd)) l (by simpa using hl)
    rcases hl with rfl | hl | rfl
    · exact hg.1
    · exact hp ps hg.2.2.1 l hl
    · trivial

theorem lns_good (m : Module) (h : m.good) : ∀ l ∈ m.lns, l.good := by
  intro l hl
  simp only [Module.lns, List.mem_append, List.mem_flatMap] at hl
  rcases hl with hl | ⟨i, hi, hl⟩
  · simp only [Module.headLns, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · trivial
    · exact h.1
    · trivial
  · have hg := h.2 i hi
    cases i with
    | var d => simp only [Item.lns, List.mem_singleton] at hl; subst hl; exact hg
    | declare hd => exact head_lns_good hd hg.1 true l hl
    | define f =>
      simp only [Item.lns, Func.lns, Func.decls, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
        or_false] at hl
      rcases hl with hl | rfl | (⟨x, _, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨s, hs, rfl⟩ | rfl
      · exact head_lns_good f.head hg.1 false l hl
      · trivial
      · trivial
      · exact hg.2.1 d hd
      · exact hg.2.2.1 s hs
      · trivial

theorem readStrips_lns (m : Module) (h : m.good) : readStrips (m.lns.map Ln.chars) = some m := by
  unfold readStrips
  rw [readAll_map readLine Ln.chars m.lns fun l hl => readLine_chars l (lns_good m h l hl)]
  simp only [assemble_lns m h.2]
  rfl

def Clean (cs : List Char) : Prop := '\n' ∉ cs ∧ ∃ c r, cs = c :: r ∧ c ≠ '\t'

theorem splitNl_line (cs r : List Char) (h : '\n' ∉ cs) : splitNl (cs ++ '\n' :: r) = cs :: splitNl r := by
  induction cs with
  | nil => simp [splitNl]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, splitNl, ite_eq_right (fun e => h.1 e.symm), ih h.2]

theorem splitNl_unlines (ls : List (List Char)) (h : ∀ l ∈ ls, '\n' ∉ l) : splitNl (unlines ls) = ls ++ [[]] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show splitNl ((l ++ ['\n']) ++ unlines ls) = _
    rw [List.append_assoc]
    show splitNl (l ++ '\n' :: unlines ls) = _
    rw [splitNl_line l _ (h l List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

def trim (ls : List (List Char)) : List (List Char) := (ls.map noTabs).filter (!·.isEmpty)

theorem trim_append (a b : List (List Char)) : trim (a ++ b) = trim a ++ trim b := by simp [trim]

theorem noTabs_clean {cs : List Char} (h : Clean cs) : noTabs cs = cs := by
  obtain ⟨_, c, r, rfl, hc⟩ := h
  simp [noTabs, hc]

theorem noTabs_tab (cs : List Char) : noTabs ('\t' :: cs) = noTabs cs := by simp [noTabs]

theorem trim_cons {a : List Char} {b : List Char} (h : noTabs a = b) (hb : b ≠ []) (r : List (List Char)) :
    trim (a :: r) = b :: trim r := by
  have : (!b.isEmpty) = true := by simp [hb]
  simp [trim, h, this]

theorem noTabs_text (l : Ln) (h : Clean l.chars) : noTabs l.text = l.chars := by
  unfold Ln.text
  split
  · rw [noTabs_tab, noTabs_clean h]
  · exact noTabs_clean h

theorem clean_ne {cs : List Char} (h : Clean cs) : cs ≠ [] := by
  obtain ⟨_, c, r, rfl, _⟩ := h
  exact List.cons_ne_nil _ _

theorem trim_texts (ls : List Ln) (h : ∀ l ∈ ls, Clean l.chars) : trim (ls.map Ln.text) = ls.map Ln.chars := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hc := h l List.mem_cons_self
    rw [List.map_cons, trim_cons (noTabs_text l hc) (clean_ne hc), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem trim_scope (b : List Stmt) (d : Nat) (h : ∀ s ∈ b, Clean (Ln.stmt s).chars) :
    trim (scopeText d b) = b.map fun s => (Ln.stmt s).chars := by
  induction b generalizing d with
  | nil => rfl
  | cons s b ih =>
    have hc := h s List.mem_cons_self
    have hr := fun d => ih d fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := noTabs_text _ hc
    cases s with
    | openScope => rw [scopeText, trim_cons (by rw [noTabs_tab]; exact h1) (clean_ne hc), hr]; rfl
    | closeScope => rw [scopeText, trim_cons (by rw [noTabs_tab]; exact h1) (clean_ne hc), hr]; rfl
    | label n => rw [scopeText, trim_cons h1 (clean_ne hc), hr] <;> first | rfl | exact Stmt.noConfusion
    | instr g i => rw [scopeText, trim_cons h1 (clean_ne hc), hr] <;> first | rfl | exact Stmt.noConfusion
    | param p => rw [scopeText, trim_cons h1 (clean_ne hc), hr] <;> first | rfl | exact Stmt.noConfusion
    | proto l a c => rw [scopeText, trim_cons h1 (clean_ne hc), hr] <;> first | rfl | exact Stmt.noConfusion

theorem trim_blank (r : List (List Char)) : trim ([] :: r) = trim r := by simp [trim, noTabs]

theorem trim_item (i : Item) (h : ∀ l ∈ i.lns, Clean l.chars) : trim i.rows = i.lns.map Ln.chars := by
  cases i with
  | var d => exact trim_texts _ h
  | declare hd => exact trim_texts _ h
  | define f =>
    simp only [Item.lns, Func.lns, List.mem_append, List.mem_cons] at h
    have h1 := trim_texts (f.head.lns false) fun l hl => h l (.inl hl)
    have h2 := h (.stmt .openScope) (.inr (.inl rfl))
    have h3 := trim_texts f.decls fun l hl => h l (.inr (.inr (.inl hl)))
    have h4 := trim_scope f.body.toList 0 fun s hs => h _ (.inr (.inr (.inr (.inl (List.mem_map_of_mem hs)))))
    have h5 := h (.stmt .closeScope) (.inr (.inr (.inr (.inr (.inl rfl)))))
    show trim (([] :: (f.head.lns false).map Ln.text) ++ (Ln.stmt .openScope).text :: f.decls.map Ln.text
      ++ [] :: scopeText 0 f.body.toList ++ [(Ln.stmt .closeScope).text]) = _
    rw [trim_append, trim_append, trim_append, trim_blank, trim_blank, h1,
      trim_cons (noTabs_text _ h2) (clean_ne h2), h3, h4, trim_cons (noTabs_text _ h5) (clean_ne h5)]
    simp [Item.lns, Func.lns, trim]

theorem trim_rows (m : Module) (h : ∀ l ∈ m.lns, Clean l.chars) : trim m.rows = m.lns.map Ln.chars := by
  unfold Module.rows Module.lns
  unfold Module.lns at h
  simp only [List.mem_append, List.mem_flatMap] at h
  rw [trim_append, trim_texts _ fun l hl => h l (.inl hl), List.map_append]
  congr 1
  have h2 : ∀ i ∈ m.items, ∀ l ∈ i.lns, Clean l.chars := fun i hi l hl => h l (.inr ⟨i, hi, hl⟩)
  generalize m.items = is at h2
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.flatMap_cons, trim_append, List.map_append, trim_item i (h2 i List.mem_cons_self),
      ih fun x hx => h2 x (List.mem_cons_of_mem _ hx)]

theorem rows_line (m : Module) (h : ∀ l ∈ m.lns, Clean l.chars) : ∀ r ∈ m.rows, '\n' ∉ r := by
  have text : ∀ l ∈ m.lns, '\n' ∉ l.text := by
    intro l hl
    unfold Ln.text
    split
    · simp only [List.mem_cons, not_or]
      exact ⟨by decide, (h l hl).1⟩
    · exact (h l hl).1
  have scope : ∀ (b : List Stmt) (d : Nat), (∀ s ∈ b, '\n' ∉ (Ln.stmt s).text) → ∀ r ∈ scopeText d b, '\n' ∉ r := by
    intro b
    induction b with
    | nil => intro d _ r hr; cases hr
    | cons s b ih =>
      intro d hs r hr
      have h1 := hs s List.mem_cons_self
      have h2 := fun d => ih d fun x hx => hs x (List.mem_cons_of_mem _ hx)
      cases s <;> simp only [scopeText, List.mem_cons] at hr <;> rcases hr with rfl | hr
      all_goals first
        | exact h1
        | exact h2 _ r hr
        | (simp only [List.mem_cons, not_or]; exact ⟨by decide, h1⟩)
  intro r hr
  unfold Module.rows at hr
  unfold Module.lns at text
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hr text
  rcases hr with ⟨l, hl, rfl⟩ | ⟨i, hi, hr⟩
  · exact text l (.inl hl)
  · have ti : ∀ l ∈ i.lns, '\n' ∉ l.text := fun l hl => text l (.inr ⟨i, hi, hl⟩)
    cases i with
    | var d =>
      simp only [Item.rows, List.mem_map] at hr
      obtain ⟨l, hl, rfl⟩ := hr
      exact ti l hl
    | declare hd =>
      simp only [Item.rows, List.mem_map] at hr
      obtain ⟨l, hl, rfl⟩ := hr
      exact ti l hl
    | define f =>
      simp only [Item.lns, Func.lns, List.mem_append, List.mem_cons] at ti
      simp only [Item.rows, Func.rows, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
      rcases hr with (((rfl | ⟨l, hl, rfl⟩) | rfl | ⟨l, hl, rfl⟩) | rfl | hr) | rfl
      · simp
      · exact ti l (.inl hl)
      · exact ti _ (.inr (.inl rfl))
      · exact ti l (.inr (.inr (.inl hl)))
      · simp
      · exact scope _ 0 (fun s hs => ti _ (.inr (.inr (.inr (.inl (List.mem_map_of_mem hs)))))) r hr
      · exact ti _ (.inr (.inr (.inr (.inr (.inl rfl)))))

theorem strips_print (m : Module) (h : ∀ l ∈ m.lns, Clean l.chars) :
    strips (print m).toList = m.lns.map Ln.chars := by
  unfold print strips
  rw [String.toList_ofList, splitNl_unlines _ (rows_line m h)]
  show trim (m.rows ++ [[]]) = _
  rw [trim_append, trim_rows m h]
  simp [trim, noTabs]

theorem clean_ln (l : Ln) (h : l.good) : Clean l.chars := by
  have hs := spaced_ln l h
  have key : ∀ (ps : List Piece) (b : Bool), Spaced b ps → '\n' ∉ charsOf ps ∧ '\t' ∉ charsOf ps := by
    intro ps
    induction ps with
    | nil => intro b _; exact ⟨by simp [charsOf], by simp [charsOf]⟩
    | cons p ps ih =>
      intro b hp
      cases p with
      | w cs =>
        have h1 := ih _ hp.2.2.2
        have hw := List.all_eq_true.mp hp.2.2.1
        show '\n' ∉ cs ++ charsOf ps ∧ '\t' ∉ cs ++ charsOf ps
        simp only [List.mem_append, not_or]
        exact ⟨⟨fun hm => absurd (hw _ hm) (by decide), h1.1⟩, ⟨fun hm => absurd (hw _ hm) (by decide), h1.2⟩⟩
      | p c =>
        have h1 := ih _ hp.2
        have hc := hp.1.1
        show '\n' ∉ c :: charsOf ps ∧ '\t' ∉ c :: charsOf ps
        simp only [List.mem_cons, not_or]
        exact ⟨⟨by rintro rfl; exact absurd hc (by decide), h1.1⟩, ⟨by rintro rfl; exact absurd hc (by decide), h1.2⟩⟩
      | sp =>
        have h1 := ih _ hp
        show '\n' ∉ ' ' :: charsOf ps ∧ '\t' ∉ ' ' :: charsOf ps
        simp only [List.mem_cons, not_or]
        exact ⟨⟨by decide, h1.1⟩, ⟨by decide, h1.2⟩⟩
  have hk := key l.pieces false hs
  refine ⟨hk.1, ?_⟩
  cases hc : l.chars with
  | nil =>
    exfalso
    have hr := readLine_chars l h
    rw [hc] at hr
    exact absurd hr (by simp [readLine, lex, lexGo, flush, readToks])
  | cons c r =>
    refine ⟨c, r, rfl, ?_⟩
    rintro rfl
    have := hk.2
    unfold Ln.chars at hc
    rw [hc] at this
    exact this List.mem_cons_self

theorem read_print (m : Module) (h : m.good) : read (print m) = .ok m := by
  unfold read
  rw [strips_print m fun l hl => clean_ln l (lns_good m h l hl), readStrips_lns m h]

theorem readLine_eq {cs : List Char} {l : Ln} (h : readLine cs = some l) : l.chars = cs := by
  unfold readLine at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h

theorem assemble_eq {ls : List Ln} {m : Module} (h : assemble ls = .ok m) : m.lns = ls := by
  unfold assemble at h
  split at h
  · split at h
    · simp only at h
      split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

theorem read_strips {t : String} {m : Module} (h : read t = .ok m) : m.lns.map Ln.chars = strips t.toList := by
  unfold read at h
  split at h
  · rename_i m' hm
    cases h
    unfold readStrips at hm
    split at hm
    · rename_i lns hl
      cases ha : assemble lns with
      | error n => rw [ha] at hm; cases hm
      | ok m' =>
        rw [ha] at hm
        cases hm
        rw [assemble_eq ha]
        exact map_readAll readLine Ln.chars _ _ (fun a b => readLine_eq) hl
    · cases hm
  · cases h

theorem strips_clean (t : List Char) : ∀ l ∈ strips t, Clean l := by
  have nl : ∀ (t : List Char), ∀ l ∈ splitNl t, '\n' ∉ l := by
    intro t
    induction t with
    | nil => intro l hl; simp only [splitNl, List.mem_singleton] at hl; subst hl; simp
    | cons c t ih =>
      intro l hl
      simp only [splitNl] at hl
      split at hl
      · simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp
        · exact ih l hl
      · rename_i hc
        split at hl
        · simp only [List.mem_singleton] at hl; subst hl; simpa using fun e => hc e.symm
        · rename_i p ps hp
          rw [hp] at ih
          simp only [List.mem_cons] at hl
          rcases hl with rfl | hl
          · simp only [List.mem_cons, not_or]
            exact ⟨fun e => hc e.symm, ih p List.mem_cons_self⟩
          · exact ih l (List.mem_cons_of_mem _ hl)
  intro l hl
  simp only [strips, List.mem_filter, List.mem_map] at hl
  obtain ⟨⟨x, hx, rfl⟩, he⟩ := hl
  have h1 := nl t x hx
  refine ⟨fun hm => h1 ((List.dropWhile_sublist _).mem hm), ?_⟩
  cases hc : noTabs x with
  | nil => rw [hc] at he; exact absurd he (by decide)
  | cons c r =>
    refine ⟨c, r, rfl, ?_⟩
    rintro rfl
    have := List.head?_dropWhile_not (p := (· == '\t')) (l := x)
    unfold noTabs at hc
    rw [hc] at this
    simp at this

theorem read_print_strips {t : String} {m : Module} (h : read t = .ok m) :
    strips (print m).toList = strips t.toList := by
  have h1 := read_strips h
  rw [strips_print m, h1]
  intro l hl
  exact strips_clean t.toList _ (by rw [← h1]; exact List.mem_map_of_mem hl)

theorem read_again {t : String} {m : Module} (h : read t = .ok m) : read (print m) = .ok m := by
  have h1 := read_print_strips h
  unfold read at h ⊢
  rw [h1]
  split at h
  · rename_i hm; cases h; rfl
  · cases h

theorem read_same {t u : String} {m : Module} (ht : read t = .ok m) (hu : read u = .ok m) :
    strips t.toList = strips u.toList := by
  rw [← read_strips ht, ← read_strips hu]

theorem print_inj {m n : Module} (hm : m.good) (hn : n.good) (h : print m = print n) : m = n := by
  have h1 := read_print m hm
  rw [h, read_print n hn] at h1
  cases h1
  rfl

end Ptx

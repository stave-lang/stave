import Ptx.Parse

namespace Ptx

theorem readTy_text (t : Ty) : readTy t.text = some t := by cases t <;> rfl
theorem readCls_text (t : Cls) : readCls t.text = some t := by cases t <;> rfl
theorem readSpace_text (t : Space) : readSpace t.text = some t := by cases t <;> rfl
theorem readScope_text (t : Scope) : readScope t.text = some t := by cases t <;> rfl
theorem readSem_text (t : Sem) : readSem t.text = some t := by cases t <;> rfl
theorem readCmp_text (t : Cmp) : readCmp t.text = some t := by cases t <;> rfl
theorem readRnd_text (t : Rnd) : readRnd t.text = some t := by cases t <;> rfl
theorem readAtomOp_text (t : AtomOp) : readAtomOp t.text = some t := by cases t <;> rfl
theorem readSem_space (sp : Space) : readSem sp.text = none := by cases sp <;> rfl

theorem readOrd_parts (o : Option Order) (sp : Space) (r : List String) :
    readOrd (ordParts o ++ sp.text :: r) = (o, sp.text :: r) := by
  cases o with
  | none =>
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [ordParts, List.nil_append, readOrd, readSem_space]
  | some o =>
    simp only [ordParts, List.cons_append, List.nil_append, readOrd, readSem_text, readScope_text]

def vecOk' (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4

theorem readVec_parts (n : Nat) (t : Ty) (h : vecOk' n) : readVec (vecParts n ++ [t.text]) = (n, [t.text]) := by
  rcases h with rfl | rfl | rfl
  · cases t <;> rfl
  · rfl
  · rfl

def Code.good : Code → Prop
  | .ld _ _ n _ | .st _ _ n _ => vecOk' n
  | .other _ => False
  | _ => True

theorem readMemCode_parts (l : Bool) (o : Option Order) (sp : Space) (n : Nat) (t : Ty) (h : vecOk' n) :
    readMemCode l (ordParts o ++ sp.text :: (vecParts n ++ [t.text])) =
      some (if l then .ld o sp n t else .st o sp n t) := by
  unfold readMemCode
  rw [readOrd_parts]
  simp only [readVec_parts n t h, readSpace_text, readTy_text, Option.map_some]

theorem readAtom_parts (o : Option Order) (sp : Space) (op : AtomOp) (t : Ty) :
    readAtom (ordParts o ++ [sp.text, op.text, t.text]) = some (.atom o sp op t) := by
  unfold readAtom
  rw [readOrd_parts]
  simp only [readSpace_text, readTy_text, readAtomOp_text]

theorem readCode_parts (c : Code) (h : c.good) : readCode c.parts = some c := by
  cases c with
  | ld o sp n t => exact readMemCode_parts true o sp n t h
  | st o sp n t => exact readMemCode_parts false o sp n t h
  | atom o sp op t => exact readAtom_parts o sp op t
  | un op t => cases op <;> cases t <;> rfl
  | bin op t => cases op <;> cases t <;> rfl
  | tern op t => cases op <;> cases t <;> rfl
  | cvt r dt src =>
    cases r with
    | none =>
      show readCvt [dt.text, src.text] = _
      simp only [readCvt, readTy_text]
    | some r =>
      show readCvt [r.text, dt.text, src.text] = _
      simp only [readCvt, readTy_text, readRnd_text]
  | setp c t => cases c <;> cases t <;> rfl
  | mov t => cases t <;> rfl
  | selp t => cases t <;> rfl
  | cvta sp => cases sp <;> rfl
  | cvtaTo sp => cases sp <;> rfl
  | isspacep sp => cases sp <;> rfl
  | fence o => obtain ⟨s, c⟩ := o; cases s <;> cases c <;> rfl
  | other s => exact absurd h id
  | _ => rfl

def okPart (s : String) : Bool := !s.toList.isEmpty && s.toList.all fun c => isWord c && c != '.'

theorem okPart_ty (t : Ty) : okPart t.text = true := by cases t <;> decide
theorem okPart_space (t : Space) : okPart t.text = true := by cases t <;> decide
theorem okPart_scope (t : Scope) : okPart t.text = true := by cases t <;> decide
theorem okPart_sem (t : Sem) : okPart t.text = true := by cases t <;> decide
theorem okPart_cmp (t : Cmp) : okPart t.text = true := by cases t <;> decide
theorem okPart_rnd (t : Rnd) : okPart t.text = true := by cases t <;> decide
theorem okPart_atom (t : AtomOp) : okPart t.text = true := by cases t <;> decide
theorem okParts_un (op : Un) : op.parts.all okPart = true := by cases op <;> decide
theorem okParts_bin (op : Bin) : op.parts.all okPart = true := by cases op <;> decide
theorem okParts_tern (op : Tern) : op.parts.all okPart = true := by cases op <;> decide
theorem okParts_ord (o : Option Order) : (ordParts o).all okPart = true := by
  cases o with
  | none => rfl
  | some o => simp [ordParts, okPart_sem, okPart_scope]
theorem okParts_vec (n : Nat) : (vecParts n).all okPart = true := by
  unfold vecParts
  split
  · decide
  · split <;> decide

theorem okParts (c : Code) (h : c.good) : c.parts.all okPart = true := by
  have lit : ["mov", "cvt", "setp", "selp", "ld", "st", "cvta", "u64", "to", "isspacep", "bra", "exit", "ret",
    "call", "bar", "sync", "warp", "fence", "atom", "shfl", "idx", "b32", "vote", "ballot", "match", "any",
    "activemask", "nanosleep", "u32", "stacksave"].all okPart = true := by decide
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at lit
  cases c with
  | cvt r dt src => cases r <;> simp [Code.parts, okPart_ty, okPart_rnd, lit]
  | other s => exact absurd h id
  | _ => simp [Code.parts, okPart_ty, okPart_space, okPart_scope, okPart_sem, okPart_cmp, okPart_atom,
      okParts_un, okParts_bin, okParts_tern, okParts_ord, okParts_vec, lit]

theorem parts_ne (c : Code) : c.parts ≠ [] := by
  cases c with
  | un op t => cases op <;> simp [Code.parts, Un.parts]
  | bin op t => cases op <;> simp [Code.parts, Bin.parts]
  | tern op t => cases op <;> simp [Code.parts, Tern.parts]
  | cvt r dt src => cases r <;> simp [Code.parts]
  | _ => simp [Code.parts]

theorem okPart_dot {s : String} (h : okPart s = true) : '.' ∉ s.toList := by
  unfold okPart at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro hm
  have := h.2 _ hm
  simp at this

theorem okPart_word {s : String} (h : okPart s = true) : s.toList.all isWord = true := by
  unfold okPart at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.mpr fun c hc => (h.2 c hc).1

theorem okPart_ne {s : String} (h : okPart s = true) : s.toList ≠ [] := by
  unfold okPart at h
  simp only [Bool.and_eq_true] at h
  intro e
  rw [e] at h
  exact absurd h.1 (by decide)

theorem joinDot_word (ps : List String) (h : ps.all okPart = true) :
    (joinDot (ps.map String.toList)).all isWord = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases ps with
    | nil => exact okPart_word h.1
    | cons q qs =>
      show (p.toList ++ '.' :: joinDot ((q :: qs).map String.toList)).all isWord = true
      rw [List.all_append, List.all_cons, okPart_word h.1, ih h.2]
      decide

theorem joinDot_head (ps : List String) (hn : ps ≠ []) (h : ps.all okPart = true) :
    ∃ c r, joinDot (ps.map String.toList) = c :: r ∧ c ≠ '.' := by
  cases ps with
  | nil => exact absurd rfl hn
  | cons p ps =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := okPart_ne h.1
    have h2 := okPart_dot h.1
    cases hp : p.toList with
    | nil => exact absurd hp h1
    | cons c r =>
      rw [hp] at h2
      simp only [List.mem_cons, not_or] at h2
      cases ps with
      | nil => exact ⟨c, r, by rw [List.map_cons, hp]; rfl, fun e => h2.1 e.symm⟩
      | cons q qs =>
        exact ⟨c, r ++ '.' :: joinDot ((q :: qs).map String.toList), by rw [List.map_cons, hp]; rfl,
          fun e => h2.1 e.symm⟩

theorem readCode_word (c : Code) (h : c.good) :
    readCode ((splitDot (joinDot (c.parts.map String.toList))).map String.ofList) = some c := by
  rw [splitDot_joinDot]
  · rw [List.map_map]
    have : c.parts.map (String.ofList ∘ String.toList) = c.parts := by
      conv => rhs; rw [← List.map_id c.parts]
      apply List.map_congr_left
      intro s _
      simp
    rw [this]
    exact readCode_parts c h
  · simp [parts_ne c]
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact okPart_dot (List.all_eq_true.mp (okParts c h) s hs)

end Ptx

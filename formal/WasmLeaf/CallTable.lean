import WasmLeaf.CallFind

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region Dest)
open Leaf (Contract Goes Reach Moves Turn Called AtCall)

theorem Keeps.same {P : Prog} {M : Ir.Module} {f : FnId} {own : List Region} {m0 m : Mem} {a0 a b : Wasm.State}
    (K : Keeps P M f own m0 a0 m a) (hg : b.globals = a.globals) (hm : b.mem = a.mem) : Keeps P M f own m0 a0 m b := by
  have hs : sp b = sp a := sp_congr hg
  exact ⟨hg ▸ K.globals, hs ▸ K.align, hs ▸ K.low, hs ▸ K.down, by rw [hs, hm]; exact K.mem, by rw [hs]; exact K.mine,
    K.live, K.slots, by rw [hm]; exact K.size, by rw [hm]; exact K.kept⟩

theorem enter_drop {M : Ir.Module} {c : Ir.Choice} {g : FnId} {as : List Val} {e : Val} {d : Dest} {m : Mem} {b : Ir.Block}
    (hb : M.block? g 0 = some b) (hn : b.params.length ≤ as.length) : Ir.enter M c g (as ++ [e]) d m = Ir.enter M c g as d m := by
  have hz : b.params.zip (as ++ [e]) = b.params.zip as := by
    have : ∀ (xs : List (Ir.Vid × Ty)) (ys : List Val), xs.length ≤ ys.length → xs.zip (ys ++ [e]) = xs.zip ys := by
      intro xs
      induction xs with
      | nil => intro ys _; rfl
      | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ys => rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons, ih ys (Nat.le_of_succ_le_succ h)]
    exact this _ _ hn
  unfold Ir.enter
  rw [hb]
  dsimp only
  rw [ite_eq_right (by rw [List.length_append]; omega), ite_eq_right (by omega)]
  unfold Ir.bind
  rw [hz]

theorem atCall_drop {F : Ir.Fixed} {M : Ir.Module} {s : Ir.State} {g : FnId} {as : List Val} {e : Val} {d : Dest}
    {below : List Ir.Frame} {b : Ir.Block} (h : AtCall F M s g (as ++ [e]) d below) (hb : M.block? g 0 = some b)
    (hn : b.params.length ≤ as.length) : AtCall F M s g as d below where
  live := h.live
  held := h.held
  fns := h.fns
  over := h.over
  go c s0 hc hs := by
    refine h.go c s0 hc ?_
    unfold Ir.start at hs ⊢
    rw [enter_drop hb hn]
    exact hs

theorem Args.snoc {P : Prog} {T : Types} {g : Wasm.Memory} {top : Nat} {t : Ty} {v : Val} {xs : List Wasm.Value}
    (h1 : Rep T g t v xs) (h2 : Apart P T top t xs) : ∀ {ts : List Ty} {as : List Val} {vs : List Wasm.Value},
    Args P T g top ts as vs → Args P T g top (ts ++ [t]) (as ++ [v]) (vs ++ xs)
  | [], [], vs, h => by
    have h : vs = [] := h
    subst h
    exact ⟨xs, [], (List.append_nil _).symm, h1, h2, rfl⟩
  | [], _ :: _, _, h => (h : False).elim
  | _ :: _, [], _, h => (h : False).elim
  | t0 :: ts, v0 :: as, vs, h => by
    obtain ⟨p, q, rfl, k1, k2, k3⟩ := (h : ∃ p q, vs = p ++ q ∧ Rep T g t0 v0 p ∧ Apart P T top t0 p ∧ Args P T g top ts as q)
    exact ⟨p, q ++ xs, List.append_assoc _ _ _, k1, k2, Args.snoc h1 h2 k3⟩

def thunkCode (n w : Nat) : List Wasm.Instr := (List.range n).map .localGet ++ [.call w, .end_]

def thunk (P : Prog) (w w' : Nat) : Bool :=
  match P.mod.sig? w, P.mod.sig? w', P.mod.body? w' with
  | some t, some t', some c => decide (t'.params = t.params ++ [.i64]) && decide (t'.results = t.results) &&
    decide (c.locals = []) && decide (c.code.toList = thunkCode t.params.length w) &&
    (List.range (t.params.length + 2)).all fun pc => (P.asks w' pc).isNone
  | _, _, _ => false

structure Thunk (P : Prog) (w w' : Nat) (t t' : Wasm.FuncTy) (c : Wasm.Body) : Prop where
  sig : P.mod.sig? w = some t
  sig' : P.mod.sig? w' = some t'
  body : P.mod.body? w' = some c
  params : t'.params = t.params ++ [.i64]
  results : t'.results = t.results
  locals : c.locals = []
  code : c.code.toList = thunkCode t.params.length w
  quiet : ∀ pc, pc < t.params.length + 2 → P.asks w' pc = none

theorem thunk_sound {P : Prog} {w w' : Nat} (h : thunk P w w' = true) : ∃ t t' c, Thunk P w w' t t' c := by
  unfold thunk at h
  split at h
  · rename_i t t' c e1 e2 e3
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨t, t', c, e1, e2, e3, h1, h2, h3, h4, h5⟩
  · cases h

section Walk

variable {P : Prog} {w w' : Nat} {t t' : Wasm.FuncTy} {c : Wasm.Body}

theorem Thunk.at_get (T : Thunk P w w' t t' c) {j : Nat} (hj : j < t.params.length) : c.code[j]? = some (.localGet j) := by
  rw [← Array.getElem?_toList, T.code]
  unfold thunkCode
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_range hj]
  rfl

theorem Thunk.at_call (T : Thunk P w w' t t' c) : c.code[t.params.length]? = some (.call w) := by
  rw [← Array.getElem?_toList, T.code]
  unfold thunkCode
  rw [List.getElem?_append_right (by simp)]
  simp

theorem Thunk.at_end (T : Thunk P w w' t t' c) : c.code[t.params.length + 1]? = some .end_ := by
  rw [← Array.getElem?_toList, T.code]
  unfold thunkCode
  rw [List.getElem?_append_right (by simp)]
  simp

def inThunk (w' : Nat) (t : Wasm.FuncTy) (ls : List Wasm.Value) (j : Nat) (st : List Wasm.Value) : Wasm.Frame :=
  ⟨w', j, t.results.length, ls, st, []⟩

theorem Thunk.walk (T : Thunk P w w' t t' c) (M : Ir.Module) {vs : List Wasm.Value} (hv : vs.length = t.params.length)
    {ls : List Wasm.Value} (hl : ∀ j, j < vs.length → ls[j]? = vs[j]?) (a : Wasm.State) (rest : List Wasm.Frame) :
    ∀ j, j ≤ vs.length → Reach (contract P M) { a with frames := inThunk w' t ls 0 [] :: rest }
      { a with frames := inThunk w' t ls j (vs.take j).reverse :: rest } := by
  intro j
  induction j with
  | zero => intro _; exact .here (C := contract P M) _
  | succ j ih =>
    intro hj
    refine Goes.trans (ih (by omega)) (.more (C := contract P M) ?_ (.here (C := contract P M) _))
    let s : Wasm.State := { a with frames := inThunk w' t ls j (vs.take j).reverse :: rest }
    have A : At P s (inThunk w' t ls j (vs.take j).reverse) rest (.localGet j) :=
      ⟨rfl, ⟨c, T.body, (T.at_get (by omega) : c.code[j]? = some (.localGet j))⟩, (T.quiet j (by omega) : P.asks w' j = none)⟩
    refine A.move (A.step fun b _ => ?_)
    have e : ls[j]? = some (vs[j]'(by omega)) := by rw [hl j (by omega), List.getElem?_eq_getElem]
    unfold Wasm.exec
    show (match ls[j]? with
      | none => Wasm.Out.stuck .badIndex
      | some v => .next { s with frames := (inThunk w' t ls j (vs.take j).reverse).go (v :: (vs.take j).reverse) :: rest }) = _
    have e2 : (vs.take (j + 1)).reverse = vs[j]'(by omega) :: (vs.take j).reverse := by
      rw [← List.take_append_getElem (by omega : j < vs.length), List.reverse_append]
      rfl
    rw [e, e2]
    rfl

end Walk

section Through

variable {P : Prog} {M : Ir.Module} {f g : FnId} {args as : List Val} {own : List Region} {m0 m : Mem}
  {a0 a : Wasm.State} {vs st : List Wasm.Value} {w w' ty : Nat} {fr : Wasm.Frame} {rest : List Wasm.Frame} {c : BitVec 32}
  {e : BitVec 64} {h : Ir.Head} {b0 : Ir.Block} {t t0 t' : Wasm.FuncTy} {c0 c' : Wasm.Body}

theorem thunk_here (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (hl : a.left = a0.left)
    (S : Sends P M f g as m a0 a vs) (C : Callee P M g w h b0 t c0) (k : Sent P M.tab.types a.mem (sp a) h as vs)
    (T : Thunk P w w' t0 t' c') (hA : At P a fr rest (.callIndirect ty)) (hS : Slot P.mod ty w' c)
    (hs : fr.stack = .i32 c :: .i64 e :: (vs.reverse ++ st)) :
    (∃ x, Reach (contract P M) a x ∧ Fault P x) ∨ ∃ b, Moves (contract P M) a [] b ∧ Enter P M g as m b ∧ b.left < a0.left ∧
      a0.left ≤ b.left + 2 ∧ ∀ v m' b', Leave P M g m b v m' b' →
        ∃ d, Reach (contract P M) b' d ∧ Back P M f g own m0 a0 m a fr rest vs st v m' d := by
  have ht : t0 = t := Option.some.inj (T.sig.symm.trans C.sig)
  subst ht
  have hp := k.sig C.want
  have hn : vs.length = t0.params.length := by rw [hp, List.length_map]
  have hrev : (vs ++ [Wasm.Value.i64 e]).reverse = .i64 e :: vs.reverse := by simp
  have hact : P.mod.activation w' (vs ++ [.i64 e]) = some (inThunk w' t0 (vs ++ [.i64 e]) 0 []) := by
    unfold Wasm.Module.activation
    rw [T.body, T.sig']
    show some (Wasm.Frame.mk w' 0 t'.results.length (vs ++ [.i64 e] ++ c'.locals.flatMap fun p => List.replicate p.1 p.2.zero) [] []) = _
    rw [T.locals, T.results, List.flatMap_nil, List.append_nil]
    rfl
  have T1 : Target P.mod w' (vs ++ [.i64 e]) (inThunk w' t0 (vs ++ [.i64 e]) 0 []) :=
    ⟨⟨t', T.sig', by rw [T.params, List.length_append, List.length_append, hn]; rfl⟩, hact⟩
  have h1 := step_indirect hA hS T1 (st := st) (by rw [hs, hrev]; rfl)
  by_cases hz : a.left = 0
  · rw [ite_eq_left hz] at h1
    exact .inl ⟨a, .here (C := contract P M) _, .engine h1⟩
  rw [ite_eq_right hz] at h1
  let back : List Wasm.Frame := { fr with pc := fr.pc + 1, stack := st } :: rest
  let a1 : Wasm.State := entered a (inThunk w' t0 (vs ++ [.i64 e]) 0 []) fr st rest
  let top : Wasm.Frame := inThunk w' t0 (vs ++ [.i64 e]) vs.length vs.reverse
  let a2 : Wasm.State := { a1 with frames := top :: back }
  have r1 : Reach (contract P M) a1 a2 := by
    have h2 := T.walk M hn (ls := vs ++ [.i64 e]) (fun j hj => List.getElem?_append_left hj) a1 back vs.length (Nat.le_refl _)
    rw [List.take_length] at h2
    exact h2
  have m1 : Moves (contract P M) a [] a2 := .inl ⟨a1, hA.move h1, r1⟩
  have hA2 : At P a2 top back (.call w) := ⟨rfl, ⟨c', T.body, by show c'.code[vs.length]? = _; rw [hn]; exact T.at_call⟩,
    (T.quiet vs.length (by omega) : P.asks w' vs.length = none)⟩
  obtain ⟨new, T2⟩ := C.target k
  have h2 := step_call hA2 T2 (st := []) (List.append_nil _).symm
  have hl2 : a2.left = a.left - 1 := rfl
  by_cases hy : a2.left = 0
  · rw [ite_eq_left hy] at h2
    exact .inl ⟨a2, m1.goes, .engine h2⟩
  rw [ite_eq_right hy] at h2
  let a3 : Wasm.State := entered a2 new top [] back
  have hl3 : a3.left = a2.left - 1 := rfl
  have I : Into P w vs ({ top with pc := top.pc + 1, stack := [] } :: back) a a3 :=
    ⟨⟨new, _, back, rfl, rfl, T2.body⟩, rfl, rfl, by omega⟩
  refine .inr ⟨a3, Moves.of_goes m1.goes (hA2.move h2), K.enter E S C.fn (Nat.le_of_eq hl) I, by omega, by omega, fun v m' b' L => ?_⟩
  obtain ⟨h', caller, tl, ws, k1, k2, k3, k4⟩ := L.got S I
  cases k2
  rw [C.head] at k1
  cases k1
  have hw : ws.length = t0.results.length := by
    have h3 := C.want
    unfold sigOf at h3
    rw [returned_types k4] at h3
    split at h3
    · rename_i e2
      cases e2
      cases h3
      rw [List.length_map]
    · cases h3
  have hb3 : b'.left = a2.left := by rw [L.left]; omega
  let last : Wasm.Frame := inThunk w' t0 (vs ++ [.i64 e]) (vs.length + 1) ws
  have hf : b'.frames = last :: back := by
    refine k3.trans ?_
    show inThunk w' t0 (vs ++ [.i64 e]) (vs.length + 1) (ws ++ []) :: back = _
    rw [List.append_nil]
  have hA3 : At P b' last back .end_ := ⟨hf, ⟨c', T.body, by show c'.code[vs.length + 1]? = _; rw [hn]; exact T.at_end⟩,
    (T.quiet (vs.length + 1) (by omega) : P.asks w' (vs.length + 1) = none)⟩
  let d : Wasm.State := { b' with frames := { fr with pc := fr.pc + 1, stack := ws ++ st } :: rest, left := b'.left + 1 }
  have h4 : Wasm.step P.mod b' = .next d := hA3.step fun b _ => by
    unfold Wasm.exec
    show Wasm.leave b' last back = _
    unfold Wasm.leave
    have h5 : last.stack.take last.arity = ws := by show ws.take t0.results.length = ws; rw [← hw, List.take_length]
    rw [ite_eq_right (by show ¬ ws.length < t0.results.length; omega), h5]
  have hz3 := L.size
  refine ⟨d, .more (C := contract P M) (hA3.move h4) (.here (C := contract P M) _), (K.call S I L).same rfl rfl,
    L.globals.trans I.globals, by show b'.left + 1 = _; omega, ⟨h, ws, C.head, k4, rfl⟩, fun x => K.home E S I L, L.slots, hz3⟩

end Through

end WasmLeaf

import WasmLeaf.CallFrame

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region Dest)
open Leaf (Contract Goes Reach Moves Turn Called AtCall)

def sized (P : Prog) (M : Ir.Module) (n : Nat) : Contract := { contract P M with size := fun _ => n }

theorem sized_one (P : Prog) (M : Ir.Module) : sized P M 1 = contract P M := rfl

theorem goes_sized {P : Prog} {M : Ir.Module} {n : Nat} {a b : (contract P M).State} {tr : List Ir.Event}
    (k : Goes (contract P M) a tr b) : Goes (sized P M n) a tr b := by
  induction k with
  | here _ => exact .here (C := sized P M n) _
  | more h1 _ ih => exact .more (C := sized P M n) h1 ih
  | talk h1 _ _ => exact h1.elim

theorem moves_sized {P : Prog} {M : Ir.Module} {n : Nat} {a b : (contract P M).State} {tr : List Ir.Event}
    (k : Moves (contract P M) a tr b) : Moves (sized P M n) a tr b := by
  rcases k with ⟨z, h1, h2⟩ | ⟨z, e, u, h1, _, _⟩
  · exact .inl ⟨z, h1, goes_sized h2⟩
  · exact h1.elim

structure At (P : Prog) (a : Wasm.State) (fr : Wasm.Frame) (rest : List Wasm.Frame) (i : Wasm.Instr) : Prop where
  frames : a.frames = fr :: rest
  code : ∃ b, P.mod.body? fr.fn = some b ∧ b.code[fr.pc]? = some i
  quiet : P.asks fr.fn fr.pc = none

section Step

variable {P : Prog} {a b : Wasm.State} {fr : Wasm.Frame} {rest : List Wasm.Frame} {i : Wasm.Instr} {o : Wasm.Out}

theorem At.step (h : At P a fr rest i) (e : ∀ b, P.mod.body? fr.fn = some b → Wasm.exec P.mod b a fr rest i = o) :
    Wasm.step P.mod a = o := by
  obtain ⟨b, h1, h2⟩ := h.code
  rw [Wasm.step_eq h.frames h1 h2]
  exact e b h1

theorem At.ask (h : At P a fr rest i) : askAt P a = none := by
  unfold askAt Wasm.State.at?
  rw [h.frames]
  exact h.quiet

theorem move_of (h : askAt P a = none) (e : Wasm.step P.mod a = .next b) : move P a = some b := by
  unfold move
  rw [h, e]

theorem At.move (h : At P a fr rest i) (e : Wasm.step P.mod a = .next b) : WasmLeaf.move P a = some b :=
  move_of h.ask e

end Step

def entered (a : Wasm.State) (new fr : Wasm.Frame) (st : List Wasm.Value) (rest : List Wasm.Frame) : Wasm.State :=
  { a with frames := new :: { fr with pc := fr.pc + 1, stack := st } :: rest, left := a.left - 1 }

structure Target (N : Wasm.Module) (w : Nat) (vs : List Wasm.Value) (new : Wasm.Frame) : Prop where
  sig : ∃ t, N.sig? w = some t ∧ t.params.length = vs.length
  body : N.activation w vs = some new

theorem invoke_eq {N : Wasm.Module} {a : Wasm.State} {fr new : Wasm.Frame} {rest : List Wasm.Frame} {w : Nat}
    {vs st : List Wasm.Value} (T : Target N w vs new) (hs : fr.stack = vs.reverse ++ st) :
    Wasm.invoke N a fr rest w = if a.left = 0 then .full else .next (entered a new fr st rest) := by
  obtain ⟨t, h1, h2⟩ := T.sig
  have h3 : fr.stack.take t.params.length = vs.reverse := by
    rw [hs, h2, ← List.length_reverse, List.take_left]
  have h4 : fr.stack.drop t.params.length = st := by
    rw [hs, h2, ← List.length_reverse, List.drop_left]
  have h5 : ¬ fr.stack.length < t.params.length := by
    rw [hs, List.length_append, List.length_reverse]
    omega
  unfold Wasm.invoke
  rw [h1]
  dsimp only
  rw [ite_eq_right h5, h3, h4, List.reverse_reverse, T.body]
  rfl

theorem step_call {P : Prog} {a : Wasm.State} {fr new : Wasm.Frame} {rest : List Wasm.Frame} {w : Nat}
    {vs st : List Wasm.Value} (h : At P a fr rest (.call w)) (T : Target P.mod w vs new) (hs : fr.stack = vs.reverse ++ st) :
    Wasm.step P.mod a = if a.left = 0 then .full else .next (entered a new fr st rest) :=
  h.step fun b _ => by
    show Wasm.exec P.mod b a fr rest (.call w) = _
    unfold Wasm.exec
    exact invoke_eq T hs

structure Slot (N : Wasm.Module) (ty w : Nat) (c : BitVec 32) : Prop where
  inside : c.toNat < N.tableSize
  held : N.slot c.toNat = some w
  type : ∃ t, N.types[ty]? = some t ∧ N.sig? w = some t

theorem step_indirect {P : Prog} {a : Wasm.State} {fr new : Wasm.Frame} {rest : List Wasm.Frame} {ty w : Nat} {c : BitVec 32}
    {vs st : List Wasm.Value} (h : At P a fr rest (.callIndirect ty)) (S : Slot P.mod ty w c) (T : Target P.mod w vs new)
    (hs : fr.stack = .i32 c :: (vs.reverse ++ st)) :
    Wasm.step P.mod a = if a.left = 0 then .full else .next (entered a new fr st rest) :=
  h.step fun b _ => by
    obtain ⟨t, h1, h2⟩ := S.type
    unfold Wasm.exec
    rw [hs]
    dsimp only
    rw [ite_eq_right (Nat.not_le.mpr S.inside), S.held]
    dsimp only
    rw [h1]
    dsimp only
    rw [ite_eq_left h2]
    exact invoke_eq (fr := { fr with stack := vs.reverse ++ st }) T rfl

structure Back (P : Prog) (M : Ir.Module) (f g : FnId) (own : List Region) (m0 : Mem) (a0 : Wasm.State) (m : Mem) (a : Wasm.State)
    (fr : Wasm.Frame) (rest : List Wasm.Frame) (vs st : List Wasm.Value) (v : Option Val) (m' : Mem) (b : Wasm.State) : Prop where
  keeps : Keeps P M f own m0 a0 m' b
  globals : b.globals = a.globals
  left : b.left = a.left
  value : ∃ h ws, M.head? g = some h ∧ Returned M.tab.types vs b.mem h.ret v ws ∧
    b.frames = { fr with pc := fr.pc + 1, stack := ws ++ st } :: rest
  home : ∀ x : BitVec 64, Home (sp a) (sp a0) x → (∀ r ∈ m.live, r.has x 1 = false) → ¬ OutAt M g vs x → b.mem.fn x = a.mem.fn x
  slots : ∀ r ∈ m.live, r.kind = .slot → r ∈ m'.live
  size : a.mem.size ≤ b.mem.size

section Turns

variable {P : Prog} {M : Ir.Module} {f g : FnId} {args as : List Val} {own : List Region} {m0 m : Mem}
  {a0 a b : Wasm.State} {vs st : List Wasm.Value} {w : Nat} {fr new : Wasm.Frame} {rest : List Wasm.Frame}

theorem entered_into (hb : P.mod.activation w vs = some new) :
    Into P w vs ({ fr with pc := fr.pc + 1, stack := st } :: rest) a (entered a new fr st rest) :=
  ⟨⟨new, _, rest, rfl, rfl, hb⟩, rfl, rfl, Nat.sub_le _ _⟩

theorem Keeps.back (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (S : Sends P M f g as m a0 a vs)
    (I : Into P w vs ({ fr with pc := fr.pc + 1, stack := st } :: rest) a b) (hl : b.left + 1 = a.left) {v : Option Val} {m' : Mem}
    {b' : Wasm.State} (L : Leave P M g m b v m' b') : Back P M f g own m0 a0 m a fr rest vs st v m' b' := by
  obtain ⟨h, caller, tl, ws, h1, h2, h3, h4⟩ := L.got S I
  cases h2
  have hz := L.size
  rw [I.mem] at hz
  exact ⟨K.call S I L, L.globals.trans I.globals, by rw [L.left, hl], ⟨h, ws, h1, h4, h3⟩, fun x => K.home E S I L, L.slots, hz⟩

theorem call_by (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (hl : a.left = a0.left)
    (S : Sends P M f g as m a0 a vs) (hw : P.fn g = some w) (hq : askAt P a = none) (hb : P.mod.activation w vs = some new)
    (e : Wasm.step P.mod a = if a.left = 0 then .full else .next (entered a new fr st rest)) :
    Fault P a ∨ ∃ b, move P a = some b ∧ Enter P M g as m b ∧ b.left < a0.left ∧ a0.left ≤ b.left + 1 ∧
      ∀ v m' b', Leave P M g m b v m' b' → Back P M f g own m0 a0 m a fr rest vs st v m' b' := by
  by_cases hz : a.left = 0
  · rw [ite_eq_left hz] at e
    exact .inl (.engine e)
  · rw [ite_eq_right hz] at e
    have I : Into P w vs ({ fr with pc := fr.pc + 1, stack := st } :: rest) a (entered a new fr st rest) := entered_into hb
    have hb : (entered a new fr st rest).left = a.left - 1 := rfl
    exact .inr ⟨_, move_of hq e, K.enter E S hw (Nat.le_of_eq hl) I, by omega, by omega,
      fun v m' b' L => K.back E S I (by omega) L⟩

theorem call_here (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (hl : a.left = a0.left)
    (S : Sends P M f g as m a0 a vs) (hw : P.fn g = some w) (h : At P a fr rest (.call w)) (T : Target P.mod w vs new)
    (hs : fr.stack = vs.reverse ++ st) :
    Fault P a ∨ ∃ b, move P a = some b ∧ Enter P M g as m b ∧ b.left < a0.left ∧ a0.left ≤ b.left + 1 ∧
      ∀ v m' b', Leave P M g m b v m' b' → Back P M f g own m0 a0 m a fr rest vs st v m' b' :=
  call_by E K hl S hw h.ask T.body (step_call h T hs)

def Late (C : Contract) (R : Ir.State → C.State → Prop) (s : Ir.State) (a : C.State) : Prop := ∃ d, Reach C a d ∧ R s d

theorem Late.now {C : Contract} {R : Ir.State → C.State → Prop} {s : Ir.State} {a : C.State} (h : R s a) : Late C R s a :=
  ⟨a, .here _, h⟩

theorem turn_mono {C : Contract} {W : World} {calls : FnId → List FnId} {R Q : Ir.State → C.State → Prop} {m0 : Mem} {a0 : C.State}
    (hR : ∀ s a, R s a → Q s a) {s : Ir.State} {a : C.State} (T : Turn C W M calls f args m0 a0 R s a) :
    Turn C W M calls f args m0 a0 Q s a := by
  cases T with
  | wrong w b h1 h2 => exact .wrong w b h1 h2
  | go s' b h1 h2 h3 => exact .go s' b h1 h2 (hR _ _ h3)
  | ret v m b h1 h2 h3 => exact .ret v m b h1 h2 h3
  | trap q st m b h1 h2 h3 h4 => exact .trap q st m b h1 h2 h3 h4
  | tight b h1 h2 h3 => exact .tight b h1 h2 h3
  | halt o as m b h1 h2 h3 => exact .halt o as m b h1 h2 h3
  | full t g as d fr b h1 h2 hf h3 h4 h5 => exact .full t g as d fr b h1 h2 hf h3 h4 h5
  | call t g as d fr b h1 h2 hf hg h3 c =>
    exact .call t g as d fr b h1 h2 hf hg h3 ⟨c.enter, c.less, c.size, fun c' s0 tr v m' b' e1 e2 e3 => hR _ _ (c.back c' s0 tr v m' b' e1 e2 e3)⟩

theorem turn_before {C : Contract} {W : World} {calls : FnId → List FnId} {R : Ir.State → C.State → Prop} {m0 : Mem} {a0 : C.State}
    {s t : Ir.State} {a b : C.State} {tr : List Ir.Event} (hs : Ir.Runs W M s tr t) (h : Goes C a tr b)
    (T : Turn C W M calls f args m0 a0 R t b) : Turn C W M calls f args m0 a0 R s a := by
  cases T with
  | wrong w x h1 h2 => exact .wrong w x (h1.pre hs) (h.trans h2)
  | go s' x h1 h2 h3 => exact .go s' x (.pre hs h1) (.pre h h2) h3
  | ret v m x h1 h2 h3 => exact .ret v m x (h1.pre hs) (h.trans h2) h3
  | trap q st m x h1 h2 h3 h4 => exact .trap q st m x (h1.pre hs) (h.trans h2) h3 h4
  | tight x h1 h2 h3 => exact .tight x h1 h2 h3
  | halt o as m x h1 h2 h3 => exact .halt o as m x (h1.pre hs) (h.trans h2) h3
  | full t g as d fr x h1 h2 hf h3 h4 h5 => exact .full t g as d fr x (hs.append h1) h2 hf h3 (h.trans h4) h5
  | call t g as d fr x h1 h2 hf hg h3 c => exact .call t g as d fr x (hs.append h1) h2 hf hg (.pre h h3) c

theorem sim_late {C : Contract} {W : World} {calls : FnId → List FnId} {R : Ir.State → C.State → Prop} {m0 : Mem} {a0 : C.State}
    (start : ∃ c s0, Ir.start M c f args m0 = some s0 ∧ Late C R s0 a0)
    (turn : ∀ s a, R s a → Turn C W M calls f args m0 a0 (Late C R) s a) : Leaf.FnSim C W M calls f args m0 a0 (Late C R) :=
  ⟨start, fun s _ ⟨d, h1, h2⟩ => turn_before (.here _) h1 (turn s d h2)⟩

theorem turn_of {n : Nat} {W : World} {calls : FnId → List FnId} {R : Ir.State → Wasm.State → Prop} {s t : Ir.State}
    {a1 : Wasm.State} {d : Dest} {fi : Ir.Frame} {J : Option Val → Mem → Wasm.State → Prop} (E : Enter P M f args m0 a0)
    (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fi]) (hf : fi.fn = f) (hg : g ∈ calls f)
    (hm : Reach (contract P M) a1 a)
    (h : (∃ c, Reach (contract P M) a c ∧ Fault P c) ∨ ∃ b, Moves (contract P M) a [] b ∧ Enter P M g as t.mem b ∧ b.left < a0.left ∧
      a0.left ≤ b.left + n ∧ ∀ v m' b', Leave P M g t.mem b v m' b' → J v m' b')
    (hR : ∀ v m' b, J v m' b → R ⟨[{ fi with env := Ir.give fi.env d v }], m'⟩ b) :
    Turn (sized P M n) W M calls f args m0 a0 R s a1 := by
  rcases h with ⟨c, h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · refine .full (C := sized P M n) t g as d fi c hr hc hf ?_ (goes_sized (Goes.trans hm h1)) h2
    show a0.left < n + (P.limit + 1)
    have := E.left
    omega
  · have h6 := Moves.pre hm h1
    exact .call (C := sized P M n) t g as d fi b hr hc hf hg (moves_sized h6) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

theorem turn_call {n : Nat} (hn : 1 ≤ n) {W : World} {calls : FnId → List FnId} {R : Ir.State → Wasm.State → Prop} {s t : Ir.State}
    {a1 : Wasm.State} {d : Dest} {fi : Ir.Frame} (E : Enter P M f args m0 a0) (hr : Ir.Runs W M s [] t)
    (hc : AtCall W.toFixed M t g as d [fi]) (hf : fi.fn = f) (hg : g ∈ calls f) (hm : Reach (contract P M) a1 a)
    (K : Keeps P M f own m0 a0 t.mem a) (hl : a.left = a0.left) (S : Sends P M f g as t.mem a0 a vs) (hw : P.fn g = some w)
    (h : At P a fr rest (.call w)) (T : Target P.mod w vs new) (hs : fr.stack = vs.reverse ++ st)
    (hR : ∀ v m' b, Back P M f g own m0 a0 t.mem a fr rest vs st v m' b → R ⟨[{ fi with env := Ir.give fi.env d v }], m'⟩ b) :
    Turn (sized P M n) W M calls f args m0 a0 R s a1 := by
  refine turn_of E hr hc hf hg hm ?_ hR
  rcases call_here E K hl S hw h T hs with h1 | ⟨b, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨a, .here _, h1⟩
  · exact .inr ⟨b, .inl ⟨b, h1, .here _⟩, h2, h3, by omega, h5⟩

end Turns

end WasmLeaf

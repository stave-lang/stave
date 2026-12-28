import IrKit.Stack
import IrMem.Word
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {A B : Module}

structure Aside (w : Word) (n n' : Mem) : Prop where
  bytes : ∀ a, ¬ inWord w a → n.byte a = n'.byte a
  live : n.live = n'.live
  thread : n.thread = n'.thread

theorem Aside.refl (w : Word) (n : Mem) : Aside w n n := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Aside.symm {n n' : Mem} (h : Aside w n n') : Aside w n' n := ⟨fun a no => (h.bytes a no).symm, h.live.symm, h.thread.symm⟩

theorem Aside.trans {a b c : Mem} (h : Aside w a b) (k : Aside w b c) : Aside w a c :=
  ⟨fun x no => (h.bytes x no).trans (k.bytes x no), h.live.trans k.live, h.thread.trans k.thread⟩

theorem Aside.off {a b c : Mem} (h : Aside w a b) (k : Off w b c) : Off w a c :=
  ⟨fun x y no e => k.bytes x y no (h.bytes x no ▸ e), fun r hr => k.live r (h.live ▸ hr), h.thread.trans k.thread⟩

theorem Off.aside {a b c : Mem} (h : Off w a b) (k : Aside w b c) : Off w a c :=
  ⟨fun x y no e => k.bytes x no ▸ h.bytes x y no e, fun r hr => k.live ▸ h.live r hr, h.thread.trans k.thread⟩

def sans (w : Word) (n : Mem) : Mem := n.write w [none, none, none, none]

theorem write_live (m : Mem) (a : Word) (cs : Cells) : (m.write a cs).live = m.live := Mem.write_live m a cs

theorem write_thread (cs : Cells) : ∀ (m : Mem) (a : Word), (m.write a cs).thread = m.thread := by
  induction cs with
  | nil => intro m a; rfl
  | cons c cs ih => intro m a; exact (ih _ _).trans (Mem.poke_thread m a c)

theorem add_steps (w : Word) (i j : Nat) : w + BitVec.ofNat 64 i + BitVec.ofNat 64 j = w + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem add_ne {w : Word} {i j : Nat} (hi : i < 4) (hj : j < 4) (h : i ≠ j) : w + BitVec.ofNat 64 i ≠ w + BitVec.ofNat 64 j := by
  intro e
  rw [BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

theorem write_four (m : Mem) (w : Word) (a b c d : Option UInt8) (x : Word) : (m.write w [a, b, c, d]).byte x =
    if x = w + BitVec.ofNat 64 3 then d else if x = w + BitVec.ofNat 64 2 then c else if x = w + BitVec.ofNat 64 1 then b else
      if x = w + BitVec.ofNat 64 0 then a else m.byte x := by
  have h1 : w + 1 = w + BitVec.ofNat 64 1 := rfl
  have h2 : w + 1 + 1 = w + BitVec.ofNat 64 2 := by rw [h1]; exact add_steps w 1 1
  have h3 : w + 1 + 1 + 1 = w + BitVec.ofNat 64 3 := by rw [h2]; exact add_steps w 2 1
  have h4 : w + BitVec.ofNat 64 2 + 1 = w + BitVec.ofNat 64 3 := by rw [← h2]; exact h3
  have h0 : w = w + BitVec.ofNat 64 0 := by simp
  simp only [Mem.write, Mem.poke_byte, h2, h4]
  simp only [h1, eq_comm (b := x)]
  rw [← h0]

theorem write_out (m : Mem) {cs : Cells} (hc : cs.length = 4) {x : Word} (h : ¬ inWord w x) : (m.write w cs).byte x = m.byte x := by
  match cs, hc with
  | [a, b, c, d], _ =>
    rw [write_four]
    rw [ite_eq_right fun e => h ⟨3, by omega, e⟩, ite_eq_right fun e => h ⟨2, by omega, e⟩, ite_eq_right fun e => h ⟨1, by omega, e⟩,
      ite_eq_right fun e => h ⟨0, by omega, e⟩]

theorem write_in (m : Mem) {cs : Cells} (hc : cs.length = 4) {i : Nat} (hi : i < 4) : (m.write w cs).byte (w + BitVec.ofNat 64 i) = (cs[i]?).join := by
  match cs, hc with
  | [a, b, c, d], _ =>
    rw [write_four]
    match i, hi with
    | 0, _ => rw [ite_eq_right (add_ne (by omega) (by omega) (by omega)), ite_eq_right (add_ne (by omega) (by omega) (by omega)),
        ite_eq_right (add_ne (by omega) (by omega) (by omega)), ite_eq_left rfl]; rfl
    | 1, _ => rw [ite_eq_right (add_ne (by omega) (by omega) (by omega)), ite_eq_right (add_ne (by omega) (by omega) (by omega)), ite_eq_left rfl]; rfl
    | 2, _ => rw [ite_eq_right (add_ne (by omega) (by omega) (by omega)), ite_eq_left rfl]; rfl
    | 3, _ => rw [ite_eq_left rfl]; rfl

theorem write_aside (m : Mem) {cs : Cells} (hc : cs.length = 4) : Aside w (m.write w cs) m :=
  ⟨fun _ no => write_out m hc no, write_live m w cs, write_thread cs m w⟩

def held (w : Word) (n : Mem) : Cells := n.cells w 4

theorem held_write (m : Mem) {cs : Cells} (hc : cs.length = 4) : held w (m.write w cs) = cs := by
  match cs, hc with
  | [a, b, c, d], h =>
    show [(m.write w [a, b, c, d]).byte (w + BitVec.ofNat 64 0), (m.write w [a, b, c, d]).byte (w + BitVec.ofNat 64 1),
      (m.write w [a, b, c, d]).byte (w + BitVec.ofNat 64 2), (m.write w [a, b, c, d]).byte (w + BitVec.ofNat 64 3)] = _
    rw [write_in m h (by omega), write_in m h (by omega), write_in m h (by omega), write_in m h (by omega)]
    rfl

theorem held_at {n : Mem} {i : Nat} (hi : i < 4) : (held w n)[i]? = some (n.byte (w + BitVec.ofNat 64 i)) := by
  unfold held Mem.cells
  rw [List.getElem?_map, List.getElem?_range hi]; rfl

theorem less_of_held {n m : Mem} (h : Off w n m) (k : ∀ i < 4, ∀ b, (held w n)[i]? = some (some b) → (held w m)[i]? = some (some b)) : n.Less m := by
  refine ⟨fun a b e => ?_, h.live, h.thread⟩
  by_cases hin : inWord w a
  · obtain ⟨i, hi, rfl⟩ := hin
    have := k i hi b (by rw [held_at hi, e])
    rw [held_at hi] at this
    exact Option.some.inj this
  · exact h.bytes a b hin e

theorem sans_aside (n : Mem) : Aside w n (sans w n) := (write_aside n rfl).symm

theorem sans_less {n m : Mem} (h : Off w n m) : (sans w n).Less m := by
  refine less_of_held ((sans_aside n).symm.off h) fun i hi b e => ?_
  unfold sans at e
  rw [held_write n rfl] at e
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => cases e

inductive Beside (w : Word) (n n' : Mem) : Out → Out → Prop
  | next {fs : List Frame} {m m' : Mem} : Aside w m m' → held w m = held w n → held w m' = held w n' → Beside w n n' (.next ⟨fs, m⟩) (.next ⟨fs, m'⟩)
  | ask {o as k} : Beside w n n' (.ask o as k) (.ask o as k)
  | ret {v m m'} : Aside w m m' → Beside w n n' (.fin (.ret v m)) (.fin (.ret v m'))
  | trap {k s m m'} : Aside w m m' → Beside w n n' (.fin (.trap k s m)) (.fin (.trap k s m'))
  | wrong {x} : Beside w n n' (.fin (.wrong x)) (.fin (.wrong x))
  | none : Beside w n n' .noChoice .noChoice

def Blind (F : Fixed) (A : Module) (w : Word) (s : State) : Prop :=
  ∀ n', Aside w s.mem n' → ∀ c, Beside w s.mem n' (step F A c s) (step F A c ⟨s.frames, n'⟩)

abbrev Sub := Vid → Opnd

def reOp (σ : Sub) : Opnd → Opnd
  | .val v => σ v
  | o => o

def Inj (σ : Sub) : Prop := ∀ u r v, σ u = .val v → σ r = .val v → u = r

def Envs (F : Fixed) (T : Tables) (σ : Sub) (e e' : Env) : Prop := ∀ v x, e[v]? = some x → opnd F T e' (σ v) = x

inductive ResRel (σ : Sub) : Option Vid → Option Vid → Prop
  | none : ResRel σ none none
  | some {r r' : Vid} : σ r = .val r' → ResRel σ (some r) (some r')

def resRel (σ : Sub) : Option Vid → Option Vid → Bool
  | none, none => true
  | some r, some r' => σ r == .val r'
  | _, _ => false

inductive Dests (σ : Sub) : Dest → Dest → Prop
  | none : Dests σ .none .none
  | reg {r r' : Vid} : σ r = .val r' → Dests σ (.reg r) (.reg r')
  | status {r r' : Vid} : σ r = .val r' → Dests σ (.status r) (.status r')

structure ReInst (σ : Sub) (i j : Inst) : Prop where
  op : i.op = j.op
  ty : i.ty = j.ty
  tys : i.tys = j.tys
  site : i.site = j.site
  args : j.args = i.args.map (reOp σ)
  res : ResRel σ i.res j.res

def reInst (σ : Sub) (i j : Inst) : Bool :=
  i.op == j.op && i.ty == j.ty && i.tys == j.tys && i.site == j.site && j.args == i.args.map (reOp σ) && resRel σ i.res j.res

def reTarget (σ : Sub) (t : Target) : Target := ⟨t.blk, t.args.map (reOp σ)⟩

def reTerm (σ : Sub) : Term → Term
  | .br t => .br (reTarget σ t)
  | .cbr c t f => .cbr (reOp σ c) (reTarget σ t) (reTarget σ f)
  | .switch c cs d => .switch (reOp σ c) (cs.map fun p => (p.1, reTarget σ p.2)) (reTarget σ d)
  | .ret o => .ret (o.map (reOp σ))
  | .unreachable => .unreachable

def reParams (σ : Sub) : List (Vid × Ty) → List (Vid × Ty) → Bool
  | [], [] => true
  | p :: ps, q :: qs => σ p.1 == .val q.1 && reParams σ ps qs
  | _, _ => false

theorem reInst_spec {σ : Sub} {i j : Inst} (h : reInst σ i j = true) : ReInst σ i j := by
  simp only [reInst, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  revert h6
  cases i.res <;> cases j.res <;> simp only [resRel, beq_iff_eq] <;> intro h <;> first | exact .none | exact .some h | cases h

theorem reParams_length {σ : Sub} : ∀ {ps qs : List (Vid × Ty)}, reParams σ ps qs = true → ps.length = qs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [reParams, Bool.and_eq_true] at h
    simp only [List.length_cons, reParams_length h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

section
variable {F : Fixed} {T : Tables} {σ : Sub} {e e' : Env}

theorem opnd_env {o : Opnd} (h : ∀ v, o ≠ .val v) : opnd F T e o = opnd F T e' o := by
  cases o <;> first | rfl | exact absurd rfl (h _)

theorem opnd_val (e : Env) (v : Vid) : opnd F T e (.val v) = (e[v]?).getD (.int 0) := by
  show e.getD v (.int 0) = _
  rw [Std.TreeMap.getD_eq_getD_getElem?]

theorem Envs.opnd (h : Envs F T σ e e') {a : Opnd} (k : ∀ v, a = .val v → (e[v]?).isSome = true) : Ir.opnd F T e' (reOp σ a) = Ir.opnd F T e a := by
  cases a with
  | val v =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (k v rfl)
    rw [opnd_val, hx]; exact h v x hx
  | _ => rfl

theorem Envs.opnds (h : Envs F T σ e e') : ∀ {as : List Opnd}, (∀ v, .val v ∈ as → (e[v]?).isSome = true) → (as.map (reOp σ)).map (Ir.opnd F T e') = as.map (Ir.opnd F T e)
  | [], _ => rfl
  | a :: as, k => by
    simp only [List.map_cons]
    rw [h.opnd fun v e => k v (by simp [e]), h.opnds fun v hv => k v (by simp [hv])]

theorem Envs.insert (h : Envs F T σ e e') (inj : Inj σ) {r r' : Vid} (k : σ r = .val r') (x : Val) : Envs F T σ (e.insert r x) (e'.insert r' x) := by
  intro u y hu
  rw [Std.TreeMap.getElem?_insert] at hu
  split at hu
  · rename_i c
    cases Nat.compare_eq_eq.mp c
    cases hu
    rw [k, opnd_val, Std.TreeMap.getElem?_insert]; simp
  · rename_i c
    have := h u y hu
    cases hs : σ u with
    | val v =>
      rw [hs, opnd_val] at this
      rw [opnd_val, Std.TreeMap.getElem?_insert, ite_eq_right]
      · exact this
      · intro c'
        cases Nat.compare_eq_eq.mp c'
        exact c (Nat.compare_eq_eq.mpr (inj _ _ _ k hs))
    | _ => rw [hs] at this; exact this

theorem Envs.alone (h : Envs F T σ e e') {r : Vid} {x : Val} (k : Ir.opnd F T e' (σ r) = x) : Envs F T σ (e.insert r x) e' := by
  intro u y hu
  rw [Std.TreeMap.getElem?_insert] at hu
  split at hu
  · rename_i c
    cases Nat.compare_eq_eq.mp c
    cases hu
    exact k
  · exact h u y hu

theorem Envs.set (h : Envs F T σ e e') (inj : Inj σ) {d d' : Option Vid} (k : ResRel σ d d') (v : Option Val) : Envs F T σ (e.set d v) (e'.set d' v) := by
  cases k with
  | none => cases v <;> exact h
  | some k => cases v with
    | none => exact h
    | some x => exact h.insert inj k x

theorem Envs.give (h : Envs F T σ e e') (inj : Inj σ) {d d' : Dest} (k : Dests σ d d') (v : Option Val) : Envs F T σ (give e d v) (Ir.give e' d' v) := by
  cases k with
  | none => exact h
  | reg k => exact h.insert inj k _
  | status k => exact h.insert inj k _

theorem Envs.bind (inj : Inj σ) : ∀ {ps qs : List (Vid × Ty)} {vs : List Val} {e e' : Env}, reParams σ ps qs = true → Envs F T σ e e' → Envs F T σ (bind ps vs e) (Ir.bind qs vs e')
  | [], [], _, _, _, _, h => h
  | _ :: _, _ :: _, [], _, _, _, h => h
  | p :: ps, q :: qs, v :: vs, e, e', k, h => by
    simp only [reParams, Bool.and_eq_true, beq_iff_eq] at k
    exact Envs.bind (vs := vs) inj k.2 (h.insert inj k.1 v)
  | [], _ :: _, _, _, _, k, _ => by cases k
  | _ :: _, [], _, _, _, k, _ => by cases k

theorem Envs.empty : Envs F T σ ∅ e' := fun v x h => by rw [Std.TreeMap.getElem?_emptyc] at h; cases h

theorem Dests.of {d d' : Option Vid} (k : ResRel σ d d') (st : Bool) : Dests σ (dest d st) (dest d' st) := by
  cases k with
  | none => exact .none
  | some k => cases st
              · exact .reg k
              · exact .status k

end

structure Peers (A B : Module) (σ : FnId → Sub) : Prop where
  tab : A.tab = B.tab
  head : ∀ q, A.head? q = B.head? q
  body : ∀ q, (A.body? q).isSome = (B.body? q).isSome
  inj : ∀ q, (A.body? q).isSome = true → Inj (σ q)
  block : ∀ q k a, A.block? q k = some a → ∃ b, B.block? q k = some b ∧ reParams (σ q) a.params b.params = true ∧ b.term = reTerm (σ q) a.term ∧
    (k = 0 → slotLays A.tab.types a = slotLays A.tab.types b)

structure Same (F : Fixed) (T : Tables) (σ : Sub) (f g : Frame) : Prop where
  fn : f.fn = g.fn
  blk : f.blk = g.blk
  env : Envs F T σ f.env g.env
  slots : f.slots = g.slots

variable {F : Fixed} {T : Tables} {σ : Sub}

theorem Same.after {f g : Frame} (h : Same F T σ f g) (inj : Inj σ) {d d' : Option Vid} (k : ResRel σ d d') (v : Option Val) : Same F T σ (f.after d v) (g.after d' v) :=
  ⟨h.fn, h.blk, h.env.set inj k v, h.slots⟩

theorem Same.gave {f g : Frame} (h : Same F T σ f g) (inj : Inj σ) {d d' : Dest} (k : Dests σ d d') (v : Option Val) : Same F T σ (f.gave d v) (g.gave d' v) :=
  ⟨h.fn, h.blk, h.env.give inj k v, h.slots⟩

inductive Calls (F : Fixed) (T : Tables) (i : Inst) (q : FnId) : Prop
  | named : i.op = .call q → Calls F T i q
  | init : i.op = .cpuInit → T.init = some q → Calls F T i q
  | other : (i.op = .callInd ∨ i.op = .callOnStack) → ((∃ a, F.fnAt a = some q) ∨ T.main = some q) → Calls F T i q

inductive Mate (A B : Module) (F : Fixed) (σ : FnId → Sub) (R : Mem → Mem → Prop) (E : End → End → Prop) (i j : Inst) (f : Frame) (fs : List Frame) (g : Frame) (gs : List Frame) : Out → Out → Prop
  | go {v : Option Val} {n m : Mem} : (∀ q, i.op ≠ .call q) → R n m → Mate A B F σ R E i j f fs g gs (.next ⟨f.after i.res v :: fs, n⟩) (.next ⟨g.after j.res v :: gs, m⟩)
  | call {q : FnId} {e e' : Env} {st : Bool} {rs : List Region} {n m : Mem} {a b : Block} : Calls F A.tab i q → (A.body? q).isSome = true →
      A.block? q 0 = some a → B.block? q 0 = some b → Envs F A.tab (σ q) e e' → R n m →
      Mate A B F σ R E i j f fs g gs (.next ⟨⟨q, 0, 0, e, rs, dest i.res st⟩ :: f.after none none :: fs, n⟩)
        (.next ⟨⟨q, 0, 0, e', rs, dest j.res st⟩ :: g.after none none :: gs, m⟩)
  | sys {o : Sys} {as : List Val} : i.op = .sys o → Mate A B F σ R E i j f fs g gs (.ask (.sys o) as fun r m' => ⟨f.after i.res (answer A.tab.types i.ty r) :: fs, m'⟩)
      (.ask (.sys o) as fun r m' => ⟨g.after j.res (answer A.tab.types i.ty r) :: gs, m'⟩)
  | extern {q : FnId} {as : List Val} : Calls F A.tab i q → (A.body? q).isSome = false →
      Mate A B F σ R E i j f fs g gs (.ask (.extern q) as fun r m' => ⟨f.after i.res (answer A.tab.types i.ty r) :: fs, m'⟩)
      (.ask (.extern q) as fun r m' => ⟨g.after j.res (answer A.tab.types i.ty r) :: gs, m'⟩)
  | fin {e e' : End} : E e e' → Mate A B F σ R E i j f fs g gs (.fin e) (.fin e')
  | bad {x : Wrong} {o : Out} : Mate A B F σ R E i j f fs g gs (.fin (.wrong x)) o

theorem act_silent {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {i : Inst} {vs : List Val} (h1 : ∀ q, i.op ≠ .call q) (h2 : i.op ≠ .callInd) (h3 : i.op ≠ .callOnStack)
    (h4 : i.op ≠ .cpuInit) (h5 : ∀ s, i.op ≠ .sys s) : (∀ q as st, act F T m fill i.op i.ty i.tys vs ≠ .call q as st) ∧ ∀ o as, act F T m fill i.op i.ty i.tys vs ≠ .ask o as := by
  have lanes : ∀ (op : Op) (ty : Ty) (ks : List Key) a, F.lanes T.types op ty ks vs m = a → (∀ q as st, a ≠ .call q as st) ∧ ∀ o as, a ≠ .ask o as := by
    rintro op ty ks a rfl
    unfold Fixed.lanes
    dsimp only
    split <;> simp
  generalize ha : act F T m fill i.op i.ty i.tys vs = a
  unfold act at ha
  dsimp only at ha
  split at ha
  · exact lanes _ _ _ _ ha
  · clear lanes
    subst ha
    cases e : i.op
    case call q => exact absurd e (h1 q)
    case callInd => exact absurd e h2
    case callOnStack => exact absurd e h3
    case cpuInit => exact absurd e h4
    case sys s => exact absurd e (h5 s)
    case load => dsimp only; unfold loadAt; split <;> simp
    case store => dsimp only; unfold storeAt; split <;> simp
    case storeStream => dsimp only; unfold storeAt; split <;> simp
    case vecMem o =>
      dsimp only
      unfold vecMem
      split
      · simp
      · split
        · unfold runLoad; split <;> simp
        · unfold runStore; split <;> simp
    case threadBlock =>
      dsimp only
      split
      · unfold loadAt; split <;> simp
      · simp
    all_goals
      dsimp only
      repeat' split
      all_goals simp

theorem act_calls {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {i : Inst} {vs : List Val} {q : FnId} {as : List Val} {st : Bool}
    (h : act F T m fill i.op i.ty i.tys vs = .call q as st) : Calls F T i q := by
  by_cases h2 : i.op = .callInd
  · have e := h2
    rw [h2] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · split at h
      · split at h
        · rename_i t; cases h; exact .other (.inl e) (.inl ⟨_, t⟩)
        · cases h
      · cases h
  by_cases h3 : i.op = .callOnStack
  · have e := h3
    rw [h3] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · split at h
      · split at h
        · rename_i t; cases h; exact .other (.inr e) (.inr t)
        · cases h
      · split at h
        · rename_i t; cases h; exact .other (.inr e) (.inl ⟨_, t⟩)
        · cases h
  by_cases h4 : i.op = .cpuInit
  · have e := h4
    rw [h4] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · split at h
      · rename_i t; cases h; exact .init e t
      · cases h
  by_cases h5 : ∃ s, i.op = .sys s
  · obtain ⟨s, h5⟩ := h5
    rw [h5] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · cases h
  by_cases h1 : ∃ q, i.op = .call q
  · obtain ⟨p, h1⟩ := h1
    have e := h1
    rw [h1] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · cases h; exact .named e
  exact absurd h ((act_silent (fun q e => h1 ⟨q, e⟩) h2 h3 h4 fun s e => h5 ⟨s, e⟩).1 _ _ _)

theorem act_asks {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {i : Inst} {vs : List Val} {o : Ask} {as : List Val}
    (h : act F T m fill i.op i.ty i.tys vs = .ask o as) : ∃ s, o = .sys s ∧ i.op = .sys s := by
  by_cases h5 : ∃ s, i.op = .sys s
  · obtain ⟨s, e⟩ := h5
    rw [e] at h; unfold act at h; dsimp only at h; split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · cases h; exact ⟨s, rfl, e⟩
  have loose : ∀ o', (o' = .callInd ∨ o' = .callOnStack ∨ o' = .cpuInit ∨ ∃ q, o' = .call q) → i.op = o' → False := by
    rintro o' ho e
    rw [e] at h
    unfold act at h
    dsimp only at h
    split at h
    · unfold Fixed.lanes at h; dsimp only at h; split at h <;> cases h
    · rcases ho with rfl | rfl | rfl | ⟨q, rfl⟩
      all_goals
        dsimp only at h
        repeat' split at h
        all_goals cases h
  exact absurd h ((act_silent (fun q e => loose _ (.inr (.inr (.inr ⟨q, rfl⟩))) e) (fun e => loose _ (.inl rfl) e) (fun e => loose _ (.inr (.inl rfl)) e)
    (fun e => loose _ (.inr (.inr (.inl rfl))) e) fun s e => h5 ⟨s, e⟩).2 _ _)

theorem act_named {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {i : Inst} {vs : List Val} {q : FnId} {v : Option Val} {m' : Mem}
    (e : i.op = .call q) : act F T m fill i.op i.ty i.tys vs ≠ .val v m' := by
  intro h
  rw [e] at h; unfold act at h; dsimp only at h; split at h
  · rename_i hp; simp [Types.param, Op.lanewise, Op.scalar] at hp
  · cases h

theorem fn_body {M : Module} {q : FnId} {g : Fn} (h : M.fn? q = some g) : M.body? q = g.body := by simp only [Module.body?, h, Option.bind_some]
theorem fn_head {M : Module} {q : FnId} {g : Fn} (h : M.fn? q = some g) : M.head? q = some g.head := by simp only [Module.head?, h, Option.map_some]

theorem Peers.fn {σ : FnId → Sub} (P : Peers A B σ) {q : FnId} : (A.fn? q = none ∧ B.fn? q = none) ∨ ∃ x y, A.fn? q = some x ∧ B.fn? q = some y ∧ x.head = y.head ∧
    x.body.isSome = y.body.isSome := by
  have h := P.head q
  have k := P.body q
  cases ha : A.fn? q with
  | none =>
    cases hb : B.fn? q with
    | none => exact .inl ⟨rfl, rfl⟩
    | some y => simp [Module.head?, ha, hb] at h
  | some x =>
    cases hb : B.fn? q with
    | none => simp [Module.head?, ha, hb] at h
    | some y =>
      rw [fn_head ha, fn_head hb] at h
      rw [fn_body ha, fn_body hb] at k
      exact .inr ⟨x, y, rfl, rfl, Option.some.inj h, k⟩

theorem inst_mate {σ : FnId → Sub} (P : Peers A B σ) {F : Fixed} {n m : Mem} (h : n.Less m) {c : Choice} {i j : Inst} {f g : Frame} {fs gs : List Frame}
    (same : Same F A.tab (σ f.fn) f g) (re : ReInst (σ f.fn) i j) (uses : ∀ v, .val v ∈ i.args → (f.env[v]?).isSome = true)
    (pos : i.op = .slot → f.pos = g.pos) {o : Out} (hB : stepInst F B c g gs m j = o) (no : o ≠ .noChoice) :
    ∃ c', Mate A B F σ Mem.Less End.Less i j f fs g gs (stepInst F A c' f fs n i) o := by
  subst hB
  have args : j.args.map (opnd F A.tab g.env) = i.args.map (opnd F A.tab f.env) := by rw [re.args]; exact same.env.opnds uses
  by_cases hs : i.op = .slot
  · refine ⟨c, ?_⟩
    unfold stepInst
    rw [ite_eq_left hs, ite_eq_left (re.op ▸ hs), same.slots, pos hs]
    split
    · exact .go (by rw [hs]; intro q e; cases e) h
    · exact .bad
  unfold stepInst at no ⊢
  rw [ite_eq_right (re.op ▸ hs)] at no ⊢
  rw [← P.tab, args, ← re.op, ← re.ty, ← re.tys] at no ⊢
  obtain ⟨fill', hl⟩ := act_less F A.tab h c.fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env))
  refine ⟨{ c with fill := fill' }, ?_⟩
  rw [ite_eq_right hs]
  dsimp only
  generalize ha : act F A.tab n fill' i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = a at hl
  generalize hb : act F A.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = b at hl no
  cases hl with
  | val hl => exact .go (fun q e => act_named e ha) hl
  | wrong x a => exact .bad
  | same _ hv =>
    cases a with
    | val v m' => exact absurd rfl (hv v m')
    | wrong x => exact .bad
    | trap k => exact .fin ⟨rfl, re.site, h⟩
    | ask o as =>
      obtain ⟨s, rfl, hs⟩ := act_asks ha
      unfold stepAct
      dsimp only
      rw [← P.tab, ← re.ty]
      exact .sys hs
    | call q as st =>
      have hc := act_calls ha
      unfold stepAct at no ⊢
      dsimp only at no ⊢
      by_cases ho : c.overflow = true
      · simp only [ho, ite_true]; exact .fin ⟨rfl, rfl, h⟩
      rw [ite_eq_right ho] at no
      rw [ite_eq_right ho, ite_eq_right ho]
      rcases P.fn (q := q) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hd, hbd⟩
      · simp only [h1, h2]; exact .bad
      · simp only [h1, h2] at no ⊢
        have hbA := fn_body h1
        cases hx : x.body with
        | none =>
          rw [hx] at hbd
          cases hy : y.body with
          | some _ => rw [hy] at hbd; cases hbd
          | none => dsimp only; rw [← P.tab, ← re.ty]; exact .extern hc (by rw [hbA, hx]; rfl)
        | some bs =>
          rw [hx] at hbd
          cases hy : y.body with
          | none => rw [hy] at hbd; cases hbd
          | some cs =>
            rw [hy] at no
            dsimp only at no ⊢
            have hw : wants j st = wants i st := by unfold wants; rw [re.ty]
            rw [hw, ← hd, ← P.tab] at no
            rw [hw, ← hd, ← P.tab]
            split
            · rename_i hf
              rw [ite_eq_left hf] at no
              cases he : enter B c q as (dest j.res st) m with
              | noRoom => rw [he] at no; exact absurd rfl no
              | bad =>
                have hbad := enter_bad.mp he
                have : enter A { c with fill := fill' } q as (dest i.res st) n = .bad := by
                  refine enter_bad.mpr fun ⟨a, h3, h4⟩ => ?_
                  obtain ⟨b, h5, h6, _⟩ := P.block q 0 a h3
                  exact hbad ⟨b, h5, reParams_length h6 ▸ h4⟩
                rw [this]; exact .bad
              | go fr m' =>
                obtain ⟨b, h3, h4, h5, h6, h7⟩ := enter_go he
                cases hA : A.block? q 0 with
                | none =>
                  have : enter A { c with fill := fill' } q as (dest i.res st) n = .bad := enter_bad.mpr fun ⟨a, h8, _⟩ => by rw [hA] at h8; cases h8
                  rw [this]; exact .bad
                | some a =>
                  obtain ⟨b', h8, h9, _, h10⟩ := P.block q 0 a hA
                  rw [h3] at h8; cases h8
                  have := enter_of (M := A) (c := { c with fill := fill' }) (as := as) (dest i.res st) (m := n) hA ((reParams_length h9).symm ▸ h4)
                    (rs := fr.slots) (place_sub (by rw [h10 rfl, P.tab]; exact h5) h.2.1)
                  rw [this, h7, h6]
                  exact .call hc (by rw [hbA, hx]; rfl) hA h3 (Envs.bind (P.inj q (by rw [hbA, hx]; rfl)) h9 .empty) (Mem.open_same h _)
            · exact .bad

def goals : Term → List Target
  | .br t => [t]
  | .cbr _ t f => [t, f]
  | .switch _ cs d => cs.map (·.2) ++ [d]
  | _ => []

inductive MateT (A B : Module) (F : Fixed) (σ : FnId → Sub) (R : Mem → Mem → Prop) (E : End → End → Prop) (e : Term) (f : Frame) (g : Frame) : List Frame → List Frame → Out → Out → Prop
  | jump {fs gs : List Frame} {t : Target} {a b : Block} {env env' : Env} {n m : Mem} : t ∈ goals e → A.block? f.fn t.blk = some a → B.block? f.fn t.blk = some b →
      Envs F A.tab (σ f.fn) env env' → R n m →
      MateT A B F σ R E e f g fs gs (.next ⟨{ f with blk := t.blk, pos := 0, env := env } :: fs, n⟩) (.next ⟨{ g with blk := t.blk, pos := 0, env := env' } :: gs, m⟩)
  | ret {f1 g1 : Frame} {fs gs : List Frame} {v : Option Val} {n m : Mem} {o : Option Opnd} : e = .ret o → R n m →
      MateT A B F σ R E e f g (f1 :: fs) (g1 :: gs) (.next ⟨f1.gave f.dest v :: fs, n⟩) (.next ⟨g1.gave g.dest v :: gs, m⟩)
  | bad {fs gs : List Frame} {x : Wrong} {o : Out} : MateT A B F σ R E e f g fs gs (.fin (.wrong x)) o
  | fin {fs gs : List Frame} {x y : End} : E x y → MateT A B F σ R E e f g fs gs (.fin x) (.fin y)

theorem block_body {M : Module} {q : FnId} {k : Bid} {a : Block} (h : M.block? q k = some a) : (M.body? q).isSome = true := by
  unfold Module.block? at h
  obtain ⟨x, h1, _⟩ := Option.bind_eq_some_iff.mp h
  rw [h1]; rfl

theorem jump_mate {σ : FnId → Sub} (P : Peers A B σ) {F : Fixed} {n m : Mem} (h : n.Less m) {f g : Frame} {fs gs : List Frame} (same : Same F A.tab (σ f.fn) f g) {e : Term} {t : Target}
    (uses : ∀ v, .val v ∈ t.args → (f.env[v]?).isSome = true) (ht : t ∈ goals e) :
    MateT A B F σ Mem.Less End.Less e f g fs gs (jump F A f fs n t) (jump F B g gs m (reTarget (σ f.fn) t)) := by
  unfold jump
  cases hA : A.block? f.fn t.blk with
  | none => exact .bad
  | some a =>
    obtain ⟨b, h1, h2, _⟩ := P.block f.fn t.blk a hA
    have h1' : B.block? g.fn (reTarget (σ f.fn) t).blk = some b := same.fn ▸ h1
    rw [h1', ← P.tab]
    dsimp only [reTarget]
    rw [same.env.opnds uses]
    exact .jump ht hA h1 (Envs.bind (P.inj _ (block_body hA)) h2 same.env) h

theorem term_mate {σ : FnId → Sub} (P : Peers A B σ) {F : Fixed} {n m : Mem} (h : n.Less m) {f g : Frame} {fs gs : List Frame} (same : Same F A.tab (σ f.fn) f g) (e : Term)
    (uses : ∀ v ∈ e.uses, (f.env[v]?).isSome = true) (len : fs = [] ↔ gs = []) :
    MateT A B F σ Mem.Less End.Less e f g fs gs (stepTerm F A f fs n e) (stepTerm F B g gs m (reTerm (σ f.fn) e)) := by
  have target : ∀ (t : Target), (∀ v ∈ t.uses, v ∈ e.uses) → ∀ v, .val v ∈ t.args → (f.env[v]?).isSome = true := fun t k v hv =>
    uses v (k v (List.mem_flatMap.mpr ⟨_, hv, by simp [Opnd.uses]⟩))
  have one : ∀ {a : Opnd}, (∀ v ∈ a.uses, v ∈ e.uses) → opnd F A.tab g.env (reOp (σ f.fn) a) = opnd F A.tab f.env a := fun k =>
    same.env.opnd fun v hv => uses v (k v (by simp [hv, Opnd.uses]))
  cases e with
  | br t => exact jump_mate P h same (target t fun v hv => hv) (by simp [goals])
  | cbr c t u =>
    unfold stepTerm reTerm
    dsimp only
    rw [← P.tab, one fun v hv => by simp [Term.uses, hv]]
    split
    · exact jump_mate P h same (target t fun v hv => by simp [Term.uses, hv]) (by simp [goals])
    · exact jump_mate P h same (target u fun v hv => by simp [Term.uses, hv]) (by simp [goals])
  | switch c cs d =>
    unfold stepTerm reTerm
    dsimp only
    rw [← P.tab, one fun v hv => by simp [Term.uses, hv], List.find?_map]
    have : ((fun x : Int × Target => x.1 == (opnd F A.tab f.env c).toInt) ∘ fun p : Int × Target => (p.1, reTarget (σ f.fn) p.2)) =
        fun x => x.1 == (opnd F A.tab f.env c).toInt := rfl
    rw [this]
    cases hf : cs.find? fun x => x.1 == (opnd F A.tab f.env c).toInt with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      exact jump_mate P h same (target d fun v hv => by simp [Term.uses, hv]) (by simp [goals])
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      have hm := List.mem_of_find?_eq_some hf
      refine jump_mate P h same (target p.2 fun v hv => ?_) ?_
      · simp only [Term.uses, List.mem_append, List.mem_flatMap]
        exact .inl (.inr ⟨p, hm, hv⟩)
      · simp only [goals]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hm, rfl⟩)
  | ret o =>
    unfold stepTerm reTerm
    dsimp only
    have hv : (o.map (reOp (σ f.fn))).map (opnd F A.tab g.env) = o.map (opnd F A.tab f.env) := by
      cases o with
      | none => rfl
      | some a => simp only [Option.map_some]; rw [one fun v hv => by simpa [Term.uses] using hv]
    rw [← P.tab, hv, ← same.slots]
    have hc : (n.close f.slots).Less (m.close f.slots) := by
      refine ⟨fun a b hb => ?_, fun r hr => ?_, h.2.2⟩
      · rw [Mem.close_byte] at hb ⊢
        split at hb
        · cases hb
        · rename_i no; rw [ite_eq_right no]; exact h.1 a b hb
      · obtain ⟨h1, h2⟩ := Mem.close_live.mp hr
        exact Mem.close_live.mpr ⟨h.2.1 r h1, h2⟩
    cases fs with
    | nil => rw [len.mp rfl]; exact .fin ⟨rfl, hc⟩
    | cons f1 fs =>
      cases gs with
      | nil => exact absurd (len.mpr rfl) (by simp)
      | cons g1 gs => exact .ret rfl hc
  | unreachable => exact .bad

end Ir.Opt.Word

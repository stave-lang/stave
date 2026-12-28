import IrMem.SlotAct
import IrMem.SlotLay
set_option autoImplicit false

namespace Ir.Opt.Slot

structure Plan where
  spot : Vid → Option (Nat × Nat)
  ren : Vid → Vid
  ok : Vid → Bool

namespace Plan

def hits (P : Plan) : Opnd → Bool | .val v => (P.spot v).isSome | _ => false

def gone (P : Plan) (i : Inst) : Bool :=
  (i.op == .store && i.args.head?.any P.hits) || i.res.any fun v => (P.spot v).isSome

def opnd (P : Plan) : Opnd → Opnd | .val v => .val (P.ren v) | o => o
def good (P : Plan) : Opnd → Bool | .val v => P.ok v | _ => true
def inst (P : Plan) (i : Inst) : Inst := { i with res := i.res.map P.ren, args := i.args.map P.opnd }
def target (P : Plan) (t : Target) : Target := { t with args := t.args.map P.opnd }

def term (P : Plan) : Term → Term
  | .br t => .br (P.target t)
  | .cbr c t f => .cbr (P.opnd c) (P.target t) (P.target f)
  | .switch c cs d => .switch (P.opnd c) (cs.map fun x => (x.1, P.target x.2)) (P.target d)
  | .ret o => .ret (o.map P.opnd)
  | .unreachable => .unreachable

def stays (P : Plan) (l : List Inst) : List Inst := l.filter (!P.gone ·)

def cut (P : Plan) (b : Block) : Block :=
  ⟨b.params.map fun p => (P.ren p.1, p.2), ((P.stays b.insts.toList).map P.inst).toArray, P.term b.term⟩

def mask (P : Plan) (b : Block) : List Bool := (b.insts.toList.takeWhile (·.op == .slot)).map (!P.gone ·)

structure Sane (P : Plan) : Prop where
  inj : ∀ v w, P.ok v = true → P.ok w = true → P.ren v = P.ren w → v = w
  clear : ∀ v, P.ok v = true → P.spot v = none

def idle : Plan := ⟨fun _ => none, id, fun _ => true⟩

end Plan

def lead (i : Inst) : Ty := (i.tys.getD 0 none).getD 0

inductive Dies (P : Plan) (T : Types) (ls : List Lay) (ms : List Bool) (p : Nat) (i : Inst) : Prop
  | slot {r} : i.op = .slot → i.res = some r → P.spot r = some (p, 0) → Dies P T ls ms p i
  | store {a x k off l} : i.op = .store → i.args = [.val a, x] → P.spot a = some (k, off) → ls[k]? = some l → ms[k]? = some false →
      off + (T.lay (T.pointee (lead i))).size ≤ l.size → Dies P T ls ms p i
  | field {a r k off j} : i.op = .addrField j → i.args = [.val a] → i.res = some r → P.spot a = some (k, off) →
      P.spot r = some (k, off + T.offset (lead i) 0 j) → Dies P T ls ms p i
  | part {a r k off v j} : i.op = .addrEnumField v j → i.args = [.val a] → i.res = some r → P.spot a = some (k, off) →
      P.spot r = some (k, off + T.offset (lead i) v j) → Dies P T ls ms p i
  | same {a r k off} : i.op = .cast .exact → i.args = [.val a] → i.res = some r → P.spot a = some (k, off) → P.spot r = some (k, off) →
      (T.key (i.ty.getD 0)).isPtr = true → T.param (.cast .exact) (i.ty.getD 0) (T.keysOf i.tys) = false → Dies P T ls ms p i

structure Entered (A : Module) (P : Plan) (q : FnId) (b : Block) : Prop where
  lays : slotLays A.tab.types (P.cut b) = pick (P.mask b) (slotLays A.tab.types b)
  size : ∀ l ∈ drop (P.mask b) (slotLays A.tab.types b), 1 ≤ l.align
  small : (need (P.mask b) (slotLays A.tab.types b) < most A ∧ need (P.mask b) (slotLays A.tab.types b) + 1 < 2 ^ 64) ∨ drop (P.mask b) (slotLays A.tab.types b) = []
  own : ∀ (k : Nat), (P.mask b)[k]? = some false → k ∈ privates A q ∧ ∀ (bs : Array Block) (s : Inst) (r : Vid), A.body? q = some bs →
    b.insts[k]? = some s → s.res = some r → ∀ v ∈ reach bs r, (P.spot v).isSome = true

structure Erased (A B : Module) (P : Plan) (q : FnId) : Prop where
  sane : P.Sane
  blocks : ∀ bi, B.block? q bi = (A.block? q bi).map P.cut
  entry : ∀ b, A.block? q 0 = some b → Entered A P q b
  params : ∀ bi b, A.block? q bi = some b → ∀ p ∈ b.params, P.ok p.1 = true
  dies : ∀ bi b, A.block? q bi = some b → ∀ (p : Nat) i, b.insts[p]? = some i → P.gone i = true →
    ∃ b0, A.block? q 0 = some b0 ∧ Dies P A.tab.types (slotLays A.tab.types b0) (P.mask b0) p i
  stays : ∀ bi b, A.block? q bi = some b → ∀ (p : Nat) i, b.insts[p]? = some i → P.gone i = false →
    (∀ o ∈ i.args, P.good o = true) ∧ (∀ r, i.res = some r → P.ok r = true) ∧
      (i.op = .slot → (∀ v, P.spot v = none) ∨ bi = 0 ∧ p < (P.mask b).length)
  term : ∀ bi b, A.block? q bi = some b → ∀ o ∈ b.term.opnds, P.good o = true

theorem Plan.Sane.bad {P : Plan} (s : P.Sane) {v : Vid} {x : Nat × Nat} (h : P.spot v = some x) : P.ok v = false := by
  cases e : P.ok v with
  | false => rfl
  | true => rw [s.clear v e] at h; cases h

section
variable {P : Plan} {e e' : Env} {rs : List Region}

def EnvRel (P : Plan) (e e' : Env) : Prop := ∀ v, P.ok v = true → e.val v = e'.val (P.ren v)

theorem EnvRel.insert (s : P.Sane) (h : EnvRel P e e') {r : Vid} (k : P.ok r = true) (x : Val) : EnvRel P (e.insert r x) (e'.insert (P.ren r) x) := by
  intro v hv
  rw [Env.val_insert, Env.val_insert]
  by_cases c : r = v
  · subst c; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right c, ite_eq_right fun z => c (s.inj r v k hv z)]; exact h v hv

theorem EnvRel.skip (h : EnvRel P e e') {r : Vid} (k : P.ok r = false) (x : Val) : EnvRel P (e.insert r x) e' := by
  intro v hv
  rw [Env.val_insert, ite_eq_right fun c => by rw [c, hv] at k; cases k]
  exact h v hv

theorem EnvRel.bind (s : P.Sane) : ∀ {ps : List (Vid × Ty)} {vs : List Val} {e e' : Env}, EnvRel P e e' → (∀ p ∈ ps, P.ok p.1 = true) →
    EnvRel P (Ir.bind ps vs e) (Ir.bind (ps.map fun p => (P.ren p.1, p.2)) vs e')
  | [], _, _, _, h, _ => by simpa [Ir.bind] using h
  | _ :: _, [], _, _, h, _ => by simpa [Ir.bind] using h
  | p :: ps, v :: vs, _, _, h, k => by
      have := EnvRel.bind s (ps := ps) (vs := vs) (h.insert s (k p (by simp)) v) fun q hq => k q (by simp [hq])
      simpa [Ir.bind] using this

theorem EnvRel.opnd (h : EnvRel P e e') {o : Opnd} (k : P.good o = true) (F : Fixed) (T : Tables) : Ir.opnd F T e o = Ir.opnd F T e' (P.opnd o) := by
  cases o <;> first | rfl | exact h _ k

theorem EnvRel.opnds (h : EnvRel P e e') {os : List Opnd} (k : ∀ o ∈ os, P.good o = true) (F : Fixed) (T : Tables) :
    (os.map P.opnd).map (Ir.opnd F T e') = os.map (Ir.opnd F T e) := by
  rw [List.map_map]
  exact List.map_congr_left fun o ho => (h.opnd (k o ho) F T).symm

theorem EnvRel.set (s : P.Sane) (h : EnvRel P e e') {r : Option Vid} (k : ∀ v, r = some v → P.ok v = true) (x : Option Val) :
    EnvRel P (e.set r x) (e'.set (r.map P.ren) x) := by
  cases r with
  | none => exact h
  | some r => cases x with
    | none => exact h
    | some x => exact h.insert s (k r rfl) x

def Spots (P : Plan) (e : Env) (rs : List Region) : Prop :=
  ∀ v k off x, P.spot v = some (k, off) → e[v]? = some x → ∃ r, rs[k]? = some r ∧ x = .addr (r.base + BitVec.ofNat 64 off)

theorem Spots.insert (h : Spots P e rs) {r : Vid} {x : Val}
    (k : ∀ j off, P.spot r = some (j, off) → ∃ q, rs[j]? = some q ∧ x = .addr (q.base + BitVec.ofNat 64 off)) : Spots P (e.insert r x) rs := by
  intro v j off y h1 h2
  rw [Env.get_insert] at h2
  split at h2
  · rename_i c; subst c; cases h2; exact k j off h1
  · exact h v j off y h1 h2

theorem Spots.plain (h : Spots P e rs) {r : Vid} {x : Val} (k : P.spot r = none) : Spots P (e.insert r x) rs :=
  h.insert fun _ _ z => by rw [k] at z; cases z

theorem Spots.bind : ∀ {ps : List (Vid × Ty)} {vs : List Val} {e : Env}, Spots P e rs → (∀ p ∈ ps, P.spot p.1 = none) → Spots P (Ir.bind ps vs e) rs
  | [], _, _, h, _ => by simpa [Ir.bind] using h
  | _ :: _, [], _, h, _ => by simpa [Ir.bind] using h
  | p :: ps, v :: vs, _, h, k => by
      have := Spots.bind (ps := ps) (vs := vs) (h.plain (x := v) (k p (by simp))) fun q hq => k q (by simp [hq])
      simpa [Ir.bind] using this

theorem Spots.set (h : Spots P e rs) {r : Option Vid} (k : ∀ v, r = some v → P.spot v = none) (x : Option Val) : Spots P (e.set r x) rs := by
  cases r with
  | none => exact h
  | some r => cases x with
    | none => exact h
    | some x => exact h.plain (k r rfl)

theorem Spots.empty : Spots P ∅ rs := fun v k off x _ h => by simp at h

end

theorem stays_at {P : Plan} {l : List Inst} {p : Nat} {i : Inst} (h : l[p]? = some i) (k : P.gone i = false) :
    (P.stays l)[(P.stays (l.take p)).length]? = some i := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.mp h
  have : l = l.take p ++ i :: l.drop (p + 1) := by rw [← e, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have s : P.stays l = P.stays (l.take p) ++ i :: P.stays (l.drop (p + 1)) := by
    conv => lhs; rw [this]
    simp only [Plan.stays, List.filter_append, List.filter_cons, k, Bool.not_false, ite_true]
  rw [s, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem stays_next {P : Plan} {l : List Inst} {p : Nat} {i : Inst} (h : l[p]? = some i) :
    (P.stays (l.take (p + 1))).length = (P.stays (l.take p)).length + if P.gone i then 0 else 1 := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ, h]
  simp only [Plan.stays, List.filter_append, List.length_append, Option.toList_some, List.filter_cons, List.filter_nil]
  cases P.gone i <;> simp

structure Fr (A : Module) (P : Plan) (f g : Frame) : Prop where
  fn : g.fn = f.fn
  blk : g.blk = f.blk
  pos : ∃ b, A.block? f.fn f.blk = some b ∧ f.pos ≤ b.insts.size ∧ g.pos = (P.stays (b.insts.toList.take f.pos)).length
  env : EnvRel P f.env g.env
  spots : Spots P f.env f.slots
  slots : ∃ b, A.block? f.fn 0 = some b ∧ g.slots = pick (P.mask b) f.slots ∧ Placeds (slotLays A.tab.types b) f.slots

def shed (A : Module) (P : Plan) (q : FnId) (rs : List Region) : List Region :=
  match A.block? q 0 with | some b => drop (P.mask b) rs | none => []

theorem shed_of {A : Module} {P : Plan} {q : FnId} {b : Block} (h : A.block? q 0 = some b) (rs : List Region) : shed A P q rs = drop (P.mask b) rs := by
  unfold shed; rw [h]

theorem shed_mem {A : Module} {P : Plan} {q : FnId} {rs : List Region} {r : Region} (h : r ∈ shed A P q rs) : r ∈ rs := by
  unfold shed at h
  split at h
  · exact drop_mem h
  · cases h

theorem code_at {M : Module} {f : Frame} {b : Block} (h : M.block? f.fn f.blk = some b) :
    M.code f = some (match b.insts[f.pos]? with | some i => .inl i | none => .inr b.term) := by
  unfold Module.code; rw [h]; rfl

theorem code_inst {M : Module} {f : Frame} {i : Inst} (h : M.code f = some (.inl i)) :
    ∃ b, M.block? f.fn f.blk = some b ∧ b.insts[f.pos]? = some i := by
  unfold Module.code at h
  cases hb : M.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · rename_i e; cases h; exact ⟨b, rfl, e⟩
    · cases h

theorem code_term {M : Module} {f : Frame} {e : Term} (h : M.code f = some (.inr e)) :
    ∃ b, M.block? f.fn f.blk = some b ∧ b.insts[f.pos]? = none ∧ b.term = e := by
  unfold Module.code at h
  cases hb : M.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i e; cases h; exact ⟨b, rfl, e, rfl⟩

section
variable {A B : Module} {P : Plan} {f g : Frame}

theorem Fr.block (r : Fr A P f g) (E : Erased A B P f.fn) {b : Block} (h : A.block? f.fn f.blk = some b) : B.block? g.fn g.blk = some (P.cut b) := by
  rw [r.fn, r.blk, E.blocks, h]; rfl

theorem Fr.code_inl (r : Fr A P f g) (E : Erased A B P f.fn) {i : Inst} (h : A.code f = some (.inl i)) (k : P.gone i = false) :
    B.code g = some (.inl (P.inst i)) := by
  obtain ⟨b, h1, h2⟩ := code_inst h
  obtain ⟨b', h3, h4, h5⟩ := r.pos
  rw [h1] at h3; cases h3
  have : (P.cut b).insts[g.pos]? = some (P.inst i) := by
    show ((P.stays b.insts.toList).map P.inst).toArray[g.pos]? = _
    rw [List.getElem?_toArray, List.getElem?_map, h5, stays_at (by rw [Array.getElem?_toList]; exact h2) k]; rfl
  rw [code_at (r.block E h1), this]

theorem Fr.code_inr (r : Fr A P f g) (E : Erased A B P f.fn) {e : Term} (h : A.code f = some (.inr e)) : B.code g = some (.inr (P.term e)) := by
  obtain ⟨b, h1, h2, h3⟩ := code_term h
  obtain ⟨b', h4, h5, h6⟩ := r.pos
  rw [h1] at h4; cases h4
  have : (P.cut b).insts[g.pos]? = none := by
    show ((P.stays b.insts.toList).map P.inst).toArray[g.pos]? = _
    have h7 := Array.getElem?_eq_none_iff.mp h2
    rw [List.getElem?_toArray, List.getElem?_map, h6, List.take_of_length_le (by simpa using h7), List.getElem?_eq_none (Nat.le_refl _)]; rfl
  rw [code_at (r.block E h1), this, ← h3]
  rfl

theorem Fr.has_code (r : Fr A P f g) : ∃ x, A.code f = some x := by
  obtain ⟨b, h, _⟩ := r.pos
  exact ⟨_, code_at h⟩

theorem Fr.go (r : Fr A P f g) {i : Inst} (h : A.code f = some (.inl i)) {e e' : Env} (env : EnvRel P e e') (spots : Spots P e f.slots) {d d' : Dest} :
    Fr A P ⟨f.fn, f.blk, f.pos + 1, e, f.slots, d⟩ ⟨g.fn, g.blk, g.pos + if P.gone i then 0 else 1, e', g.slots, d'⟩ := by
  obtain ⟨b, h1, h2⟩ := code_inst h
  obtain ⟨b', h3, h4, h5⟩ := r.pos
  rw [h1] at h3; cases h3
  refine ⟨r.fn, r.blk, ⟨b, h1, (Array.getElem?_eq_some_iff.mp h2).1, ?_⟩, env, spots, r.slots⟩
  show g.pos + _ = _
  rw [h5, stays_next (by rw [Array.getElem?_toList]; exact h2)]

end

end Ir.Opt.Slot

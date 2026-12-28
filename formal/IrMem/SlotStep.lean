import IrMem.SlotPlan
import IrMem.SlotSim
set_option autoImplicit false

namespace Ir.Opt.Slot

theorem Env.val_get {e : Env} {v : Vid} {x : Val} (h : e[v]? = some x) : e.val v = x := by
  unfold Env.val
  rw [Std.TreeMap.getD_eq_getD_getElem?, h]
  rfl

section
variable {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}

theorem act_store : act F T m fill .store ty tys as =
    storeAt T.types m (as.getD 0 (.int 0)).word (T.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) := rfl

theorem act_field (j : Nat) : act F T m fill (.addrField j) ty tys as =
    .val (some (.addr ((as.getD 0 (.int 0)).word + BitVec.ofNat 64 (T.types.offset ((tys.getD 0 none).getD 0) 0 j)))) m := rfl

theorem act_part (v j : Nat) : act F T m fill (.addrEnumField v j) ty tys as =
    .val (some (.addr ((as.getD 0 (.int 0)).word + BitVec.ofNat 64 (T.types.offset ((tys.getD 0 none).getD 0) v j)))) m := rfl

theorem act_exact (h : T.types.param (.cast .exact) (ty.getD 0) (T.types.keysOf tys) = false) : act F T m fill (.cast .exact) ty tys as =
    .val (some (Cast.run T.types (ty.getD 0) .exact (as.getD 0 (.int 0)))) m := by
  show (if T.types.param (.cast .exact) (ty.getD 0) (T.types.keysOf tys) = true then _ else _) = _
  rw [h]
  rfl

theorem exact_addr {t : Ty} {w : Word} (h : (T.types.key t).isPtr = true) : Cast.run T.types t .exact (.addr w) = .addr w := by
  unfold Cast.run
  cases k : T.types.key t <;> rw [k] at h <;> first | (cases h; done) | rfl

end

theorem bound_at {A : Module} {f : Frame} {b : Block} {i : Inst} (hf : f.Fine A) (h1 : A.block? f.fn f.blk = some b) (h2 : b.insts[f.pos]? = some i)
    {v : Vid} (h : .val v ∈ i.args) : ∃ x, f.env[v]? = some x := by
  refine Option.isSome_iff_exists.mp (hf.bound b v h1 ?_)
  unfold Block.usesAt
  rw [h2]
  exact List.mem_flatMap.mpr ⟨_, h, by simp [Opnd.uses]⟩

section
variable {W : World} {A B : Module} {P : Plan} {f g : Frame} {i : Inst} {a : Region} {ps : List Region} {n m : Mem}

theorem gone_step (E : Erased A B P f.fn) (hf : f.Fine A) (r : Fr A P f g) (h : A.code f = some (.inl i)) (k : P.gone i = true) (shy : Shy ps a n m)
    (sub : ∀ r ∈ shed A P f.fn f.slots, r ∈ ps) (c : Choice) (fs : List Frame) :
    (∃ w, step W.toFixed A c ⟨f :: fs, n⟩ = .fin (.wrong w)) ∨
      ∃ e n', step W.toFixed A c ⟨f :: fs, n⟩ = .next ⟨⟨f.fn, f.blk, f.pos + 1, e, f.slots, f.dest⟩ :: fs, n'⟩ ∧ EnvRel P e g.env ∧
        Spots P e f.slots ∧ Shy ps a n' m ∧ n'.live = n.live := by
  obtain ⟨b, h1, h2⟩ := code_inst h
  obtain ⟨b0, h3, D⟩ := E.dies _ b h1 _ i h2 k
  have val : ∀ {v : Vid} {j off : Nat}, .val v ∈ i.args → P.spot v = some (j, off) →
      ∃ q, f.slots[j]? = some q ∧ f.env.val v = .addr (q.base + BitVec.ofNat 64 off) := by
    intro v j off h s
    obtain ⟨x, hx⟩ := bound_at hf h1 h2 h
    obtain ⟨q, h4, h5⟩ := r.spots v j off x s hx
    exact ⟨q, h4, (Env.val_get hx).trans h5⟩
  have put : ∀ {v : Vid} {j off : Nat} {q : Region}, i.res = some v → P.spot v = some (j, off) → f.slots[j]? = some q →
      ∀ {o : Out}, o = .next ⟨f.after i.res (some (.addr (q.base + BitVec.ofNat 64 off))) :: fs, n⟩ →
      (∃ w, o = .fin (.wrong w)) ∨ ∃ e n', o = .next ⟨⟨f.fn, f.blk, f.pos + 1, e, f.slots, f.dest⟩ :: fs, n'⟩ ∧ EnvRel P e g.env ∧
        Spots P e f.slots ∧ Shy ps a n' m ∧ n'.live = n.live := by
    intro v j off q hr s hq o ho
    refine .inr ⟨f.env.insert v (.addr (q.base + BitVec.ofNat 64 off)), n, ?_, r.env.skip (E.sane.bad s) _, r.spots.insert fun j' off' s' => ?_, shy, rfl⟩
    · rw [ho, hr]; rfl
    · rw [s] at s'; cases s'; exact ⟨q, hq, rfl⟩
  cases D with
  | slot o hr s =>
    rw [step_inst h]
    unfold stepInst
    rw [ite_eq_left o]
    cases hq : f.slots[f.pos]? with
    | none => exact .inl ⟨_, rfl⟩
    | some q => exact put hr s hq (by simp)
  | field o ha hr s s' =>
    obtain ⟨q, hq, e⟩ := val (by rw [ha]; simp) s
    refine put hr s' hq ?_
    rw [step_act h (by rw [o]; exact nofun), o, act_field, ha]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, Ir.opnd, e, Val.word, stepAct, lead, BitVec.add_assoc, BitVec.ofNat_add]
  | part o ha hr s s' =>
    obtain ⟨q, hq, e⟩ := val (by rw [ha]; simp) s
    refine put hr s' hq ?_
    rw [step_act h (by rw [o]; exact nofun), o, act_part, ha]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, Ir.opnd, e, Val.word, stepAct, lead, BitVec.add_assoc, BitVec.ofNat_add]
  | same o ha hr s s' hk hp =>
    obtain ⟨q, hq, e⟩ := val (by rw [ha]; simp) s
    refine put hr s' hq ?_
    rw [step_act h (by rw [o]; exact nofun), o, act_exact hp, ha]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, Ir.opnd, e, exact_addr hk, stepAct]
  | store o ha s hl hm fits =>
    rename_i v x j off l
    obtain ⟨q, hq, e⟩ := val (by rw [ha]; simp) s
    obtain ⟨b1, h4, _, pl⟩ := r.slots
    rw [h3] at h4; cases h4
    have pq := pl.get.2 j l q hl hq
    have mem : q ∈ ps := sub q (by rw [shed_of h3]; exact drop_of_get hm hq)
    have fitq := pq.fits
    rw [pq.size] at fitq
    have base : (q.base + BitVec.ofNat 64 off).toNat = q.base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have has : q.has (q.base + BitVec.ofNat 64 off) (A.tab.types.lay (A.tab.types.pointee (lead i))).size = true := by
      simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq, base, pq.size]
      omega
    have reach : n.reach (q.base + BitVec.ofNat 64 off) (A.tab.types.lay (A.tab.types.pointee (lead i))).size true = none := by
      unfold Mem.reach
      split
      · rfl
      · rw [ite_eq_left (List.any_eq_true.mpr ⟨q, shy.live q mem, by rw [has, pq.kind]; rfl⟩)]
    refine .inr ⟨f.env, n.write (q.base + BitVec.ofNat 64 off) (A.tab.types.store (A.tab.types.pointee (lead i)) (opnd W.toFixed A.tab f.env x)), ?_, r.env, r.spots,
      shy.hide fun u hu => ⟨q, mem, ?_⟩, Mem.write_live _ _ _⟩
    · rw [step_act h (by rw [o]; exact nofun), o, act_store, ha]
      show stepAct A c f fs n i (storeAt A.tab.types n (f.env.val v).word (A.tab.types.pointee (lead i)) (opnd W.toFixed A.tab f.env x)) = _
      rw [e]
      unfold storeAt
      rw [show (Val.addr (q.base + BitVec.ofNat 64 off)).word = q.base + BitVec.ofNat 64 off from rfl, reach]
      have same : ∀ z : Option Vid, f.env.set z none = f.env := fun z => by cases z <;> rfl
      show Out.next ⟨{ f with pos := f.pos + 1, env := f.env.set i.res none } :: fs, _⟩ = _
      rw [same]
    · rw [store_length] at hu
      exact Region.has_part (by rw [pq.size]; omega) has hu

end

end Ir.Opt.Slot

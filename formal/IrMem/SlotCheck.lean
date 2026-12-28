import IrMem.SlotAns
set_option autoImplicit false

namespace Ir.Opt.Slot

structure Guess where
  spot : Std.TreeMap Vid (Nat × Nat)
  fwd : Std.TreeMap Vid Vid
  back : Std.TreeMap Vid Vid

def Guess.plan (G : Guess) : Plan where
  spot v := G.spot[v]?
  ren v := (G.fwd[v]?).getD 0
  ok v := match G.spot[v]?, G.fwd[v]? with | none, some w => G.back[w]? == some v | _, _ => false

theorem Guess.sane (G : Guess) : G.plan.Sane where
  inj v w hv hw e := by
    simp only [Guess.plan] at hv hw e
    split at hv
    · rename_i x _ h1
      split at hw
      · rename_i y _ h2
        rw [h1, h2] at e
        simp only [Option.getD_some] at e
        subst e
        exact Option.some.inj ((eq_of_beq hv).symm.trans (eq_of_beq hw))
      · cases hw
    · cases hv
  clear v hv := by
    simp only [Guess.plan] at hv ⊢
    split at hv
    · assumption
    · cases hv

def readFrom (l : List Vid) (i : Inst) : Bool := i.op == .load && i.args.any (names · l)

def lostOf (T : Types) (bs : Array Block) (b : Block) (ks : List Nat) : List (Nat × Vid) :=
  ks.filterMap fun k => match b.insts[k]? with
    | some s => match s.res with
      | some r => let l := reach bs r
        if bs.any fun c => c.insts.any (readFrom l) then none
        else some (k, r)
      | none => none
    | none => none

def growSpot (T : Types) (i : Inst) (m : Std.TreeMap Vid (Nat × Nat)) : Std.TreeMap Vid (Nat × Nat) :=
  match i.args, i.res with
  | [.val a], some r => match m[a]? with
    | some (k, off) => match i.op with
      | .addrField j => m.insertIfNew r (k, off + T.offset (lead i) 0 j)
      | .addrEnumField v j => m.insertIfNew r (k, off + T.offset (lead i) v j)
      | .cast .exact => m.insertIfNew r (k, off)
      | _ => m
    | none => m
  | _, _ => m

def growAll (T : Types) (bs : Array Block) : Nat → Std.TreeMap Vid (Nat × Nat) → Std.TreeMap Vid (Nat × Nat)
  | 0, m => m
  | n + 1, m =>
    let w := bs.foldl (fun m b => b.insts.foldl (fun m i => growSpot T i m) m) m
    if w.size = m.size then m else growAll T bs n w

structure Walk where
  fwd : Std.TreeMap Vid Vid := ∅
  back : Std.TreeMap Vid Vid := ∅

def Walk.tie (w : Walk) (a b : Vid) : Walk := ⟨w.fwd.insert a b, w.back.insert b a⟩

def Walk.ties : Walk → List (Option Vid) → List (Option Vid) → Walk
  | w, some a :: as, some b :: bs => (w.tie a b).ties as bs
  | w, _ :: as, _ :: bs => w.ties as bs
  | w, _, _ => w

def tieBlocks (P : Plan) : Walk → List Block → List Block → Walk
  | w, b :: bs, c :: cs =>
    tieBlocks P ((w.ties (b.params.map fun p => some p.1) (c.params.map fun p => some p.1)).ties
      ((P.stays b.insts.toList).map (·.res)) (c.insts.toList.map (·.res))) bs cs
  | w, _, _ => w

def guess (T : Types) (bs ys : Array Block) (b : Block) (ks : List Nat) : Guess :=
  let spot := growAll T bs 8 ((lostOf T bs b ks).foldl (fun m p => m.insert p.2 (p.1, 0)) ∅)
  let w := tieBlocks ⟨fun v => spot[v]?, id, fun _ => true⟩ {} bs.toList ys.toList
  ⟨spot, w.fwd, w.back⟩

def dying (P : Plan) (T : Types) (ls : List Lay) (ms : List Bool) (p : Nat) (i : Inst) : Bool :=
  match i.op, i.args, i.res with
  | .slot, _, some r => P.spot r == some (p, 0)
  | .store, [.val a, _], _ => match P.spot a with
    | some (k, off) => match ls[k]? with
      | some l => ms[k]? == some false && decide (off + (T.lay (T.pointee (lead i))).size ≤ l.size)
      | none => false
    | none => false
  | .addrField j, [.val a], some r => match P.spot a with
    | some (k, off) => P.spot r == some (k, off + T.offset (lead i) 0 j)
    | none => false
  | .addrEnumField v j, [.val a], some r => match P.spot a with
    | some (k, off) => P.spot r == some (k, off + T.offset (lead i) v j)
    | none => false
  | .cast .exact, [.val a], some r => match P.spot a with
    | some (k, off) => P.spot r == some (k, off) && (T.key (i.ty.getD 0)).isPtr && !T.param (.cast .exact) (i.ty.getD 0) (T.keysOf i.tys)
    | none => false
  | _, _, _ => false

theorem dying_dies {P : Plan} {T : Types} {ls : List Lay} {ms : List Bool} {p : Nat} {i : Inst} (h : dying P T ls ms p i = true) :
    Dies P T ls ms p i := by
  unfold dying at h
  split at h
  · rename_i r o hr; exact .slot o hr (eq_of_beq h)
  · rename_i a x o ha
    split at h
    · rename_i k off s
      split at h
      · rename_i l hl
        rw [Bool.and_eq_true] at h
        exact .store o ha s hl (eq_of_beq h.1) (of_decide_eq_true h.2)
      · cases h
    · cases h
  · rename_i j a r o ha hr
    split at h
    · rename_i s; exact .field o ha hr s (eq_of_beq h)
    · cases h
  · rename_i v j a r o ha hr
    split at h
    · rename_i s; exact .part o ha hr s (eq_of_beq h)
    · cases h
  · rename_i a r o ha hr
    split at h
    · rename_i s
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact .same o ha hr s (eq_of_beq h.1.1) h.1.2 h.2
    · cases h
  · cases h

def lives (P : Plan) (ms : List Bool) (bi p : Nat) (i : Inst) : Bool :=
  i.args.all P.good && i.res.all P.ok && (i.op != .slot || bi == 0 && decide (p < ms.length))

def instsOk (P : Plan) (T : Types) (ls : List Lay) (ms : List Bool) (bi : Nat) (b : Block) : Bool :=
  (List.range b.insts.size).all fun p => match b.insts[p]? with
    | some i => if P.gone i then dying P T ls ms p i else lives P ms bi p i
    | none => true

def blockOk (P : Plan) (T : Types) (ls : List Lay) (ms : List Bool) (bi : Nat) (b : Block) : Bool :=
  b.params.all (fun p => P.ok p.1) && instsOk P T ls ms bi b && b.term.opnds.all P.good

def slotOk (P : Plan) (bs : Array Block) (b : Block) (ks : List Nat) (k : Nat) : Bool :=
  ks.contains k && (b.insts[k]?).all fun s => s.res.all fun r => (reach bs r).all fun v => (P.spot v).isSome

def frame (T : Types) (g : Option Fn) : Nat := match (g.bind (·.body)).bind (·[0]?) with | some b => wide (slotLays T b) | none => 0

def fitsRoom (A : Module) (ms : List Bool) (ls : List Lay) : Bool :=
  let n := need ms ls
  decide (n + 1 < 2 ^ 64) && (decide (n < wide ls) || A.fns.any fun g => decide (n < frame A.tab.types g))

def entryOk (A : Module) (P : Plan) (T : Types) (bs : Array Block) (b : Block) (ks : List Nat) : Bool :=
  let ls := slotLays T b
  let ms := P.mask b
  decide (slotLays T (P.cut b) = pick ms ls) && (drop ms ls).all (fun l => decide (1 ≤ l.align)) && fitsRoom A ms ls &&
    (List.range ms.length).all fun k => ms[k]? != some false || slotOk P bs b ks k

def bodyOk (A : Module) (P : Plan) (T : Types) (bs ys : Array Block) (b : Block) (ks : List Nat) : Bool :=
  let ls := slotLays T b
  let ms := P.mask b
  bs.size == ys.size && entryOk A P T bs b ks &&
    (List.range bs.size).all fun bi => match bs[bi]?, ys[bi]? with
      | some x, some y => blockOk P T ls ms bi x && decide (P.cut x = y)
      | _, _ => false

theorem fits_room {A : Module} {q : FnId} {b : Block} {ms : List Bool} (hb : A.block? q 0 = some b) (h : fitsRoom A ms (slotLays A.tab.types b) = true) :
    need ms (slotLays A.tab.types b) < most A ∧ need ms (slotLays A.tab.types b) + 1 < 2 ^ 64 := by
  simp only [fitsRoom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  replace h := h.2
  rcases h with h | h
  · exact Nat.lt_of_lt_of_le h (most_ge hb)
  · obtain ⟨k, hk, h⟩ := Array.any_eq_true.mp h
    have h := of_decide_eq_true h
    refine Nat.lt_of_lt_of_le h ?_
    unfold frame
    split
    · rename_i c hc
      refine most_ge (q := k) ?_
      rw [Module.block?, Module.body?, Module.fn?, Array.getElem?_eq_getElem hk]
      exact hc
    · exact Nat.zero_le _

theorem body_erased {A B : Module} {P : Plan} {q : FnId} {bs ys : Array Block} {b : Block} (sane : P.Sane) (ha : A.body? q = some bs) (hb : B.body? q = some ys)
    (h0 : bs[0]? = some b) (h : bodyOk A P A.tab.types bs ys b (privates A q) = true) : Erased A B P q := by
  simp only [bodyOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨size, ent⟩, all⟩ := h
  have blk : ∀ bi, A.block? q bi = bs[bi]? := fun bi => by simp only [Module.block?, ha, Option.bind_some]
  have blk' : ∀ bi, B.block? q bi = ys[bi]? := fun bi => by simp only [Module.block?, hb, Option.bind_some]
  have each : ∀ bi x, A.block? q bi = some x → blockOk P A.tab.types (slotLays A.tab.types b) (P.mask b) bi x = true ∧ ys[bi]? = some (P.cut x) := by
    intro bi x hx
    rw [blk] at hx
    have lt := (Array.getElem?_eq_some_iff.mp hx).1
    have := List.all_eq_true.mp all bi (List.mem_range.mpr lt)
    rw [hx] at this
    cases hy : ys[bi]? with
    | none => rw [hy] at this; cases this
    | some y =>
      rw [hy] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1, by rw [this.2]⟩
  have insts : ∀ bi x, A.block? q bi = some x → ∀ (p : Nat) i, x.insts[p]? = some i →
      (if P.gone i then dying P A.tab.types (slotLays A.tab.types b) (P.mask b) p i else lives P (P.mask b) bi p i) = true := by
    intro bi x hx p i hi
    have := (each bi x hx).1
    simp only [blockOk, Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.1.2 p (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).1)
    rwa [hi] at this
  have b00 : A.block? q 0 = some b := (blk 0).trans h0
  refine ⟨sane, fun bi => ?_, fun x hx => ?_, fun bi x hx p hp => ?_, fun bi x hx p i hi g => ?_, fun bi x hx p i hi g => ?_, fun bi x hx o ho => ?_⟩
  · rw [blk']
    cases hx : A.block? q bi with
    | some x => exact (each bi x hx).2
    | none =>
      rw [blk] at hx
      have := Array.getElem?_eq_none_iff.mp hx
      rw [Array.getElem?_eq_none (by omega)]; rfl
  · rw [b00] at hx; cases hx
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at ent
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := ent
    refine ⟨e1, fun l hl => ?_, .inl (fits_room b00 e3), fun k hk => ?_⟩
    · have := List.all_eq_true.mp e2 l hl
      simpa only [decide_eq_true_eq] using this
    · have := List.all_eq_true.mp e4 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1)
      rw [hk] at this
      simp only [bne_self_eq_false, Bool.false_or, slotOk, Bool.and_eq_true] at this
      refine ⟨List.contains_iff_mem.mp this.1, fun bs' s r h1 h2 h3 v hv => ?_⟩
      rw [ha] at h1; cases h1
      have t := this.2
      rw [h2] at t
      have t : s.res.all _ = true := t
      rw [h3] at t
      exact List.all_eq_true.mp t v hv
  · have := (each bi x hx).1
    simp only [blockOk, Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.1.1 p hp
  · have := insts bi x hx p i hi
    rw [g, ite_eq_left rfl] at this
    exact ⟨b, b00, dying_dies this⟩
  · have := insts bi x hx p i hi
    rw [g] at this
    simp only [Bool.false_eq_true, ite_false, lives, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨t1, t2⟩, t3⟩ := this
    refine ⟨fun o ho => List.all_eq_true.mp t1 o ho, fun r hr => by rw [hr] at t2; exact t2, fun o => .inr ?_⟩
    obtain ⟨u1, u2⟩ := t3.resolve_left fun no => no o
    subst u1
    rw [b00] at hx; cases hx
    exact ⟨rfl, u2⟩
  · have := (each bi x hx).1
    simp only [blockOk, Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.2 o ho

theorem idle_erased {A B : Module} {q : FnId} (h : A.body? q = B.body? q) : Erased A B Plan.idle q := by
  have hits : ∀ o, Plan.idle.hits o = false := fun o => by cases o <;> rfl
  have gone : ∀ i, Plan.idle.gone i = false := fun i => by
    simp only [Plan.gone, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨.inr ?_, by cases i.res <;> rfl⟩
    cases i.args.head? with
    | none => rfl
    | some x => exact hits x
  have opnd : Plan.idle.opnd = id := by funext o; cases o <;> rfl
  have good : ∀ o, Plan.idle.good o = true := fun o => by cases o <;> rfl
  have target : ∀ t, Plan.idle.target t = t := fun t => by simp [Plan.target, opnd]
  have term : ∀ t, Plan.idle.term t = t := fun t => by
    cases t with
    | br t => simp [Plan.term, target]
    | cbr c t f => simp [Plan.term, target, opnd]
    | switch c cs d => simp [Plan.term, target, opnd]
    | ret o => simp [Plan.term, opnd]
    | unreachable => rfl
  have inst : ∀ i, Plan.idle.inst i = i := fun i => by
    obtain ⟨r, o, t, as, ts, s⟩ := i
    simp only [Plan.inst, opnd, List.map_id, Inst.mk.injEq, and_true, true_and]
    cases r <;> rfl
  have stays : ∀ l, Plan.idle.stays l = l := fun l => List.filter_eq_self.mpr fun j _ => by rw [gone]; rfl
  have cut : ∀ b, Plan.idle.cut b = b := fun b => by
    obtain ⟨ps, is, t⟩ := b
    simp only [Plan.cut, stays, term, Block.mk.injEq, and_true]
    refine ⟨?_, ?_⟩
    · exact (List.map_congr_left fun p _ => rfl).trans (List.map_id ps)
    · rw [show Plan.idle.inst = id from funext inst, List.map_id]
  have all : ∀ b, ∀ x ∈ Plan.idle.mask b, x = true := fun b x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; rw [gone]; rfl
  refine ⟨⟨fun _ _ _ _ e => e, fun _ _ => rfl⟩, fun bi => ?_, fun b hb => ⟨?_, ?_, .inr (drop_none (all b)), fun k hk => ?_⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ i _ g => ?_,
    fun _ _ _ _ i _ _ => ⟨fun o _ => good o, fun _ _ => rfl, fun _ => .inl fun _ => rfl⟩, fun _ _ _ o _ => good o⟩
  · show (B.body? q).bind _ = Option.map _ ((A.body? q).bind _)
    rw [h, show Plan.idle.cut = id from funext cut, Option.map_id]; rfl
  · rw [cut, pick_all (mask_length _ b _) (all b)]
  · rw [drop_none (all b)]; simp
  · cases all b false (List.mem_of_getElem? hk)
  · rw [gone] at g; cases g

end Ir.Opt.Slot

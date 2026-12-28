import IrMem.SlotWalk
set_option autoImplicit false

namespace Ir.Opt.Slot

variable {Z : Starts} {W : World} {A B : Module} {Pl : Plans} {a : Region} {d : Nat}

theorem fold_ge {α : Type} (w : α → Nat) : ∀ (l : List α) (n : Nat), n ≤ l.foldl (fun n g => max n (w g)) n ∧ ∀ x ∈ l, w x ≤ l.foldl (fun n g => max n (w g)) n
  | [], n => ⟨Nat.le_refl _, by simp⟩
  | y :: l, n => by
    obtain ⟨h1, h2⟩ := fold_ge w l (max n (w y))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

theorem most_ge {M : Module} {q : FnId} {b : Block} (h : M.block? q 0 = some b) : wide (slotLays M.tab.types b) ≤ most M := by
  unfold most
  rw [← Array.foldl_toList]
  unfold Module.block? Module.body? at h
  cases hf : M.fn? q with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf] at h
    have mem : some g ∈ M.fns.toList := by
      unfold Module.fn? at hf
      cases hx : M.fns[q]? with
      | none => rw [hx] at hf; cases hf
      | some z => rw [hx] at hf; cases hf; exact List.mem_of_getElem? (i := q) (by rw [Array.getElem?_toList]; exact hx)
    have := (fold_ge (fun g : Option Fn => spread (match (g.bind (·.body)).bind (·[0]?) with | some b => slotLays M.tab.types b | none => [])) M.fns.toList 0).2 _ mem
    rw [show ((some g).bind (·.body)).bind (·[0]?) = some b from h, spread_wide] at this
    exact this

theorem mask_length (P : Plan) (b : Block) (T : Types) : (P.mask b).length = (slotLays T b).length := by
  simp only [Plan.mask, slotLays, List.length_map]

theorem nest (S : Setup Z W A B Pl a d) {q : FnId} {b : Block} (E : Entered A (Pl q) q b) (hb : A.block? q 0 = some b) {h : Nat} (hh : h ≤ d)
    (top : a.base.toNat + a.size ≤ 2 ^ 64) {qs : List Region} (pl : Placeds (pick ((Pl q).mask b) (slotLays A.tab.types b)) qs) :
    ∃ out, Placeds (slotLays A.tab.types b) out ∧ pick ((Pl q).mask b) out = qs ∧ (drop ((Pl q).mask b) out).Pairwise (fun x y => x.apart y = true) ∧
      ∀ r ∈ drop ((Pl q).mask b) out, Band a (most A) h r := by
  rcases E.small with ⟨small, small'⟩ | all
  case inr =>
    have k := drop_nil (mask_length (Pl q) b A.tab.types) all
    rw [pick_all (mask_length (Pl q) b A.tab.types) k] at pl
    refine ⟨qs, pl, pick_all ((mask_length (Pl q) b A.tab.types).trans pl.get.1) k, by rw [drop_none k]; exact .nil, by rw [drop_none k]; simp⟩
  have size := S.size
  have s1 : (h + 1) * most A ≤ (d + 1) * most A := Nat.mul_le_mul_right _ (by omega)
  have s2 : (h + 1) * most A = h * most A + most A := Nat.succ_mul _ _
  have L := lodge_spec (c := max 1 (a.base.toNat + h * most A)) (E := max 1 (a.base.toNat + h * most A) + need ((Pl q).mask b) (slotLays A.tab.types b)) (mask_length (Pl q) b A.tab.types) pl E.size
    (Nat.le_refl _) (by omega) (by omega)
  refine ⟨_, L.placed, L.kept, L.alone, fun r hr => ?_⟩
  obtain ⟨r1, r2, r4⟩ := L.room r hr
  exact ⟨by omega, by omega, r4⟩

theorem enter_core (S : Setup Z W A B Pl a d) {fs gs : List Frame} {n m n0 m0 : Mem} (stk : Stk A B Pl a fs gs) (shy : Shy (sheds A Pl fs) a n m)
    (ownA : Owns (slotsOf fs) n0 n) (ownB : Owns (slotsOf gs) m0 m) (hn : n.Ok) (hm : m.Ok) (low : fs.length ≤ d) {q : FnId} {bs : List Val}
    {c : Choice} {x y : Dest} {g : Frame} {m' : Mem} (E : Erased A B (Pl q) q) (hand : Handed Pl fs x y) (hg : enter B c q bs y m = .go g m') :
    ∃ ws f, (∀ fill, enter A ⟨false, ws, fill⟩ q bs x n = .go f (n.open f.slots)) ∧ Stk A B Pl a (f :: fs) (g :: gs) ∧
      Shy (sheds A Pl (f :: fs)) a (n.open f.slots) m' ∧ Owns (slotsOf (f :: fs)) n0 (n.open f.slots) ∧ Owns (slotsOf (g :: gs)) m0 m' := by
  obtain ⟨b', h1, h2, h3, h4, rfl⟩ := enter_go hg
  rw [E.blocks 0] at h1
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h1
  have En := E.entry b hb
  rw [← S.tab, En.lays] at h3
  obtain ⟨p1, p2, _⟩ := place_some h3
  generalize g.slots = qs at *
  subst h4
  obtain ⟨out, o1, o2, o3, o4⟩ := nest S En hb low (hm.fits a shy.room.live) p1
  have len : ((Pl q).mask b).length = out.length := (mask_length _ b A.tab.types).trans o1.get.1
  have inA : ∀ r ∈ drop ((Pl q).mask b) out, Inner r a := fun r hr => (o4 r hr).within low S.size
  have awayQ : ∀ r ∈ qs, r.apart a = true := fun r hr => p2.rest r hr a shy.room.live
  have free : Free out n.live := by
    refine ⟨merge len (by rw [o2]; exact p2.own) o3 fun r hr s hs => ?_, fun r hr s hs => ?_⟩
    · rw [o2] at hr
      exact apart_inner (awayQ r hr) (inA s hs)
    · by_cases old : s ∈ sheds A Pl fs
      · obtain ⟨k, k1, k2⟩ := stk.bands s old
        rcases either len hr with hr | hr
        · rw [o2] at hr
          exact (apart_inner (awayQ r hr) (k2.within (by omega) S.size)).1
        · exact (o4 r hr).far k2 k1
      · have s1 := shy.less.2.1 s (Mem.close_live.mpr ⟨hs, old⟩)
        rcases either len hr with hr | hr
        · rw [o2] at hr; exact p2.rest r hr s s1
        · have s2 : s.apart a = true := by
            rcases live_apart hm s1 shy.room.live (fun e => shy.out (e ▸ hs)) with e | e
            · exact e
            · rw [Region.apart_comm]; exact e
          exact (apart_inner s2 (inA r hr)).2
  have plc := place_of o1 free
  refine ⟨out.map (·.base), ⟨q, 0, 0, bind b.params bs ∅, out, x⟩, fun fill => enter_of (c := ⟨false, out.map (·.base), fill⟩) x hb (by simpa [Plan.cut] using h2) plc,
    ?_, ?_, ownA.push o1 free, ownB.push p1 p2⟩
  · refine .cons ⟨rfl, rfl, ⟨b, hb, Nat.zero_le _, rfl⟩, ?_, ?_, ⟨b, hb, o2.symm, o1⟩⟩ E (fun r hr => ?_) hand stk
    · exact EnvRel.bind E.sane (fun v _ => by simp [Env.val]) (E.params 0 b hb)
    · exact Spots.empty.bind fun p hp => E.sane.clear _ (E.params 0 b hb p hp)
    · dsimp only at hr
      rw [shed_of hb] at hr
      exact o4 r hr
  · have e : sheds A Pl (⟨q, 0, 0, bind b.params bs ∅, out, x⟩ :: fs) = drop ((Pl q).mask b) out ++ sheds A Pl fs := by
      rw [sheds_cons, shed_of hb]
    rw [e]
    refine ⟨⟨fun z v hz => ?_, fun r hr => ?_, shy.less.2.2⟩, fun p hp => ?_, ⟨List.mem_append_right _ shy.room.live, shy.room.heap, shy.room.size, shy.room.paged,
      shy.room.empty⟩, fun h => ?_⟩
    · rw [Mem.close_byte] at hz
      split at hz
      · cases hz
      · rename_i no
        refine shy.less.1 z v ?_
        rw [Mem.close_byte, ite_eq_right fun ⟨p, h1, h2⟩ => no ⟨p, List.mem_append_right _ h1, h2⟩]
        exact hz
    · obtain ⟨r1, r2⟩ := Mem.close_live.mp hr
      rw [List.mem_append, not_or] at r2
      rcases List.mem_append.mp r1 with r1 | r1
      · rcases either len r1 with k | k
        · rw [o2] at k; exact List.mem_append_left _ k
        · exact absurd k r2.1
      · exact List.mem_append_right _ (shy.less.2.1 r (Mem.close_live.mpr ⟨r1, r2.2⟩))
    · rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (drop_mem hp)
      · exact List.mem_append_right _ (shy.live p hp)
    · rcases List.mem_append.mp h with h | h
      · have := o1.slot a h
        rw [shy.room.heap] at this
        cases this
      · exact shy.out h

section
variable {f g : Frame} {fs gs : List Frame} {n m : Mem}

theorem Fr.stays (E : Erased A B (Pl f.fn) f.fn) {i : Inst} (c : A.code f = some (.inl i)) (k : (Pl f.fn).gone i = false) :
    (∀ o ∈ i.args, (Pl f.fn).good o = true) ∧ (∀ r, i.res = some r → (Pl f.fn).ok r = true) ∧
      (i.op = .slot → (∀ v, (Pl f.fn).spot v = none) ∨ f.blk = 0 ∧ ∃ b, A.block? f.fn 0 = some b ∧ f.pos < ((Pl f.fn).mask b).length) := by
  obtain ⟨b, h1, h2⟩ := code_inst c
  obtain ⟨s1, s2, s3⟩ := E.stays _ b h1 _ i h2 k
  exact ⟨s1, s2, fun h => (s3 h).imp_right fun ⟨x, y⟩ => ⟨x, b, by rw [← x]; exact h1, y⟩⟩

theorem core_after (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) {i : Inst} (c : A.code f = some (.inl i)) (k : (Pl f.fn).gone i = false) (v : Option Val)
    {n' m' : Mem} (shy : Shy (sheds A Pl (f :: fs)) a n' m') (ln : SameSlots n n') (lm : SameSlots m m') :
    Core A B Pl a d ⟨f.after i.res v :: fs, n'⟩ ⟨g.after (i.res.map (Pl f.fn).ren) v :: gs, m'⟩ := by
  obtain ⟨stk, _, ⟨n0, ownA⟩, ⟨m0, ownB⟩, low⟩ := h
  cases stk with
  | cons h1 h2 h3 h4 h5 =>
    obtain ⟨_, ok, _⟩ := Fr.stays h2 c k
    have := h1.go c (h1.env.set h2.sane ok v) (h1.spots.set (fun r hr => h2.sane.clear r (ok r hr)) v) (d := f.dest) (d' := g.dest)
    rw [k] at this
    exact ⟨.cons this h2 h3 h4 h5, shy, ⟨n0, ownA.same ln⟩, ⟨m0, ownB.same lm⟩, low⟩

theorem Term.pick_cut {P : Plan} {F : Fixed} {T : Tables} {e e' : Env} (h : EnvRel P e e') {t : Term} (good : ∀ o ∈ t.opnds, P.good o = true) :
    (P.term t).pick F T e' = (t.pick F T e).map P.target := by
  cases t with
  | br => rfl
  | ret => rfl
  | unreachable => rfl
  | cbr c t f =>
    simp only [Plan.term, Term.pick, Option.map_some, Option.some.injEq]
    rw [← h.opnd (good c (by simp [Term.opnds])) F T]
    split <;> rfl
  | switch c cs o =>
    simp only [Plan.term, Term.pick, Option.map_some, Option.some.injEq]
    rw [← h.opnd (good c (by simp [Term.opnds])) F T, List.find?_map]
    simp only [Function.comp_def]
    cases cs.find? _ <;> rfl

theorem Term.pick_args {F : Fixed} {T : Tables} {e : Env} {t : Term} {g : Target} (h : t.pick F T e = some g) : ∀ o ∈ g.args, o ∈ t.opnds := by
  cases t with
  | br t => cases h; intro o ho; simpa [Term.opnds] using ho
  | ret => cases h
  | unreachable => cases h
  | cbr c t f =>
    simp only [Term.pick, Option.some.injEq] at h
    intro o ho
    subst h
    split at ho <;> simp [Term.opnds, ho]
  | switch c cs d =>
    simp only [Term.pick, Option.some.injEq] at h
    intro o ho
    subst h
    cases hf : cs.find? (·.1 == (opnd F T e c).toInt) with
    | none => rw [hf] at ho; simp [Term.opnds, show o ∈ d.args from ho]
    | some x =>
      rw [hf] at ho
      have := List.mem_of_find?_eq_some hf
      simp only [Term.opnds, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨x, this, ho⟩)

theorem ans_jump (S : Setup Z W A B Pl a d) (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) {e : Term} (c : A.code f = some (.inr e)) {t : Target}
    (hp : e.pick W.toFixed A.tab f.env = some t) (ch : Choice) : Ans W A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ (step W.toFixed B ch ⟨g :: gs, m⟩) := by
  obtain ⟨stk, shy, ownA, ownB, low⟩ := h
  cases stk with
  | cons h1 h2 h3 h4 h5 =>
    obtain ⟨b, b1, b2, b3⟩ := code_term c
    have good := h2.term _ b b1
    rw [b3] at good
    have hq : ((Pl f.fn).term e).pick W.toFixed B.tab g.env = some ((Pl f.fn).target t) := by rw [← S.tab, Term.pick_cut h1.env good, hp]; rfl
    rw [step_term (h1.code_inr h2 c), stepTerm_pick hq]
    have hI : step W.toFixed A quiet0 ⟨f :: fs, n⟩ = jump W.toFixed A f fs n t := by rw [step_term c, stepTerm_pick hp]
    cases hb : A.block? f.fn t.blk with
    | none => exact .bad (.wrong (c := quiet0) (by rw [hI, jump_none hb]))
    | some b' =>
      have hb' : B.block? g.fn ((Pl f.fn).target t).blk = some ((Pl f.fn).cut b') := by
        rw [h1.fn, h2.blocks]; show Option.map _ (A.block? f.fn t.blk) = _; rw [hb]; rfl
      rw [jump_some hb']
      rw [jump_some hb] at hI
      have ga : ∀ o ∈ t.args, (Pl f.fn).good o = true := fun o ho => good o (Term.pick_args hp o ho)
      refine .next hI ⟨.cons ⟨h1.fn, rfl, ⟨b', hb, Nat.zero_le _, rfl⟩, ?_, ?_, h1.slots⟩ h2 h3 h4 h5, shy, ownA, ownB, low⟩
      · show EnvRel _ (bind b'.params (t.args.map (opnd W.toFixed A.tab f.env)) f.env)
          (bind (b'.params.map fun p => ((Pl f.fn).ren p.1, p.2)) ((t.args.map (Pl f.fn).opnd).map (opnd W.toFixed B.tab g.env)) g.env)
        rw [← S.tab, h1.env.opnds ga]
        exact h1.env.bind h2.sane (h2.params _ b' hb)
      · exact h1.spots.bind fun p hp => h2.sane.clear _ (h2.params _ b' hb p hp)

theorem ans_ret (S : Setup Z W A B Pl a d) (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) (hn : n.Ok) (hm : m.Ok) {o : Option Opnd}
    (c : A.code f = some (.inr (.ret o))) (ch : Choice) : Ans W A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ (step W.toFixed B ch ⟨g :: gs, m⟩) := by
  obtain ⟨stk, shy, ⟨n0, ownA⟩, ⟨m0, ownB⟩, low⟩ := h
  cases stk with
  | cons h1 h2 h3 h4 h5 =>
    obtain ⟨b, b1, b2, b3⟩ := code_term c
    have good := h2.term _ b b1
    rw [b3] at good
    have ev : (o.map (Pl f.fn).opnd).map (opnd W.toFixed B.tab g.env) = o.map (opnd W.toFixed A.tab f.env) := by
      cases o with
      | none => rfl
      | some x => rw [← S.tab]; exact congrArg some (h1.env.opnd (good x (by simp [Term.opnds])) _ _).symm
    obtain ⟨b0, s1, s2, s3⟩ := h1.slots
    have less : ((n.close f.slots).close (sheds A Pl fs)).Less (m.close g.slots) := by
      have k := Mem.close_both shy.less (Mem.close_ok hn _) hm (rs := f.slots) (qs := g.slots) (fun r hr => ownB.live (List.mem_append_left _ hr))
        fun r hr _ => by rw [s2] at hr; exact pick_mem hr
      refine Mem.Less.trans (close_two fun p hp => ?_) k
      rcases hp with hp | hp
      · rw [sheds_cons] at hp
        exact (List.mem_append.mp hp).imp shed_mem id
      · exact .inl hp
    have sB := step_term (F := W.toFixed) (c := ch) (ss := gs) (n := m) (h1.code_inr h2 c)
    have sA := step_term (F := W.toFixed) (c := ch) (ss := fs) (n := n) c
    simp only [Plan.term, stepTerm, ev] at sB
    simp only [stepTerm] at sA
    rw [sB]
    cases h5 with
    | nil =>
      refine .fin sA ⟨rfl, ?_⟩
      have := less
      rw [show sheds A Pl [] = [] from rfl, Mem.close_nil] at this
      exact this
    | cons k1 k2 k3 k4 k5 =>
      rename_i f2 g2 fs gs
      refine .next sA ⟨.cons ⟨k1.fn, k1.blk, k1.pos, ?_, ?_, k1.slots⟩ k2 k3 k4 k5, ⟨less, fun p hp => ?_, ?_, fun k => shy.out (Mem.close_live.mp k).1⟩,
        ⟨n0, ownA.pop⟩, ⟨m0, ownB.pop⟩, Nat.le_of_succ_le low⟩
      · dsimp only
        generalize f.dest = x at *
        generalize g.dest = y at *
        cases x <;> cases y <;> first | exact h4.elim | skip
        · exact k1.env
        · obtain ⟨q1, q2⟩ := h4; subst q2; exact k1.env.insert k2.sane q1 _
        · obtain ⟨q1, q2⟩ := h4; subst q2; exact k1.env.insert k2.sane q1 _
      · dsimp only
        generalize f.dest = x at *
        generalize g.dest = y at *
        cases x <;> cases y <;> first | exact h4.elim | skip
        · exact k1.spots
        · exact k1.spots.plain (k2.sane.clear _ h4.1)
        · exact k1.spots.plain (k2.sane.clear _ h4.1)
      · refine Mem.close_live.mpr ⟨shy.live p (List.mem_append_right _ hp), fun hc => ?_⟩
        exact (List.nodup_append.mp ownA.once).2.2 p hc p (sheds_slots hp) rfl
      · refine ⟨Mem.close_live.mpr ⟨shy.room.live, fun hc => ?_⟩, shy.room.heap, shy.room.size, shy.room.paged, fun x hx => ?_⟩
        · have := ownB.slot a (List.mem_append_left _ hc)
          rw [shy.room.heap] at this
          cases this
        · rw [Mem.close_byte]
          split
          · rfl
          · exact shy.room.empty x hx

theorem ans_slot (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) {i : Inst} (c : A.code f = some (.inl i)) (k : (Pl f.fn).gone i = false)
    (o : i.op = .slot) (ch : Choice) : Ans W A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ (step W.toFixed B ch ⟨g :: gs, m⟩) := by
  have h0 := h
  obtain ⟨stk, shy, ownA, ownB, low⟩ := h
  cases stk with
  | cons h1 h2 h3 h4 h5 =>
    have sA := step_inst (F := W.toFixed) (c := ch) (ss := fs) (n := n) c
    unfold stepInst at sA
    rw [ite_eq_left o] at sA
    have sB := step_inst (F := W.toFixed) (c := ch) (ss := gs) (n := m) (h1.code_inl h2 c k)
    unfold stepInst at sB
    rw [ite_eq_left (show ((Pl f.fn).inst i).op = .slot from o)] at sB
    have same : ∀ r, f.slots[f.pos]? = some r → g.slots[g.pos]? = some r := by
      intro r hr
      obtain ⟨_, _, s3⟩ := Fr.stays h2 c k
      obtain ⟨b0, q1, q2, q3⟩ := h1.slots
      obtain ⟨b, p1, p2, p3⟩ := h1.pos
      have len : ((Pl f.fn).mask b0).length = f.slots.length := (mask_length _ b0 A.tab.types).trans q3.get.1
      rw [q2, p3]
      rcases s3 o with none_ | ⟨z, b', p4, p5⟩
      · have never : ∀ j, (Pl f.fn).gone j = false := by
          intro j
          have hits : ∀ o, (Pl f.fn).hits o = false := fun o => by cases o <;> simp [Plan.hits, none_]
          simp only [Plan.gone, none_, Option.isSome_none, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
          refine ⟨.inr ?_, by cases j.res <;> rfl⟩
          cases j.args.head? with
          | none => rfl
          | some x => exact hits x
        have all : ∀ l, (Pl f.fn).stays l = l := fun l => List.filter_eq_self.mpr fun j _ => by rw [never]; rfl
        rw [all, pick_all len fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; rw [never]; rfl, List.length_take, Array.length_toList,
          Nat.min_eq_left p2]
        exact hr
      · rw [z] at p1
        rw [p1] at p4 q1
        have e1 : b = b0 := Option.some.inj q1
        subst e1
        have e2 : b = b' := Option.some.inj p4
        subst e2
        obtain ⟨b1, u1, u2⟩ := code_inst c
        rw [z, p1] at u1
        have e3 : b = b1 := Option.some.inj u1
        subst e3
        have u3 : b.insts.toList[f.pos]? = some i := by rw [Array.getElem?_toList]; exact u2
        have lt : f.pos < (b.insts.toList.takeWhile (·.op == .slot)).length := by simpa [Plan.mask] using p5
        have cat := List.takeWhile_append_dropWhile (p := fun j : Inst => j.op == .slot) (l := b.insts.toList)
        have pre : b.insts.toList.take f.pos = (b.insts.toList.takeWhile (·.op == .slot)).take f.pos := by
          conv => lhs; rw [← cat]
          exact List.take_append_of_le_length (Nat.le_of_lt lt)
        have at_ : ((Pl f.fn).mask b)[f.pos]? = some true := by
          rw [← cat, List.getElem?_append_left lt] at u3
          unfold Plan.mask
          rw [List.getElem?_map, u3]
          show some (!(Pl f.fn).gone i) = _
          rw [k]; rfl
        have cnt : ((Pl f.fn).stays (b.insts.toList.take f.pos)).length = (((Pl f.fn).mask b).take f.pos).count true := by
          rw [pre]
          unfold Plan.mask Plan.stays
          rw [← List.map_take]
          generalize (b.insts.toList.takeWhile (·.op == .slot)).take f.pos = l
          induction l with
          | nil => rfl
          | cons j l ih =>
            rw [List.filter_cons, List.map_cons, List.count_cons]
            cases (Pl f.fn).gone j <;> simp [ih]
        rw [cnt, pick_at at_]
        exact hr
    cases hr : f.slots[f.pos]? with
    | none => rw [hr] at sA; exact .bad (.wrong sA)
    | some r =>
      rw [hr] at sA
      rw [same r hr] at sB
      rw [sB]
      exact .next sA (core_after h0 c k (some (.addr r.base)) shy (.refl _) (.refl _))

theorem ans_call (S : Setup Z W A B Pl a d) (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) (z : Elide.From (Elide.atDoor Z A) W A ⟨f :: fs, n⟩)
    (hn : n.Ok) (hm : m.Ok) {i : Inst} (c : A.code f = some (.inl i)) (k : (Pl f.fn).gone i = false) {q : FnId} {bs : List Val} {st : Bool}
    (hI : ∀ c', step W.toFixed A c' ⟨f :: fs, n⟩ = stepAct A c' f fs n i (.call q bs st)) (ch : Choice)
    (hO : step W.toFixed B ch ⟨g :: gs, m⟩ = stepAct B ch g gs m ((Pl f.fn).inst i) (.call q bs st)) :
    Ans W A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ (step W.toFixed B ch ⟨g :: gs, m⟩) := by
  have h0 := h
  obtain ⟨stk, shy, ⟨n0, ownA⟩, ⟨m0, ownB⟩, low⟩ := h
  rw [hO]
  unfold stepAct at hI ⊢
  dsimp only at hI ⊢
  cases hv : ch.overflow with
  | true => exact .fin (hI ⟨true, [], fun _ => 0⟩) ⟨rfl, rfl, h0.near S⟩
  | false =>
    rw [ite_eq_right (by simp)]
    have hI := fun ws fill => hI ⟨false, ws, fill⟩
    simp only [Bool.false_eq_true, ite_false] at hI
    rcases S.mate q with none_ | ⟨x, y, ⟨e1, e2, e3, e4⟩⟩
    · rw [none_] at hI; exact .bad (.wrong (hI [] fun _ => 0))
    rw [e2]
    rw [e1] at hI
    dsimp only at hI ⊢
    rcases e4 with ⟨b1, b2⟩ | ⟨b1, b2, E⟩
    · rw [b2]
      rw [b1] at hI
      dsimp only at hI ⊢
      refine .ask (hI [] fun _ => 0) fun r seen m' w => ?_
      cases stk with
      | cons h1 h2 h3 h4 h5 =>
        obtain ⟨ga, _, _⟩ := Fr.stays h2 c k
        obtain ⟨n', w1, w2, w3, w4⟩ := S.spared _ z f fs rfl i c _ _ _ _ (hI [] fun _ => 0) (sheds A Pl (f :: fs)) (h0.beneath ga) [a] m shy.less (h0.within S) hm
          (fun q hq => by cases List.mem_singleton.mp hq; exact ⟨shy.room, shy.out⟩) r seen m' w
        refine ⟨n', w1, ?_⟩
        have := core_after h0 c k (answer A.tab.types i.ty r) ⟨w2, w4, (w3 a (by simp)).1, (w3 a (by simp)).2⟩ (W.slots w1) (W.slots w)
        rw [← S.tab]
        exact this
    · obtain ⟨bx, b1⟩ := Option.isSome_iff_exists.mp b1
      obtain ⟨by_, b2⟩ := Option.isSome_iff_exists.mp b2
      rw [b2]
      rw [b1] at hI
      dsimp only at hI ⊢
      rw [← e3, ← S.tab]
      rw [show wants ((Pl f.fn).inst i) st = wants i st from rfl]
      cases ft : x.head.fits A.tab.types bs (wants i st) with
      | false => rw [ft] at hI; exact .bad (.wrong (hI [] fun _ => 0))
      | true =>
        rw [ft] at hI
        simp only [ite_true] at hI ⊢
        cases hg : enter B ch q bs (dest ((Pl f.fn).inst i).res st) m with
        | noRoom => exact .idle
        | bad =>
          refine .bad (.wrong (c := ⟨false, [], fun _ => 0⟩) (w := .badFn) ?_)
          rw [hI, enter_bad.mpr ?_]
          have := enter_bad.mp hg
          intro ⟨b, t1, t2⟩
          refine this ⟨(Pl q).cut b, by rw [E.blocks, t1]; rfl, ?_⟩
          simpa [Plan.cut] using t2
        | go g' m' =>
          cases stk with
          | cons h1 h2 h3 h4 h5 =>
            obtain ⟨_, ok, _⟩ := Fr.stays h2 c k
            have fr := h1.go c h1.env h1.spots (d := f.dest) (d' := g.dest)
            rw [k] at fr
            have stk' : Stk A B Pl a (f.after none none :: fs) (g.after none none :: gs) := .cons fr h2 h3 h4 h5
            have hand : Handed Pl (f.after none none :: fs) (dest i.res st) (dest ((Pl f.fn).inst i).res st) := by
              show Handed _ _ (dest i.res st) (dest (i.res.map (Pl f.fn).ren) st)
              cases hr : i.res with
              | none => trivial
              | some r => cases st <;> exact ⟨ok r hr, rfl⟩
            obtain ⟨ws, f', w1, w2, w3, w4, w5⟩ := enter_core S (gs := g.after none none :: gs) stk' shy ownA ownB hn hm low E hand hg
            have hs := hI ws fun _ => 0
            rw [w1] at hs
            by_cases deep : fs.length + 2 ≤ d
            · exact .next hs ⟨w2, w3, ⟨n0, w4⟩, ⟨m0, w5⟩, by simpa using deep⟩
            · exact .bad ⟨[], _, List.prefix_refl _, Runs.one (.silent hs), .inl (by simp only [List.length_cons]; omega)⟩

theorem ans_act (S : Setup Z W A B Pl a d) (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) (z : Elide.From (Elide.atDoor Z A) W A ⟨f :: fs, n⟩)
    (hn : n.Ok) (hm : m.Ok) {i : Inst} (c : A.code f = some (.inl i)) (k : (Pl f.fn).gone i = false) (o : i.op ≠ .slot) (ch : Choice) :
    Ans W A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ (step W.toFixed B ch ⟨g :: gs, m⟩) := by
  have ⟨cB, ga, ev⟩ : B.code g = some (.inl ((Pl f.fn).inst i)) ∧ (∀ o ∈ i.args, (Pl f.fn).good o = true) ∧
      ((Pl f.fn).inst i).args.map (opnd W.toFixed B.tab g.env) = i.args.map (opnd W.toFixed A.tab f.env) := by
    cases h.stk with
    | cons h1 h2 h3 h4 h5 =>
      obtain ⟨ga, _, _⟩ := Fr.stays h2 c k
      exact ⟨h1.code_inl h2 c k, ga, by rw [← S.tab]; exact h1.env.opnds ga _ _⟩
  have hO := step_act (F := W.toFixed) (c := ch) (ss := gs) (n := m) cB o
  have hI := fun c' => step_act (F := W.toFixed) (c := c') (ss := fs) (n := n) c o
  rw [ev, ← S.tab] at hO
  replace hO : step W.toFixed B ch ⟨g :: gs, m⟩ = stepAct B ch g gs m ((Pl f.fn).inst i)
    (act W.toFixed A.tab m ch.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env))) := hO
  have blind := S.unseen _ z f fs rfl i c o _ fun _ h => h
  rcases act_together W.toFixed A.tab S.snug h.shy hn hm ch.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env))
    (own_sub blind (h.beneath ga)) with ⟨fill', v, e⟩ | ⟨fill', T⟩
  · exact .bad (.wrong (c := ⟨false, [], fill'⟩) (w := v) (by rw [hI, e]; rfl))
  · have hI' := hI ⟨false, [], fill'⟩
    dsimp only at hI'
    cases T with
    | val e1 e2 shy l1 l2 =>
      rw [e1] at hI'
      rw [e2] at hO
      rw [hO]
      exact .next hI' (core_after h c k _ shy (.of_live l1) (.of_live l2))
    | same e nv nw =>
      rw [e] at hI'
      generalize hy : act W.toFixed A.tab m ch.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = y at *
      cases y with
      | val v m' => exact absurd rfl (nv v m')
      | wrong w => exact absurd rfl (nw w)
      | trap q => rw [hO]; exact .fin hI' ⟨rfl, rfl, h.near S⟩
      | call q bs st =>
        refine ans_call S h z hn hm c k (fun c' => ?_) ch hO
        rw [hI, (act_call e).1]
      | ask q bs =>
        rw [hO]
        refine .ask hI' fun r seen m' w => ?_
        obtain ⟨n', w1, w2, w3, w4⟩ := S.spared _ z f fs rfl i c _ _ _ _ hI' (sheds A Pl (f :: fs)) (h.beneath ga) [a] m h.shy.less (h.within S) hm
          (fun q hq => by cases List.mem_singleton.mp hq; exact ⟨h.shy.room, h.shy.out⟩) r seen m' w
        refine ⟨n', w1, ?_⟩
        have := core_after h c k (answer A.tab.types i.ty r) ⟨w2, w4, (w3 a (by simp)).1, (w3 a (by simp)).2⟩ (W.slots w1) (W.slots w)
        rw [← S.tab]
        exact this

theorem answers (S : Setup Z W A B Pl a d) (s t : State) (h : Rel Z W A B Pl a d s t) (ready : Ready A Pl s) (ch : Choice) :
    Ans W A B Pl a d s t (step W.toFixed B ch t) := by
  obtain ⟨core, z, back⟩ := h
  have hn := (S.fineA.at z.reached).1
  have hm := (S.fineB.at back).1
  obtain ⟨sf, n⟩ := s
  obtain ⟨tf, m⟩ := t
  have stk := core.stk
  dsimp only at stk hn hm
  cases stk with
  | nil => exact .bad (.wrong (c := ch) (w := .stuck) rfl)
  | cons h1 h2 h3 h4 h5 =>
    rename_i f g fs gs
    obtain ⟨x, hx⟩ := h1.has_code
    cases x with
    | inl i =>
      have k := ready f fs i rfl hx
      by_cases o : i.op = .slot
      · exact ans_slot core hx k o ch
      · exact ans_act S core z hn hm hx k o ch
    | inr e =>
      cases hp : e.pick W.toFixed A.tab f.env with
      | some t => exact ans_jump S core hx hp ch
      | none =>
        cases e with
        | br => cases hp
        | cbr => cases hp
        | switch => cases hp
        | ret o => exact ans_ret S core hn hm hx ch
        | unreachable => exact .bad (.wrong (c := ch) (w := .unreachable) (by rw [step_term hx]; rfl))

end

end Ir.Opt.Slot

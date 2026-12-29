import IrMem.WordSite
set_option autoImplicit false

namespace Ir.Opt.Word

variable {F : Fixed} {T : Tables}

theorem ofInt_toInt (v : Val) : BitVec.ofInt 64 v.toInt = v.word := by
  cases v <;> simp [Val.toInt, Val.word]

theorem ofInt_wrap {s : Bool} {z : Int} : BitVec.ofInt 64 ((IT.mk s 64).wrap z) = BitVec.ofInt 64 z := by
  have rep : (((IT.mk s 64).rep z : Nat) : Int) = z % 2 ^ 64 := by
    unfold IT.rep
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by show ((2 ^ 64 : Nat) : Int) ≠ 0; decide))
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  unfold IT.wrap
  split <;> rw [rep]
  · show Int.bmod (z % 18446744073709551616 - 18446744073709551616) 18446744073709551616 = Int.bmod z 18446744073709551616
    simp only [Int.bmod]
    omega
  · exact Int.emod_bmod _ _

theorem word_int {T : Types} {t : Ty} {s : Bool} {c : IntW} (h : T.key t = .int s c) (z : Int) : ((T.key t).val z).word = BitVec.ofInt 64 z := by rw [h]; rfl

def litOf (T : Types) (z : Int) (t : Option Ty) : Val := match t with | some t => (T.key t).val z | none => .int z

theorem opnd_int {e : Env} {z : Int} {t : Option Ty} : opnd F T e (.int z t) = litOf T.types z t := by cases t <;> rfl

def hop (T : Types) (i : Inst) : Option Word :=
  if T.param i.op (i.ty.getD 0) (T.keysOf i.tys) then none else match i.op with
  | .cast .exact => match T.key (i.ty.getD 0) with
    | .ref _ _ | .ptr _ _ => some 0
    | .int _ c => if c.bits = 64 then some 0 else none
    | _ => none
  | .total .addWrap => match T.key (i.ty.getD 0), i.args.getD 1 (.ty 0) with
    | .int _ c, .int z t => if c.bits = 64 then some (litOf T z t).word else none
    | _, _ => none
  | .total .subWrap => match T.key (i.ty.getD 0), i.args.getD 1 (.ty 0) with
    | .int _ c, .int z t => if c.bits = 64 then some (-(litOf T z t).word) else none
    | _, _ => none
  | .addrField k => some (BitVec.ofNat 64 (T.offset ((i.tys.getD 0 none).getD 0) 0 k))
  | _ => none

theorem exact_word {T : Types} {t : Ty} (v : Val) (h : (T.key t).isPtr = true ∨ ∃ s c, T.key t = .int s c ∧ c.bits = 64) : (Cast.run T t .exact v).word = v.word := by
  unfold Cast.run
  rcases h with h | ⟨s, c, h, hc⟩
  · cases k : T.key t <;> rw [k] at h <;> first | (cases h; done) | skip
    all_goals
      cases v <;> dsimp only <;> first | rfl | (split <;> rfl)
  · have : ∀ z, (Key.val (.int s c) ((Key.it (.int s c)).wrap z)).word = BitVec.ofInt 64 z := fun z => by
      show BitVec.ofInt 64 ((IT.mk s c.bits).wrap z) = _
      rw [hc, ofInt_wrap]
    rw [h]
    cases v <;> exact (this _).trans (ofInt_toInt _)

theorem hop_act {i : Inst} {d : Word} (h : hop T.types i = some d) {a : Vid} {r : List Opnd} (args : i.args = .val a :: r) (m : Mem) (fill : Raw) (e : Env) :
    ∃ x, act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .val (some x) m ∧ x.word = (e.val a).word + d := by
  unfold hop at h
  split at h
  · cases h
  rename_i hp
  unfold act
  dsimp only
  change ∃ x, (if T.types.param i.op (i.ty.getD 0) (T.types.keysOf i.tys) = true then _ else _) = _ ∧ _
  rw [ite_eq_right hp]
  have ha : (i.args.map (opnd F T e)).getD 0 (.int 0) = e.val a := by rw [args]; rfl
  rw [ha]
  split at h
  · rename_i o
    rw [o]
    refine ⟨_, rfl, ?_⟩
    have : d = 0 ∧ ((T.types.key (i.ty.getD 0)).isPtr = true ∨ ∃ s c, T.types.key (i.ty.getD 0) = .int s c ∧ c.bits = 64) := by
      split at h
      · rename_i k; cases h; exact ⟨rfl, .inl (by rw [k]; rfl)⟩
      · rename_i k; cases h; exact ⟨rfl, .inl (by rw [k]; rfl)⟩
      · rename_i s c k
        split at h
        · rename_i hc; cases h; exact ⟨rfl, .inr ⟨s, c, k, hc⟩⟩
        · cases h
      · cases h
    rw [this.1, exact_word _ this.2]
    exact (BitVec.add_zero _).symm
  · rename_i o
    rw [o]
    refine ⟨_, rfl, ?_⟩
    split at h
    · rename_i s c z t k q
      split at h
      · rename_i hc
        cases h
        have hb : (i.args.map (opnd F T e)).getD 1 (.int 0) = litOf T.types z t := by
          rw [args] at q ⊢
          cases r with
          | nil => cases q
          | cons b r => cases q; exact opnd_int (F := F) (e := e)
        rw [hb]
        show ((T.types.key (i.ty.getD 0)).val (Total.int (T.types.key (i.ty.getD 0)).it .addWrap (e.val a).toInt (litOf T.types z t).toInt)).word = _
        rw [word_int k, k]
        show BitVec.ofInt 64 ((IT.mk s c.bits).wrap _) = _
        rw [hc, ofInt_wrap, BitVec.ofInt_add, ofInt_toInt, ofInt_toInt]
      · cases h
    · cases h
  · rename_i o
    rw [o]
    refine ⟨_, rfl, ?_⟩
    split at h
    · rename_i s c z t k q
      split at h
      · rename_i hc
        cases h
        have hb : (i.args.map (opnd F T e)).getD 1 (.int 0) = litOf T.types z t := by
          rw [args] at q ⊢
          cases r with
          | nil => cases q
          | cons b r => cases q; exact opnd_int (F := F) (e := e)
        rw [hb]
        show ((T.types.key (i.ty.getD 0)).val (Total.int (T.types.key (i.ty.getD 0)).it .subWrap (e.val a).toInt (litOf T.types z t).toInt)).word = _
        rw [word_int k, k]
        show BitVec.ofInt 64 ((IT.mk s c.bits).wrap _) = _
        rw [hc, ofInt_wrap, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ofInt_toInt, ofInt_toInt]
      · cases h
    · cases h
  · rename_i k o
    rw [o]
    cases h
    exact ⟨_, rfl, rfl⟩
  · cases h

theorem hop_op {T : Types} {i : Inst} {d : Word} (h : hop T i = some d) : (∃ c, i.op = .cast c) ∨ (∃ o, i.op = .total o) ∨ ∃ k, i.op = .addrField k := by
  unfold hop at h
  split at h
  · cases h
  · split at h
    · rename_i o; exact .inl ⟨_, o⟩
    · rename_i o; exact .inr (.inl ⟨_, o⟩)
    · rename_i o; exact .inr (.inl ⟨_, o⟩)
    · rename_i k o; exact .inr (.inr ⟨k, o⟩)
    · cases h

def trail (T : Types) : List Inst → (Vid → Option Word) → Vid → Option Word
  | [], s => s
  | i :: is, s => trail T is fun v => if i.res = some v then
      (match i.args with
        | .val a :: _ => match s a, hop T i with | some b, some d => some (b + d) | _, _ => none
        | _ => none) else s v

theorem trail_chain {x : Vid} {b : Word} : ∀ {is : List Inst} {s : Vid → Option Word} {e : Env}, (∀ i ∈ is, smooth x i = true) →
    (∀ v o, s v = some o → (e.val v).word = b + o) → ∀ v o, trail T.types is s v = some o → ((chain F T is e).val v).word = b + o
  | [], _, _, _, h => h
  | i :: is, s, e, hs, h => by
    unfold trail chain
    refine trail_chain (is := is) (fun j hj => hs j (List.mem_cons_of_mem _ hj)) fun v o => ?_
    have hi := hs i (List.mem_cons_self ..)
    have hr := hi
    unfold smooth at hr
    simp only [Bool.and_eq_true] at hr
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr.1.2
    rw [hr]
    by_cases k : r = v
    · subst k
      rw [ite_eq_left rfl]
      intro k
      split at k
      · rename_i a l args
        split at k
        · rename_i c d hc hd
          cases k
          obtain ⟨y, h1, h2⟩ := hop_act (F := F) hd args Mem.empty (fun _ => 0) e
          have : valOf F T i (i.args.map (opnd F T e)) = y := by unfold valOf; rw [h1]
          rw [this, show (e.set (some r) (some y)).val r = y by simp [Env.set, Env.val], h2, h a c hc, BitVec.add_assoc]
        · cases k
      · cases k
    · rw [ite_eq_right fun q => k (Option.some.inj q), set_val k]
      exact h v o

def Shape.off (sh : Shape) (T : Types) : Option Word := trail T sh.mids (fun v => if sh.first.res = some v then some 0 else none) sh.ptr

theorem Shape.off_addr {M : Module} {sh : Shape} {q : FnId} (h : sh.Good M q) {o : Word} (k : sh.off T.types = some o) (v x : Val) : sh.addr F T v x = v.word + o := by
  unfold Shape.addr Shape.env
  refine trail_chain h.mids (fun u c hu => ?_) _ _ k
  split at hu
  · rename_i r
    cases hu
    rw [r, show v.word + (0 : Word) = v.word from BitVec.add_zero _]
    simp [Env.set, Env.val]
  · cases hu

def fading : Op → Bool | .cast _ | .total _ | .addrField _ | .addrEnumField _ _ | .load => true | _ => false

theorem fading_act {o : Op} (h : fading o = true) (m : Mem) (fill : Raw) (ty : Option Ty) (tys : List (Option Ty)) (vs : List Val) :
    (∃ v, act F T m fill o ty tys vs = .val (some v) m) ∨ ∃ x, act F T m fill o ty tys vs = .wrong x := by
  cases o <;> first | (cases h; done) | skip
  all_goals
    unfold act
    dsimp only
    split
    · first
        | exact .inl ⟨_, by simp only [Fixed.lanes, Op.mayTrap, Bool.false_eq_true, ite_false]; rfl⟩
        | (rename_i hp; simp [Types.param, Op.lanewise, Op.scalar] at hp)
    · first
        | exact .inl ⟨_, rfl⟩
        | (unfold loadAt; split
           · exact .inr ⟨_, rfl⟩
           · exact .inl ⟨_, rfl⟩)

theorem fading_step {M : Module} {f : Frame} {i : Inst} (code : M.code f = some (.inl i)) (h : fading i.op = true) (fs : List Frame) (m : Mem) (c : Choice) :
    (∃ v, step F M c ⟨f :: fs, m⟩ = .next ⟨f.after i.res (some v) :: fs, m⟩) ∨ ∃ x, step F M c ⟨f :: fs, m⟩ = .fin (.wrong x) := by
  rw [step_act code (by intro e; rw [e] at h; cases h)]
  rcases fading_act (F := F) (T := M.tab) h m c.fill i.ty i.tys (i.args.map (opnd F M.tab f.env)) with ⟨v, e⟩ | ⟨x, e⟩ <;> rw [e]
  · exact .inl ⟨v, rfl⟩
  · exact .inr ⟨x, rfl⟩

theorem load_exact {M : Module} {f : Frame} {i : Inst} (code : M.code f = some (.inl i)) (op : i.op = .load) {a : Vid} (args : i.args = [.val a]) {w : Word} (at_ : (f.env.val a).word = w)
    {m : Mem} (reach : m.reach w (M.tab.types.lay (i.ty.getD 0)).size false = none) {x : Val} {c : Choice} (hx : M.tab.types.load (i.ty.getD 0) (m.raw w c.fill) = x) (fs : List Frame) :
    step F M c ⟨f :: fs, m⟩ = .next ⟨f.after i.res (some x) :: fs, m⟩ := by
  rw [step_act code (by rw [op]; simp), op, args]
  unfold act
  dsimp only
  rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
  show stepAct M c f fs m i (loadAt M.tab.types m c.fill (f.env.val a).word (i.ty.getD 0)) = _
  rw [at_]
  unfold loadAt
  rw [reach]
  dsimp only
  rw [hx]
  rfl

theorem reach_read {m : Mem} {a : Word} {n : Nat} (h : m.reach a n true = none) : m.reach a n false = none := by
  unfold Mem.reach at h ⊢
  split at h
  · rename_i e; rw [ite_eq_left e]
  · rename_i e
    rw [ite_eq_right e]
    split at h
    · rename_i k
      rw [ite_eq_left]
      obtain ⟨r, h1, h2⟩ := List.any_eq_true.mp k
      rw [Bool.and_eq_true] at h2
      exact List.any_eq_true.mpr ⟨r, h1, by rw [h2.1]; rfl⟩
    · split at h <;> cases h

end Ir.Opt.Word

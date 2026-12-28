import Leaf.AggStep

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy)

theorem ev_set {T : Ir.Types} {e : Ir.Env} {r : Ir.Vid} {x : Ir.Val} :
    ev T (e.set (some r) (some x)) (.val r) = some x := by
  change some (Ir.Env.val (e.insert r x) r) = _
  rw [Leaf.Live.val_insert, ite_eq_left rfl]

theorem ev_unset {T : Ir.Types} {e : Ir.Env} {r : Ir.Vid} {x : Ir.Val} {o : Ir.Opnd} (h : ∀ y, o = .val y → y ≠ r) :
    ev T (e.set (some r) (some x)) o = ev T e o := by
  refine ev_other fun v hv => ?_
  change Ir.Env.val (e.insert r x) v = _
  rw [Leaf.Live.val_insert, ite_eq_right fun hr => h v hv hr.symm]

theorem name_ne {C : Cfg} (hb : 0 < C.base) {i j : Nat} (h : i ≠ j) (r : Ir.Vid) : C.name i r ≠ C.name j r := by
  intro he
  unfold Cfg.name at he
  have := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he)
  omega

theorem first_opnd {f g : Ir.Opnd → Ir.Val} {d : Ir.Opnd} (hd : f d = g d) : ∀ {as bs : List Ir.Opnd},
    as.map f = bs.map g → f (as.getD 0 d) = g (bs.getD 0 d)
  | [], [], _ => hd
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact h.1

def Fits (m : Ir.Mem) : Prop := ∀ r ∈ m.live, r.base.toNat + r.size ≤ 2 ^ 64

section Inst

variable {F : Ir.Fixed} {B : Ir.Tables} {C : Cfg} {D : Dict} {e e' : Ir.Env} {m m1 : Ir.Mem} {fill : Ir.Raw}
  {i : Ir.Inst} {js : List Ir.Inst} {ot : Option Tree} {v : Option Ir.Val}

def Good (F : Ir.Fixed) (B : Ir.Tables) (i : Ir.Inst) (js : List Ir.Inst) (ot : Option Tree) (e' : Ir.Env) (m m1 : Ir.Mem)
    (v : Option Ir.Val) : Prop :=
  ∃ e1, Does F B js e' m e1 m1 ∧ m1.live = m.live ∧
    ∀ r, i.res = some r → ∃ x t, v = some x ∧ ot = some t ∧ Holds B.types e1 t x

theorem gives_slot {op : Ir.Op} (h : gives op = true ∨ quiet op = true) : op ≠ .slot := by
  rintro rfl
  rcases h with h | h <;> cases h

theorem plain_shape (hs : splitPlain B.types D i = some (js, ot)) :
    ∃ as, allOf (oneOf D) i.args = some as ∧ js = [{ i with args := as }] ∧
      ((gives i.op = true ∧ ot = i.res.map fun r => .one (.val r)) ∨ (quiet i.op = true ∧ i.res = none ∧ ot = none)) := by
  unfold splitPlain at hs
  split at hs
  · cases hs
  · rename_i as ha
    refine ⟨as, ha, ?_⟩
    dsimp only at hs
    split at hs
    · rename_i h
      cases hs
      exact ⟨rfl, .inl ⟨(Bool.and_eq_true_iff.mp h).1, rfl⟩⟩
    · split at hs
      · rename_i h
        cases hs
        exact ⟨rfl, .inr ⟨(Bool.and_eq_true_iff.mp h).1, Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).2, rfl⟩⟩
      · cases hs

theorem plain_load (R : Rel B.types D e e') {as : List Ir.Opnd} (ha : allOf (oneOf D) i.args = some as)
    (hl : LoadOk B i e m) : LoadOk B { i with args := as } e' m := by
  refine ⟨fun hop => ?_, hl.2⟩
  have := first_opnd (f := Ir.opnd zeroF B e') (g := Ir.opnd zeroF B e) (d := .int 0 none) rfl (all_ones R ha zeroF)
  dsimp only
  rw [this]
  exact hl.1 hop

theorem plain_val (R : Rel B.types D e e') (hs : splitPlain B.types D i = some (js, ot))
    (ha : Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m1) (hl : LoadOk B i e m) :
    Good F B i js ot e' m m1 v := by
  obtain ⟨as, h1, rfl, h2⟩ := plain_shape hs
  have hop : gives i.op = true ∨ quiet i.op = true := by
    rcases h2 with h | h
    · exact .inl h.1
    · exact .inr h.1
  refine ⟨e'.set i.res v, .cons (fill := fill) (gives_slot hop) ?_ (plain_load R h1 hl) .nil, ?_, ?_⟩
  · dsimp only
    rw [all_ones R h1 F]
    exact ha
  · rcases h2 with h | h
    · rw [(act_plain h.1 ha).2]
    · exact act_quiet h.1 ha
  · intro r hr
    rcases h2 with h | h
    · obtain ⟨⟨x, rfl⟩, _⟩ := act_plain h.1 ha
      rw [hr] at h ⊢
      exact ⟨x, _, rfl, h.2, .one ev_set⟩
    · rw [hr] at h; cases h.2.1

theorem zero_same (R : Rel B.types D e e') {a a' : Ir.Opnd} (h : oneOf D a = some a') :
    Ir.opnd zeroF B e a = Ir.opnd F B e a := Option.some.inj ((ev_one R h zeroF).symm.trans (ev_one R h F))

theorem load_word {G : Ir.Fixed} {t : Ir.Ty} {tys : List (Option Ir.Ty)} {x : Ir.Val} :
    Ir.act G B m fill .load (some t) tys [x] = Ir.loadAt B.types m fill x.word t := rfl

theorem loadAt_ok {t : Ir.Ty} {a : Ir.Word} (h : m.reach a (B.types.lay t).size false = none) :
    Ir.loadAt B.types m fill a t = .val (some (B.types.load t (m.raw a fill))) m := by
  unfold Ir.loadAt
  rw [h]

theorem loadAt_val {t : Ir.Ty} {a : Ir.Word} (h : Ir.loadAt B.types m fill a t = .val v m1) :
    m.reach a (B.types.lay t).size false = none ∧ v = some (B.types.load t (m.raw a fill)) ∧ m1 = m := by
  unfold Ir.loadAt at h
  split at h
  · cases h
  · rename_i hr; cases h; exact ⟨hr, rfl, rfl⟩

theorem ne_act {t u : Ir.Ty} {x y : Ir.Val} (hk : B.types.key t = .bool) (hu : B.types.key u = .int false .w8) :
    Ir.act F B m fill (.total .ne) (some t) [some u, some u] [x, y] = .val (some (.bool (!x.same y))) m := by
  have hp : B.types.param (.total .ne) t [B.types.key u, B.types.key u] = false := by
    unfold Ir.Types.param
    rw [hk, hu]; rfl
  unfold Ir.act
  exact ite_eq_right (by change ¬ B.types.param (.total .ne) t [B.types.key u, B.types.key u] = true; rw [hp]; decide)

theorem cast_act {t : Ir.Ty} {tys : List (Option Ir.Ty)} {x : Ir.Val}
    (h : B.types.param (.cast .exact) t (tys.map fun u => match u with | some u => B.types.key u | none => .int true .w64) = false) :
    Ir.act F B m fill (.cast .exact) (some t) tys [x] = .val (some (Ir.Cast.run B.types t .exact x)) m := by
  unfold Ir.act
  exact ite_eq_right (fun hx => by have := h.symm.trans hx; cases this)

theorem select_act {t : Ir.Ty} {tys : List (Option Ir.Ty)} {c x y : Ir.Val}
    (h : B.types.param .select t (tys.map fun u => match u with | some u => B.types.key u | none => .int true .w64) = false) :
    Ir.act F B m fill .select (some t) tys [c, x, y] = .val (some (if c.isTrue then x else y)) m := by
  unfold Ir.act
  exact ite_eq_right (fun hx => by have := h.symm.trans hx; cases this)

theorem param_cast {T : Ir.Types} {t : Ir.Ty} (h : (T.key t).opaque = false) : T.param (.cast .exact) t [] = false := by
  unfold Ir.Types.param
  rw [h]; rfl

theorem do_cast {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {is : List Ir.Inst} {e1 : Ir.Env} {m2 : Ir.Mem}
    (hk : (B.types.key t).opaque = false) (ha : ev B.types e' a = some x)
    (h : Does F B is (e'.set (some r) (some (Ir.Cast.run B.types t .exact x))) m e1 m2) :
    Does F B (castTo r t a :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := some (Ir.Cast.run B.types t .exact x)) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ (.cast .exact) (some t) [] [Ir.opnd F B e' a] = _
  rw [ev_opnd ha F]
  exact cast_act (param_cast hk)

theorem do_load {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {tys : List (Option Ir.Ty)} {x : Ir.Val} {is : List Ir.Inst}
    {e1 : Ir.Env} {m2 : Ir.Mem} (fill : Ir.Raw) (ha : ev B.types e' a = some x)
    (hr : m.reach x.word (B.types.lay t).size false = none)
    (hi : ∀ j : Nat, j < (B.types.lay t).size → (m.byte (x.word + BitVec.ofNat 64 j)).isSome = true)
    (h : Does F B is (e'.set (some r) (some (B.types.load t (m.raw x.word fill)))) m e1 m2) :
    Does F B (inst (some r) .load (some t) [a] tys :: is) e' m e1 m2 := by
  refine .cons (fill := fill) (v := some (B.types.load t (m.raw x.word fill))) nofun ?_ ⟨fun _ => ?_, nofun⟩ h
  · change Ir.act F B m fill .load (some t) tys [Ir.opnd F B e' a] = _
    rw [ev_opnd ha F, load_word]
    exact loadAt_ok hr
  · change ∀ j : Nat, j < (B.types.lay t).size → (m.byte ((Ir.opnd zeroF B e' a).word + BitVec.ofNat 64 j)).isSome = true
    rw [ev_opnd ha zeroF]
    exact hi

theorem do_next {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {is : List Ir.Inst} {e1 : Ir.Env} {m2 : Ir.Mem}
    (ht : B.types.elem t = 1) (ha : ev B.types e' a = some x)
    (h : Does F B is (e'.set (some r) (some (.addr (x.word + 8#64)))) m e1 m2) :
    Does F B (nextTo r t a :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := some (.addr (x.word + 8#64))) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ .addrElem (some t) [some t] [Ir.opnd F B e' a, .int 8] = _
  rw [ev_opnd ha F]
  change Ir.Act.val (some (.addr (x.word + BitVec.ofInt 64 (8 * (B.types.elem t : Int))))) m = _
  rw [ht]
  rfl

theorem do_ne {t u : Ir.Ty} {r : Ir.Vid} {a b : Ir.Opnd} {x y : Ir.Val} {is : List Ir.Inst} {e1 : Ir.Env} {m2 : Ir.Mem}
    (hk : B.types.key t = .bool) (hu : B.types.key u = .int false .w8) (ha : ev B.types e' a = some x)
    (hb : ev B.types e' b = some y)
    (h : Does F B is (e'.set (some r) (some (.bool (!x.same y)))) m e1 m2) :
    Does F B (inst (some r) (.total .ne) (some t) [a, b] [some u, some u] :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := some (.bool (!x.same y))) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ (.total .ne) (some t) [some u, some u] [Ir.opnd F B e' a, Ir.opnd F B e' b] = _
  rw [ev_opnd ha F, ev_opnd hb F]
  exact ne_act hk hu

theorem do_select {t : Ir.Ty} {r : Ir.Vid} {c a b : Ir.Opnd} {z x y : Ir.Val} {is : List Ir.Inst} {e1 : Ir.Env}
    {m2 : Ir.Mem} (hc : ev B.types e' c = some z) (ha : ev B.types e' a = some x) (hb : ev B.types e' b = some y)
    (h : Does F B is (e'.set (some r) (some (if z.isTrue then x else y))) m e1 m2) :
    Does F B (inst (some r) .select (some t) [c, a, b] [] :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := some (if z.isTrue then x else y)) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ .select (some t) [] [Ir.opnd F B e' c, Ir.opnd F B e' a, Ir.opnd F B e' b] = _
  rw [ev_opnd hc F, ev_opnd ha F, ev_opnd hb F]
  exact select_act rfl

theorem kit_parts (hk : C.kit.ok B.types = true) :
    isByte B.types C.kit.byte = true ∧ isLen B.types C.kit.len = true ∧ isPtr B.types C.kit.ptr = true := by
  unfold Kit.ok at hk
  simp only [Bool.and_eq_true] at hk
  exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2⟩

theorem val_ne {a : Ir.Vid} {r : Ir.Vid} (h : a ≠ r) : ∀ y, Ir.Opnd.val a = .val y → y ≠ r := by
  rintro y ⟨⟩
  exact h

theorem bool_val (hk : C.kit.ok B.types = true) {r t : Nat} {a a' : Ir.Opnd} {tys : List (Option Ir.Ty)}
    (R : Rel B.types D e e') (ho : oneOf D a = some a') (hb : B.types.key t = .bool) (hz : (B.types.lay t).size = 1)
    (ha : Ir.act F B m fill .load (some t) tys [Ir.opnd F B e a] = .val v m1)
    (hl : ∀ j : Nat, j < 1 → (m.byte ((Ir.opnd F B e a).word + BitVec.ofNat 64 j)).isSome = true) :
    ∃ e1, Does F B [inst (some (C.name 0 r)) .load (some C.kit.byte) [a'] tys,
        inst (some r) (.total .ne) (some t) [.val (C.name 0 r), .int 0 none] [some C.kit.byte, some C.kit.byte]] e' m e1 m1 ∧
      m1 = m ∧ ∃ x, v = some x ∧ Holds B.types e1 (.one (.val r)) x := by
  obtain ⟨kb, _, _⟩ := kit_parts hk
  obtain ⟨kb1, kb2⟩ := byte_key kb
  rw [load_word] at ha
  obtain ⟨hr, rfl, rfl⟩ := loadAt_val ha
  rw [hz] at hr
  have hv : B.types.load t (m1.raw (Ir.opnd F B e a).word fill) =
      .bool (!(Ir.Val.int ((m1.raw (Ir.opnd F B e a).word fill 0).toNat : Int)).same (.int 0)) := by
    rw [load_bool hb, same_zero]
    rfl
  refine ⟨_, do_load fill (ev_one R ho F) (by rw [kb2]; exact hr) (by rw [kb2]; exact hl)
    (do_ne hb kb1 ev_set rfl .nil), rfl, _, rfl, ?_⟩
  rw [load_byte kb, hv]
  exact .one ev_set

theorem fat_val (hk : C.kit.ok B.types = true) (hb : 0 < C.base) (hf : Fits m) {r t u : Nat} {s : Bool} {a a' : Ir.Opnd}
    {tys : List (Option Ir.Ty)} (R : Rel B.types D e e') (ho : oneOf D a = some a')
    (hav : ∀ x, a' = .val x → x ∉ [C.name 2 r, C.name 0 r, C.name 3 r, C.name 1 r])
    (hkey : B.types.key t = .ref s u ∨ B.types.key t = .ptr s u) (hw : B.types.wide u = true)
    (hz : (B.types.lay t).size = 16)
    (ha : Ir.act F B m fill .load (some t) tys [Ir.opnd F B e a] = .val v m1)
    (hl : ∀ j : Nat, j < 16 → (m.byte ((Ir.opnd F B e a).word + BitVec.ofNat 64 j)).isSome = true) :
    ∃ e1, Does F B [castTo (C.name 2 r) C.kit.ptr a', inst (some (C.name 0 r)) .load (some C.kit.ptr) [a'] tys,
        nextTo (C.name 3 r) C.kit.ptr (.val (C.name 2 r)),
        inst (some (C.name 1 r)) .load (some C.kit.len) [.val (C.name 3 r)] [some C.kit.ptr]] e' m e1 m1 ∧
      m1 = m ∧ ∃ x, v = some x ∧ Holds B.types e1 (.fat (.val (C.name 0 r)) (.val (C.name 1 r))) x := by
  obtain ⟨_, kl, kp⟩ := kit_parts hk
  obtain ⟨s', u', p1, p2, p3, p4⟩ := ptr_key kp
  rw [load_word] at ha
  obtain ⟨hr, rfl, rfl⟩ := loadAt_val ha
  rw [hz] at hr
  obtain ⟨hr0, hr1⟩ := reach_two hf hr
  have h2 : ∀ x, a' = .val x → x ≠ C.name 2 r := fun x hx h => hav x hx (by rw [h]; exact List.mem_cons_self)
  have E0 := ev_one R ho F
  refine ⟨_, do_cast (by rw [p1]; rfl) E0 (do_load fill ((ev_unset h2).trans E0) (by rw [p4]; exact hr0)
    (by rw [p4]; exact fun j hj => hl j (by omega)) (do_next p3 ((ev_unset (val_ne (name_ne hb (by decide) r))).trans ev_set)
    (do_load (fun i => fill (8 + i)) ev_set ?_ ?_ .nil))), rfl, _, rfl, ?_⟩
  · rw [cast_thin (.inr p1) p2, (len_key kl).2]
    exact hr1
  · rw [cast_thin (.inr p1) p2, (len_key kl).2]
    intro j hj
    have := hl (8 + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  · rw [load_fat hkey hw]
    refine .fat ?_ ?_
    · rw [ev_unset (val_ne (name_ne hb (by decide) r)), ev_unset (val_ne (name_ne hb (by decide) r)), ev_set, load_ptr kp]
    · rw [ev_set, load_len kl, cast_thin (.inr p1) p2]
      change some (Ir.Val.int ((m1.raw ((Ir.opnd F B e a).word + 8#64) fun i => fill (8 + i)).word 0).toNat) = _
      rw [raw_next]

theorem make_val {p n : Ir.Opnd} {q : Nat} (hk : C.kit.ok B.types = true) (hb : 0 < C.base) (R : Rel B.types D e e')
    {a b : Ir.Opnd} (h1 : oneOf D a = some p) (h2 : oneOf D b = some n) (hav : ∀ x, n = .val x → x ≠ C.name 0 q) :
    ∃ e1, Does F B [castTo (C.name 0 q) C.kit.ptr p, castTo (C.name 1 q) C.kit.len n] e' m e1 m ∧
      Holds B.types e1 (.fat (.val (C.name 0 q)) (.val (C.name 1 q)))
        (.fat (Ir.opnd F B e a).word (Ir.opnd F B e b).word) := by
  obtain ⟨_, kl, kp⟩ := kit_parts hk
  obtain ⟨s', u', p1, p2, p3, p4⟩ := ptr_key kp
  refine ⟨_, do_cast (by rw [p1]; rfl) (ev_one R h1 F) (do_cast (by rw [(len_key kl).1]; rfl)
    ((ev_unset hav).trans (ev_one R h2 F)) .nil), ?_⟩
  rw [cast_thin (.inr p1) p2, cast_len kl]
  exact .fat (by rw [ev_unset (val_ne (name_ne hb (by decide) q)), ev_set]) ev_set

theorem thin_key {t : Ir.Ty} (h : splitInst.keyThin B.types t = true) :
    ∃ s u, (B.types.key t = .ref s u ∨ B.types.key t = .ptr s u) ∧ B.types.wide u = false := by
  unfold splitInst.keyThin at h
  split at h
  · rename_i s u hk; exact ⟨s, u, .inl hk, by simpa using h⟩
  · rename_i s u hk; exact ⟨s, u, .inr hk, by simpa using h⟩
  · cases h

theorem wide_key {t : Ir.Ty} (h : splitInst.keyWide B.types t = true) :
    ∃ s u, (B.types.key t = .ref s u ∨ B.types.key t = .ptr s u) ∧ B.types.wide u = true := by
  unfold splitInst.keyWide at h
  split at h
  · rename_i s u hk; exact ⟨s, u, .inl hk, h⟩
  · rename_i s u hk; exact ⟨s, u, .inr hk, h⟩
  · cases h

theorem thin_opaque {t u : Ir.Ty} {s : Bool} (h : B.types.key t = .ref s u ∨ B.types.key t = .ptr s u) :
    (B.types.key t).opaque = false := by
  rcases h with h | h <;> rw [h] <;> rfl

theorem known_off {t : Ir.Ty} (h : known B.types i t = true) :
    B.types.param i.op t (i.tys.map fun u => match u with | some u => B.types.key u | none => .int true .w64) = false := by
  unfold known at h
  rw [Bool.not_eq_true'] at h
  exact h

theorem idx_val {o : Ir.Opnd} {n : Nat} (h : idxOf B.types o = some n) (F : Ir.Fixed) (e : Ir.Env) :
    (Ir.opnd F B e o).toInt.toNat = n := by
  unfold idxOf at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i z t _ _ hk
      cases h
      simp only [Ir.opnd, hk, Ir.Key.val, Ir.Val.toInt]
    · cases h
  · cases h

theorem fat_parts {p n : Ir.Opnd} {x : Ir.Val} (h : Holds B.types e (.fat p n) x) :
    ∃ a k : Ir.Word, x = .fat a k ∧ ev B.types e p = some (.addr a) ∧ ev B.types e n = some (.int k.toNat) := by
  cases h with
  | fat h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem good_plain (R : Rel B.types D e e') (hs : splitPlain B.types D i = some (js, ot))
    (ha : Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m1) (hl : LoadOk B i e m) :
    Good F B i js ot e' m m1 v := plain_val R hs ha hl

theorem inst_val (hk : C.kit.ok B.types = true) (hb : 0 < C.base) (hf : Fits m) (R : Rel B.types D e e')
    (hs : splitInst B.types C D i = some (js, ot)) (hav : D.all (fun p => p.2.avoids (written js)) = true)
    (ha : Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m1) (hl : LoadOk B i e m) :
    Good F B i js ot e' m m1 v := by
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  unfold splitInst at hs
  split at hs
  · rename_i hop
    cases hop
    unfold splitLoad at hs
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · cases hs
      · rename_i a' ho
        dsimp only at hs
        split at hs
        · rename_i hkey
          split at hs
          · rename_i hz
            cases hs
            have hl' : ∀ j : Nat, j < 1 → (m.byte ((Ir.opnd F B e a).word + BitVec.ofNat 64 j)).isSome = true := by
              rw [← hz, ← zero_same (F := F) R ho]
              exact hl.1 rfl
            obtain ⟨e1, h1, h2, x, h3, h4⟩ := bool_val hk R ho hkey hz ha hl'
            refine ⟨e1, h1, by rw [h2], fun r' hr => ?_⟩
            cases hr
            exact ⟨x, _, h3, rfl, h4⟩
          · cases hs
        · rename_i s u hkey
          split at hs
          · rename_i hw
            split at hs
            · rename_i hz
              cases hs
              have hl' : ∀ j : Nat, j < 16 → (m.byte ((Ir.opnd F B e a).word + BitVec.ofNat 64 j)).isSome = true := by
                rw [← hz, ← zero_same (F := F) R ho]
                exact hl.1 rfl
              obtain ⟨e1, h1, h2, x, h3, h4⟩ := fat_val hk hb hf R ho (one_avoids hav ho) (.inl hkey) hw hz ha hl'
              refine ⟨e1, h1, by rw [h2], fun r' hr => ?_⟩
              cases hr
              exact ⟨x, _, h3, rfl, h4⟩
            · cases hs
          · exact good_plain R hs ha hl
        · rename_i s u hkey
          split at hs
          · rename_i hw
            split at hs
            · rename_i hz
              cases hs
              have hl' : ∀ j : Nat, j < 16 → (m.byte ((Ir.opnd F B e a).word + BitVec.ofNat 64 j)).isSome = true := by
                rw [← hz, ← zero_same (F := F) R ho]
                exact hl.1 rfl
              obtain ⟨e1, h1, h2, x, h3, h4⟩ := fat_val hk hb hf R ho (one_avoids hav ho) (.inr hkey) hw hz ha hl'
              refine ⟨e1, h1, by rw [h2], fun r' hr => ?_⟩
              cases hr
              exact ⟨x, _, h3, rfl, h4⟩
            · cases hs
          · exact good_plain R hs ha hl
        · exact good_plain R hs ha hl
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · simp only [Option.map_eq_some_iff] at hs
      obtain ⟨ts, hts, h⟩ := hs
      cases h
      cases ha
      exact ⟨e', .nil, rfl, fun r hr => ⟨_, _, rfl, rfl, all_trees R hts F⟩⟩
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r a k h1 h2
      cases h1; cases h2
      split at hs
      · rename_i t n ht hn
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, h⟩ := hs
        cases h
        obtain ⟨vs, y, hv, hy, hh⟩ := holds_nth (holds_tree R ht F) hx
        have : Ir.act F B m fill .get ty tys [Ir.opnd F B e a, Ir.opnd F B e k] = .val (some y) m := by
          change (match Ir.opnd F B e a with
            | .agg vs => match vs[(Ir.opnd F B e k).toInt.toNat]? with
              | some v => Ir.Act.val (some v) m
              | none => .trap .bounds
            | _ => .wrong .stuck) = _
          rw [hv, idx_val hn F e]
          dsimp only
          rw [hy]
        cases this.symm.trans ha
        exact ⟨e', .nil, rfl, fun r' hr => ⟨_, _, rfl, rfl, hh⟩⟩
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r a k b h1 h2
      cases h1; cases h2
      split at hs
      · rename_i t n x ht hn hx
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨y, hy, h⟩ := hs
        cases h
        obtain ⟨vs, hv, hlen, hh⟩ := holds_put (holds_tree R ht F) hy (holds_tree R hx F)
        have : Ir.act F B m fill .set ty tys [Ir.opnd F B e a, Ir.opnd F B e k, Ir.opnd F B e b] =
            .val (some (.agg (vs.set n (Ir.opnd F B e b)))) m := by
          change (match Ir.opnd F B e a with
            | .agg vs => if (Ir.opnd F B e k).toInt.toNat < vs.length then
                Ir.Act.val (some (.agg (vs.set (Ir.opnd F B e k).toInt.toNat (Ir.opnd F B e b)))) m else .trap .bounds
            | _ => .wrong .stuck) = _
          rw [hv, idx_val hn F e]
          exact ite_eq_left hlen
        cases this.symm.trans ha
        exact ⟨e', .nil, rfl, fun r' hr => ⟨_, _, rfl, rfl, hh⟩⟩
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r a b h1 h2
      cases h1; cases h2
      split at hs
      · rename_i p n hp hn
        cases hs
        cases ha
        obtain ⟨e1, h1, h2⟩ := make_val (F := F) (q := r) hk hb R hp hn (fun x hx h => by
          refine one_avoids hav hn x hx ?_
          rw [h]
          exact List.mem_cons_self)
        exact ⟨e1, h1, rfl, fun r' hr => by cases hr; exact ⟨_, _, rfl, rfl, h2⟩⟩
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · rename_i p n ht
        split at hs
        · rename_i hth
          cases hs
          cases ha
          obtain ⟨s, u, hkey, hw⟩ := thin_key hth
          obtain ⟨x, k, hx, h1, h2⟩ := fat_parts (holds_tree R ht F)
          refine ⟨_, do_cast (thin_opaque hkey) h1 .nil, rfl, fun r' hr => ?_⟩
          cases hr
          refine ⟨_, _, rfl, rfl, .one ?_⟩
          rw [ev_set, cast_thin hkey hw]
          change some (Ir.Val.addr x) = some (.addr (Ir.opnd F B e a).word)
          rw [hx]; rfl
        · cases hs
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · rename_i p n ht
        split at hs
        · rename_i hth
          cases hs
          have hh := holds_tree R ht F
          change (match Ir.opnd F B e a with | .fat _ n => Ir.Act.val (some (.int n.toNat)) m | _ => .wrong .stuck) = _ at ha
          generalize Ir.opnd F B e a = x at hh ha
          cases hh with
          | fat h1 h2 =>
            cases ha
            refine ⟨_, do_cast (by rw [(len_key hth).1]; rfl) h2 .nil, rfl, fun r' hr => ?_⟩
            cases hr
            refine ⟨_, _, rfl, rfl, .one ?_⟩
            rw [ev_set, cast_len hth, ← wrap_word]
            congr 2
            simp only [Ir.IT.wrap, Ir.IT.rep, Bool.false_eq_true, false_and, ite_false, Ir.Val.toInt]
            omega
        · cases hs
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · rename_i p n ht
        split at hs
        · cases hs
        · rename_i hkn
          have hkn := known_off (B := B) (by simpa using hkn)
          have hact := cast_act (F := F) (m := m) (fill := fill) (x := Ir.opnd F B e a) hkn
          cases hact.symm.trans ha
          obtain ⟨x, k, hx, h1, h2⟩ := fat_parts (holds_tree R ht F)
          split at hs
          · rename_i hth
            cases hs
            obtain ⟨s, u, hkey, hw⟩ := thin_key hth
            refine ⟨_, do_cast (thin_opaque hkey) h1 .nil, rfl, fun r' hr => ?_⟩
            cases hr
            refine ⟨_, _, rfl, rfl, .one ?_⟩
            rw [ev_set, cast_thin hkey hw, cast_thin hkey hw, hx]
            rfl
          · split at hs
            · rename_i hwd
              cases hs
              obtain ⟨s, u, hkey, hw⟩ := wide_key hwd
              refine ⟨e', .nil, rfl, fun r' hr => ⟨_, _, rfl, rfl, ?_⟩⟩
              have : Ir.Cast.run B.types t .exact (.fat x k) = .fat x k := by
                unfold Ir.Cast.run
                rcases hkey with hkey | hkey <;> simp only [hkey, hw, ite_true]
              rw [hx, this]
              exact .fat h1 h2
            · cases hs
      · exact good_plain R hs ha hl
    · exact good_plain R hs ha hl
  · rename_i hop
    cases hop
    split at hs
    · rename_i r c a b h1 h2
      cases h1; cases h2
      split at hs
      · rename_i c' p n q o hc hp hq
        split at hs
        · rename_i hkn
          cases hs
          have hkn := known_off (B := B) hkn
          have hact : Ir.act F B m fill .select ty tys [Ir.opnd F B e c, Ir.opnd F B e a, Ir.opnd F B e b] =
              .val (some (if (Ir.opnd F B e c).isTrue then Ir.opnd F B e a else Ir.opnd F B e b)) m := by
            cases ty with
            | none =>
              change Ir.act F B m fill .select (some 0) tys _ = _
              exact select_act hkn
            | some t => exact select_act hkn
          cases hact.symm.trans ha
          have h1 := holds_tree R hp F
          have h2 := holds_tree R hq F
          have h3 := ev_one R hc F
          have w1 := one_avoids hav hc
          have w2 := tree_avoids hav hp
          have w3 := tree_avoids hav hq
          simp only [Tree.avoids, Tree.flat, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at w2 w3
          have cut : ∀ {x : Ir.Opnd}, (match x with | .val v => !(written [inst (some (C.name 0 r)) .select (some C.kit.ptr) [c', p, q] [],
              inst (some (C.name 1 r)) .select (some C.kit.len) [c', n, o] []]).contains v | _ => true) = true →
              ∀ y, x = .val y → y ≠ C.name 0 r := by
            rintro x hx y rfl rfl
            simp [written, inst] at hx
          generalize Ir.opnd F B e a = x at h1
          generalize Ir.opnd F B e b = y at h2
          cases h1 with
          | fat p1 p2 =>
            cases h2 with
            | fat q1 q2 =>
              refine ⟨_, do_select h3 p1 q1 (do_select ((ev_unset fun y hy h => w1 y hy (by rw [h]; exact List.mem_cons_self)).trans h3)
                ((ev_unset (cut w2.2)).trans p2) ((ev_unset (cut w3.2)).trans q2) .nil), rfl, fun r' hr => ?_⟩
              cases hr
              refine ⟨_, _, rfl, rfl, ?_⟩
              split
              · exact .fat (by rw [ev_unset (val_ne (name_ne hb (by decide) r)), ev_set]) ev_set
              · exact .fat (by rw [ev_unset (val_ne (name_ne hb (by decide) r)), ev_set]) ev_set
        · cases hs
      · exact good_plain R hs ha hl
    · exact good_plain R hs ha hl
  · exact good_plain R hs ha hl

def Same (F : Ir.Fixed) (B : Ir.Tables) (i : Ir.Inst) (js : List Ir.Inst) (e e' : Ir.Env) (m : Ir.Mem) : Prop :=
  ∃ i', js = [i'] ∧ i'.site = i.site ∧ i'.op ≠ .slot ∧ i.op ≠ .slot ∧ (LoadOk B i e m → LoadOk B i' e' m) ∧
    (∀ fill, Ir.act F B m fill i'.op i'.ty i'.tys (i'.args.map (Ir.opnd F B e')) =
      Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) ∧ (gives i.op = true ∨ quiet i.op = true)

theorem plain_same (R : Rel B.types D e e') (hs : splitPlain B.types D i = some (js, ot)) : Same F B i js e e' m := by
  obtain ⟨as, h1, h0, h2⟩ := plain_shape hs
  have hop : gives i.op = true ∨ quiet i.op = true := by
    rcases h2 with h | h
    · exact .inl h.1
    · exact .inr h.1
  refine ⟨_, h0, rfl, gives_slot hop, gives_slot hop, plain_load R h1, fun fill => ?_, hop⟩
  dsimp only
  rw [all_ones R h1 F]

theorem load_case {t : Ir.Ty} {tys : List (Option Ir.Ty)} {x : Ir.Val} :
    (∃ v, Ir.act F B m fill .load (some t) tys [x] = .val v m) ∨ ∃ w, Ir.act F B m fill .load (some t) tys [x] = .wrong w := by
  rw [load_word]
  unfold Ir.loadAt
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem inst_cases (hs : splitInst B.types C D i = some (js, ot)) (R : Rel B.types D e e') :
    Same F B i js e e' m ∨
      (i.op ≠ .slot ∧ ∀ fill, (∃ v, Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m) ∨
        ∃ w, Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .wrong w) := by
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  unfold splitInst at hs
  split at hs
  · rename_i hop
    cases hop
    unfold splitLoad at hs
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      exact .inr ⟨nofun, fun fill => load_case⟩
    · cases hs
  · rename_i hop
    cases hop
    exact .inr ⟨nofun, fun fill => .inl ⟨_, rfl⟩⟩
  · rename_i hop
    cases hop
    split at hs
    · rename_i r a k h1 h2
      cases h1; cases h2
      split at hs
      · rename_i t n ht hn
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, h⟩ := hs
        cases h
        obtain ⟨vs, y, hv, hy, hh⟩ := holds_nth (holds_tree R ht F) hx
        refine .inr ⟨nofun, fun fill => .inl ⟨some y, ?_⟩⟩
        change (match Ir.opnd F B e a with
            | .agg vs => match vs[(Ir.opnd F B e k).toInt.toNat]? with
              | some v => Ir.Act.val (some v) m
              | none => .trap .bounds
            | _ => .wrong .stuck) = _
        rw [hv, idx_val hn F e]
        dsimp only
        rw [hy]
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r a k b h1 h2
      cases h1; cases h2
      split at hs
      · rename_i t n x ht hn hx
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨y, hy, h⟩ := hs
        cases h
        obtain ⟨vs, hv, hlen, hh⟩ := holds_put (holds_tree R ht F) hy (holds_tree R hx F)
        refine .inr ⟨nofun, fun fill => .inl ⟨some (.agg (vs.set n (Ir.opnd F B e b))), ?_⟩⟩
        change (match Ir.opnd F B e a with
            | .agg vs => if (Ir.opnd F B e k).toInt.toNat < vs.length then
                Ir.Act.val (some (.agg (vs.set (Ir.opnd F B e k).toInt.toNat (Ir.opnd F B e b)))) m else .trap .bounds
            | _ => .wrong .stuck) = _
        rw [hv, idx_val hn F e]
        exact ite_eq_left hlen
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    exact .inr ⟨nofun, fun fill => .inl ⟨_, rfl⟩⟩
  · rename_i hop
    cases hop
    exact .inr ⟨nofun, fun fill => .inl ⟨_, rfl⟩⟩
  · rename_i hop
    cases hop
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · rename_i p n ht
        obtain ⟨x, k, hx, h1, h2⟩ := fat_parts (holds_tree R ht F)
        refine .inr ⟨nofun, fun fill => .inl ⟨some (.int k.toNat), ?_⟩⟩
        change (match Ir.opnd F B e a with | .fat _ n => Ir.Act.val (some (.int n.toNat)) m | _ => .wrong .stuck) = _
        rw [hx]
      · cases hs
    · cases hs
  · rename_i hop
    cases hop
    split at hs
    · rename_i r t a h1 h2 h3
      cases h1; cases h2; cases h3
      split at hs
      · rename_i p n ht
        split at hs
        · cases hs
        · rename_i hkn
          have hkn := known_off (B := B) (by simpa using hkn)
          exact .inr ⟨nofun, fun fill => .inl ⟨_, cast_act hkn⟩⟩
      · exact .inl (plain_same R hs)
    · exact .inl (plain_same R hs)
  · rename_i hop
    cases hop
    split at hs
    · rename_i r c a b h1 h2
      cases h1; cases h2
      split at hs
      · rename_i c' p n q o hc hp hq
        split at hs
        · rename_i hkn
          have hkn := known_off (B := B) hkn
          refine .inr ⟨nofun, fun fill => .inl
            ⟨some (if (Ir.opnd F B e c).isTrue then Ir.opnd F B e a else Ir.opnd F B e b), ?_⟩⟩
          cases ty with
          | none =>
            change Ir.act F B m fill .select (some 0) tys _ = _
            exact select_act hkn
          | some t => exact select_act hkn
        · cases hs
      · exact .inl (plain_same R hs)
    · exact .inl (plain_same R hs)
  · exact .inl (plain_same R hs)

end Inst

end Leaf.Agg

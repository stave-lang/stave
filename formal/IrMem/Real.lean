import IrMem.Goals
set_option autoImplicit false

namespace Ir.Opt.Cases

open Duo (Did inputs)

def capacityMeets (q : FnId) : List Meet := if q = 0 then [first ⟨[(0, 5)], #[], .unreachable⟩] else []

theorem size_narrow : Narrow ty 0 := .int (s := false) (w := .size) rfl rfl

theorem val_set (e : Env) (r x : Vid) (v : Val) : (e.set (some r) (some v)).val x = if r = x then v else e.val x := by
  unfold Env.val Env.set
  simp [Std.TreeMap.getD_insert]

theorem set_same (e : Env) (r : Vid) (v : Val) : (e.set (some r) (some v)).val r = v := by rw [val_set]; exact ite_eq_left rfl

macro "look1" : tactic => `(tactic| (dsimp only [ins, field, loadAt, Frame.after]; rw [val_set]))
macro "look2" : tactic => `(tactic| (dsimp only [ins, field, loadAt, Frame.after]; rw [val_set, val_set]))

theorem capacityIn_fine (W : World) : Fine W capacityIn := Wf.fine (Wf.good_ok (by decide +kernel)) W
theorem capacityOut_fine (W : World) : Fine W capacityOut := Wf.fine (Wf.good_ok (by decide +kernel)) W

theorem act_field (F : Fixed) (r a : Vid) (n : Mem) (fill : Raw) (x : Val) :
    act F tab n fill (field r a 3 5 1).op (field r a 3 5 1).ty (field r a 3 5 1).tys [x] = .val (some (.addr (x.word + 8))) n := rfl

theorem act_shift (F : Fixed) (r a : Vid) (n : Mem) (fill : Raw) (as : List Val) :
    act F tab n fill (ins r (.arith .shr) 0 [.val a, num 2 0] [0, 0]).op (ins r (.arith .shr) 0 [.val a, num 2 0] [0, 0]).ty
      (ins r (.arith .shr) 0 [.val a, num 2 0] [0, 0]).tys as =
    match Arith.run (IT.mk false 64) .shr (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt with
    | .ok z => .val (some (.int z)) n
    | .trap k => .trap k := rfl

theorem did_field {W : World} {r a : Vid} {n n' : Mem} {x : Val} {v : Option Val} (h : Did W tab (field r a 3 5 1) [x] n v n') :
    v = some (.addr (x.word + 8)) ∧ n' = n := by
  cases h with
  | val e => rw [act_field] at e; cases e; exact ⟨rfl, rfl⟩
  | ask e => rw [act_field] at e; cases e

theorem same_act {F : Fixed} {i j : Inst} {as bs : List Val} (h : as = bs) (m : Mem) (fill : Raw) (h1 : i.op = j.op) (h2 : i.ty = j.ty)
    (h3 : i.tys = j.tys) : act F tab m fill i.op i.ty i.tys as = act F tab m fill j.op j.ty j.tys bs := by rw [h, h1, h2, h3]

section
variable {W : World} {n m : Mem} {env fnv : Env} {ss ts : List Region} {d d' : Dest}

abbrev K (W : World) : Duo := (pass W capacityIn capacityOut capacityMeets).duo

theorem saneK (W : World) : (K W).Sane := ⟨capacityIn_fine W, capacityOut_fine W, rfl⟩

theorem capacity_end (h1 : env.val 6 = fnv.val 4) : (K W).Goal 2 true true [⟨0, 0, 6, env, ss, d⟩] ⟨0, 0, 4, fnv, ts, d'⟩ n m :=
  Duo.Goal.ret (k := 0) (saneK W) (a := some (.val 6)) (b := some (.val 4)) rfl rfl (congrArg some h1)

theorem capacity_wrap (h1 : env.val 2 = fnv.val 2) (h2 : env.val 5 = fnv.val 3) :
    (K W).Goal 4 true true [⟨0, 0, 5, env, ss, d⟩] ⟨0, 0, 3, fnv, ts, d'⟩ n m := by
  refine Duo.Goal.both (k := 2) (saneK W) (a := ins 6 (.total .subWrap) 0 [.val 2, .val 5] [0, 0])
    (b := ins 4 (.total .subWrap) 0 [.val 2, .val 3] [0, 0]) rfl rfl nofun nofun
    (fun m fill => same_act (show [env.val 2, env.val 5] = [fnv.val 2, fnv.val 3] by rw [h1, h2]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  obtain ⟨z, rfl⟩ : ∃ z, v = some z := by
    cases a with
    | val e => cases e; exact ⟨_, rfl⟩
    | ask e => cases e
  exact capacity_end (by look2; rfl)

theorem capacity_shift (h1 : env.val 2 = fnv.val 2) (h2 : env.val 4 = fnv.val 2) :
    (K W).Goal 6 true true [⟨0, 0, 4, env, ss, d⟩] ⟨0, 0, 2, fnv, ts, d'⟩ n m := by
  refine Duo.Goal.both (k := 4) (saneK W) (a := ins 5 (.arith .shr) 0 [.val 4, num 2 0] [0, 0])
    (b := ins 3 (.arith .shr) 0 [.val 2, num 2 0] [0, 0]) rfl rfl nofun nofun
    (fun m fill => same_act (show [env.val 4, .int 2] = [fnv.val 2, .int 2] by rw [h2]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  obtain ⟨z, rfl⟩ : ∃ z, v = some z := by
    cases a with
    | val e => replace e := (act_shift _ _ _ _ _ _).symm.trans e; split at e <;> cases e; exact ⟨_, rfl⟩
    | ask e => replace e := (act_shift _ _ _ _ _ _).symm.trans e; split at e <;> cases e
  exact capacity_wrap (by look2; exact h1) (by look2; rfl)

theorem capacity_again (h1 : env.val 2 = fnv.val 2) (h : Reads ty n ((env.val 0).word + 8) 0 (fnv.val 2)) :
    (K W).Goal 8 true true [⟨0, 0, 2, env, ss, d⟩] ⟨0, 0, 2, fnv, ts, d'⟩ n m := by
  obtain ⟨fill, hload⟩ := h.give size_narrow
  refine Duo.Goal.skipIn (k := 7) (a := field 3 0 3 5 1) (fill := fun _ => 0) rfl nofun (act_field _ _ _ _ _ _) ?_
  refine Duo.Goal.skipIn (k := 6) (a := loadAt 4 3 0 3) (v := some (fnv.val 2)) (fill := fill) rfl nofun ?_
    (capacity_shift (by look2; exact h1) (by look1; rfl))
  rw [show (loadAt 4 3 0 3).op = .load from rfl, act_load]
  show Ir.loadAt ty n fill (Env.val _ 3).word 0 = _
  look1
  exact hload

theorem capacity_load (h1 : env.val 1 = .addr ((env.val 0).word + 8)) (h2 : fnv.val 1 = env.val 1) :
    (K W).Goal 10 true true [⟨0, 0, 1, env, ss, d⟩] ⟨0, 0, 1, fnv, ts, d'⟩ n m := by
  refine Duo.Goal.both (k := 8) (saneK W) (a := loadAt 2 1 0 3) (b := loadAt 2 1 0 3) rfl rfl nofun nofun
    (fun m fill => same_act (show [env.val 1] = [fnv.val 1] by rw [h2]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  obtain ⟨rfl, z, rfl, known⟩ := Did.reads rfl a
  refine capacity_again (by look2; rfl) ?_
  look2
  change Reads ty _ (env.val 1).word 0 z at known
  rw [h1] at known
  exact known

end

theorem capacity_walk (W : World) : Walks W capacityIn capacityOut capacityMeets 12 := by
  refine ⟨fun q x hx f g n m hq hr => ?_⟩
  unfold capacityMeets at hx
  split at hx
  · subst hq
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨fn, blk, pos, env, slots, d⟩ := f
    obtain ⟨gn, clk, qos, fnv, tlots, d'⟩ := g
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := hr
    dsimp only [first] at *
    subst h1 h2 h3 h4 h5 h6
    rename_i e
    subst e
    have hp : env.val 0 = fnv.val 0 := h7 (0, .val 0) (by simp)
    refine Duo.Goal.both (k := 10) (saneK W) (a := field 1 0 3 5 1) (b := field 1 0 3 5 1) rfl rfl nofun nofun
      (fun m fill => same_act (show [env.val 0] = [fnv.val 0] by rw [hp]) m fill rfl rfl rfl) rfl (.inl rfl)
      (act_calm rfl _ _ · · _ _ _) fun v1 n1 m1 a1 _ _ _ _ => ?_
    obtain ⟨rfl, _⟩ := did_field a1
    exact capacity_load (by look2; rfl) (by look2; rfl)
  · cases hx

theorem capacity_refines (W : World) : Refines W capacityIn capacityOut := by
  refine refines (capacityIn_fine W) (capacityOut_fine W) rfl (fun q => ?_) (capacity_walk W)
  match q with
  | 0 => exact .inr (.inr ⟨rfl, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩)
  | q + 1 => exact .inl ⟨rfl, rfl⟩


theorem same_self (v : Val) : v.same v = true := by cases v <;> simp [Val.same]

theorem act_more (F : Fixed) (r : Vid) (n : Mem) (fill : Raw) (as : List Val) :
    act F tab n fill (ins r (.arith .add) 2 [.val 0, num 1 2] [2, 2]).op (ins r (.arith .add) 2 [.val 0, num 1 2] [2, 2]).ty
      (ins r (.arith .add) 2 [.val 0, num 1 2] [2, 2]).tys as =
    match Arith.run (IT.mk false 32) .add (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt with
    | .ok z => .val (some (.int z)) n
    | .trap k => .trap k := rfl

def unequalMeets (q : FnId) : List Meet := if q = 0 then [first ⟨[(0, 2)], #[], .unreachable⟩] else []

theorem unequalIn_fine (W : World) : Fine W unequalIn := Wf.fine (Wf.good_ok (by decide +kernel)) W
theorem unequalOut_fine (W : World) : Fine W unequalOut := Wf.fine (Wf.good_ok (by decide +kernel)) W

theorem unequal_walk (W : World) : Walks W unequalIn unequalOut unequalMeets 12 := by
  refine ⟨fun q x hx f g n m hq hr => ?_⟩
  unfold unequalMeets at hx
  split at hx
  · subst hq
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨fn, blk, pos, env, slots, d⟩ := f
    obtain ⟨gn, clk, qos, fnv, tlots, d'⟩ := g
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := hr
    dsimp only [first] at *
    subst h1 h2 h3 h4 h5 h6
    rename_i e
    subst e
    have hp : env.val 0 = fnv.val 0 := h7 (0, .val 0) (by simp)
    have sane : ((pass W unequalIn unequalOut unequalMeets).duo).Sane := ⟨unequalIn_fine W, unequalOut_fine W, rfl⟩
    refine Duo.Goal.skipIn (k := 11) (a := ins 1 (.total .ne) 1 [.val 0, .val 0] [2, 2]) (v := some (.bool false)) (fill := fun _ => 0) rfl nofun ?_ ?_
    · show Act.val (some (.bool (!(env.val 0).same (env.val 0)))) n = _
      rw [same_self]; rfl
    refine Duo.Goal.jumpIn (k := 10) (e := .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩) (t := ⟨2, []⟩) rfl ?_ fun b hb => ?_
    · exact congrArg (fun v : Val => some (if v.isTrue then (⟨1, []⟩ : Target) else ⟨2, []⟩))
        ((val_set env 1 1 (.bool false)).trans rfl)
    cases hb
    refine Duo.Goal.both (k := 8) sane (a := ins 2 (.arith .add) 2 [.val 0, num 1 2] [2, 2])
      (b := ins 1 (.arith .add) 2 [.val 0, num 1 2] [2, 2]) rfl rfl nofun nofun
      (fun m fill => same_act (show [Env.val _ 0, .int 1] = [fnv.val 0, .int 1] by
        rw [← hp]; exact congrArg (fun x => [x, .int 1]) ((val_set _ _ _ _).trans rfl)) m fill rfl rfl rfl) rfl (.inl rfl)
      (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
    refine (Duo.Goal.ret (k := 0) sane (a := some (.val 2)) (b := some (.val 1)) rfl rfl ?_).at_least (by omega)
    obtain ⟨z, rfl⟩ : ∃ z, v = some z := by
      cases a with
      | val e => replace e := (act_more _ _ _ _ _).symm.trans e; split at e <;> cases e; exact ⟨_, rfl⟩
      | ask e => replace e := (act_more _ _ _ _ _).symm.trans e; split at e <;> cases e
    exact congrArg some ((set_same _ 2 z).trans (set_same fnv 1 z).symm)
  · cases hx

theorem unequal_refines (W : World) : Refines W unequalIn unequalOut := by
  refine refines (unequalIn_fine W) (unequalOut_fine W) rfl (fun q => ?_) (unequal_walk W)
  match q with
  | 0 => exact .inr (.inr ⟨rfl, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩)
  | q + 1 => exact .inl ⟨rfl, rfl⟩

end Ir.Opt.Cases

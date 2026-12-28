import IrMem.Real
set_option autoImplicit false

namespace Ir.Opt.Cases

open Duo (Did)

theorem capIn_fine (W : World) : Fine W capIn := Wf.fine (Wf.good_ok (by decide +kernel)) W
theorem capOut_fine (W : World) : Fine W capOut := Wf.fine (Wf.good_ok (by decide +kernel)) W

def capOnce : List Told := [{ res := 1, op := .arith .mul, ty := 0, args := [.val 0, num 2 0], tys := [some 0, some 0] },
  { res := 2, op := .arith .add, ty := 0, args := [.val 1, num 2 0], tys := [some 0, some 0] }]

def capWalk (q : FnId) : List Meet :=
  if q = 0 then [first ⟨[(0, 0)], #[], .unreachable⟩, { a := 2, b := 2, names := [(0, .val 0), (1, .val 4)], told := capOnce }] else []

theorem act_two (o : Arith) (F : Fixed) (n : Mem) (fill : Raw) (x y : Val) :
    act F tab n fill (.arith o) (some 0) [some 0, some 0] [x, y] =
      match o.run ⟨false, 64⟩ x.toInt y.toInt with | .ok z => .val (some (.int z)) n | .trap k => .trap k := rfl

def Is (F : Fixed) (o : Arith) (x y : Val) : Prop := got F tab (.arith o) (some 0) [some 0, some 0] [x, .int 2] = .val (some y)

theorem Is.act {F : Fixed} {o : Arith} {x y : Val} (h : Is F o x y) (n : Mem) (fill : Raw) :
    act F tab n fill (.arith o) (some 0) [some 0, some 0] [x, .int 2] = .val (some y) n := by
  rw [act_pure rfl, show got F tab (.arith o) (some 0) [some 0, some 0] [x, .int 2] = _ from h]; rfl

theorem did_two {W : World} {i : Inst} {o : Arith} {n n' : Mem} {x : Val} {v : Option Val} (h : Did W tab i [x, .int 2] n v n')
    (h1 : i.op = .arith o) (h2 : i.ty = some 0) (h3 : i.tys = [some 0, some 0]) : ∃ z, v = some z ∧ Is W.toFixed o x z := by
  cases h with
  | val e =>
    rw [h1, h2, h3, act_two] at e
    split at e <;> cases e
    rename_i z hz
    exact ⟨_, rfl, by unfold Is got; rw [act_two, hz]⟩
  | ask e => rw [h1, h2, h3, act_two] at e; split at e <;> cases e

def less (x y : Val) : Val := Total.run ty 1 0 .lt x y

theorem act_below (F : Fixed) (n : Mem) (fill : Raw) (x y : Val) :
    act F tab n fill (.total .lt) (some 1) [some 0, some 0] [x, y] = .val (some (less x y)) n := rfl

theorem did_below {W : World} {r : Vid} {a b : Opnd} {n n' : Mem} {x y : Val} {v : Option Val} (h : Did W tab (below r a b) [x, y] n v n') :
    v = some (less x y) := by
  cases h with
  | val e => cases (act_below _ _ _ _ _).symm.trans e; rfl
  | ask e => cases (act_below _ _ _ _ _).symm.trans e

section
variable {W : World} {n m : Mem} {env fnv : Env} {ss ts : List Region} {d d' : Dest}

abbrev L (W : World) : Duo := (pass W capIn capOut capWalk).duo

theorem saneL (W : World) : (L W).Sane := ⟨capIn_fine W, capOut_fine W, rfl⟩

structure Loop (W : World) (env fnv : Env) : Prop where
  zero : env.val 0 = fnv.val 0
  one : env.val 1 = fnv.val 4
  mul : Is W.toFixed .mul (fnv.val 0) (fnv.val 1)
  add : Is W.toFixed .add (fnv.val 1) (fnv.val 2)

theorem set_other (e : Env) {r x : Vid} (v : Val) (h : r ≠ x) : (e.set (some r) (some v)).val x = e.val x := (val_set e r x v).trans (ite_eq_right h)

theorem Loop.inn (h : Loop W env fnv) {r : Vid} (h0 : r ≠ 0) (h1 : r ≠ 1) (v : Val) : Loop W (env.set (some r) (some v)) fnv :=
  ⟨(set_other _ v h0).trans h.zero, (set_other _ v h1).trans h.one, h.mul, h.add⟩

theorem Loop.out (h : Loop W env fnv) {r : Vid} (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ 2) (h4 : r ≠ 4) (v : Val) :
    Loop W env (fnv.set (some r) (some v)) := by
  refine ⟨h.zero.trans (set_other _ v h0).symm, h.one.trans (set_other _ v h4).symm, ?_, ?_⟩
  · rw [set_other _ v h0, set_other _ v h1]; exact h.mul
  · rw [set_other _ v h1, set_other _ v h2]; exact h.add

theorem Loop.turn (h : Loop W env fnv) (v : Val) : Loop W (env.set (some 1) (some v)) (fnv.set (some 4) (some v)) := by
  refine ⟨?_, (set_same _ _ _).trans (set_same _ _ _).symm, ?_, ?_⟩
  · rw [set_other _ v (by decide), set_other _ v (by decide)]; exact h.zero
  · rw [set_other _ v (by decide), set_other _ v (by decide)]; exact h.mul
  · rw [set_other _ v (by decide), set_other _ v (by decide)]; exact h.add

theorem cap_cut (h : Loop W env fnv) {k : Nat} : (L W).Goal k true true [⟨0, 2, 0, env, ss, d⟩] ⟨0, 2, 0, fnv, ss, d'⟩ n m := by
  refine Duo.Goal.cut (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun k hk => (by cases hk)⟩)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.zero
    · exact h.one
  · intro k hk; cases hk
  · intro k hk
    simp only [capOnce, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact h.mul
    · exact h.add

theorem cap_end (h : env.val 1 = fnv.val 7) : (L W).Goal 2 true true [⟨0, 3, 0, env, ss, d⟩] ⟨0, 3, 0, fnv, ts, d'⟩ n m :=
  Duo.Goal.ret (k := 0) (saneL W) (a := some (.val 1)) (b := some (.val 7)) rfl rfl (congrArg some h)

theorem cap_test (h : Loop W env fnv) (e : env.val 4 = fnv.val 5) :
    (L W).Goal 4 true true [⟨0, 1, 3, env, ss, d⟩] ⟨0, 1, 1, fnv, ss, d'⟩ n m := by
  refine Duo.Goal.fork (env.val 4) (fun c => ?_) fun c => ?_
  · refine Duo.Goal.jumpIn (k := 3) (e := .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩) (t := ⟨2, []⟩) rfl ?_ fun b hb => ?_
    · show some (if (env.val 4).isTrue then _ else _) = _; rw [c]; rfl
    cases hb
    refine Duo.Goal.jumpOut (k := 2) (e := .cbr (.val 5) ⟨2, []⟩ ⟨3, [.val 4]⟩) (t := ⟨2, []⟩) rfl ?_ rfl (cap_cut h)
    show some (if (fnv.val 5).isTrue then _ else _) = _; rw [← e, c]; rfl
  · refine Duo.Goal.jumpIn (k := 3) (e := .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩) (t := ⟨3, []⟩) rfl ?_ fun b hb => ?_
    · show some (if (env.val 4).isTrue then _ else _) = _; rw [c]; rfl
    cases hb
    refine Duo.Goal.jumpOut (k := 2) (e := .cbr (.val 5) ⟨2, []⟩ ⟨3, [.val 4]⟩) (t := ⟨3, [.val 4]⟩) rfl ?_ rfl (cap_end ?_)
    · show some (if (fnv.val 5).isTrue then _ else _) = _; rw [← e, c]; rfl
    · exact h.one.trans (set_same fnv 7 (fnv.val 4)).symm

theorem cap_head (h : Loop W env fnv) : (L W).Goal 8 true true [⟨0, 1, 0, env, ss, d⟩] ⟨0, 1, 0, fnv, ss, d'⟩ n m := by
  refine Duo.Goal.skipIn (k := 7) (a := twice 2 (.val 0) 98192) (v := some (fnv.val 1)) (fill := fun _ => 0) rfl nofun
    ((congrArg (fun x => act W.toFixed tab n _ (.arith .mul) (some 0) [some 0, some 0] [x, .int 2]) h.zero).trans (h.mul.act _ _)) ?_
  refine Duo.Goal.skipIn (k := 6) (a := plusTwo 3 (.val 2)) (v := some (fnv.val 2)) (fill := fun _ => 0) rfl nofun
    ((congrArg (fun x => act W.toFixed tab n _ (.arith .add) (some 0) [some 0, some 0] [x, .int 2]) (set_same env 2 (fnv.val 1))).trans
      (h.add.act _ _)) ?_
  have next := (h.inn (r := 2) (by decide) (by decide) (fnv.val 1)).inn (r := 3) (by decide) (by decide) (fnv.val 2)
  have e3 := set_same (env.set (some 2) (some (fnv.val 1))) 3 (fnv.val 2)
  refine Duo.Goal.both (k := 4) (saneL W) (a := below 4 (.val 1) (.val 3)) (b := below 5 (.val 4) (.val 2)) rfl rfl nofun nofun
    (fun m fill => same_act (congr (congrArg (fun x y => [x, y]) next.one) e3) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  obtain rfl := did_below a
  exact cap_test ((next.inn (by decide) (by decide) _).out (by decide) (by decide) (by decide) (by decide) _)
    ((set_same _ 4 _).trans (set_same _ 5 _).symm)

theorem cap_body (h : Loop W env fnv) : (L W).Goal 12 false false [⟨0, 2, 0, env, ss, d⟩] ⟨0, 2, 0, fnv, ss, d'⟩ n m := by
  refine Duo.Goal.both (k := 10) (saneL W) (a := twice 5 (.val 1) 98194) (b := twice 6 (.val 4) 98194) rfl rfl nofun nofun
    (fun m fill => same_act (show [env.val 1, .int 2] = [fnv.val 4, .int 2] by rw [h.one]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  replace a : Did W tab (twice 5 (.val 1) 98194) [env.val 1, .int 2] _ v n := a
  obtain ⟨z, rfl, _⟩ := did_two (o := .mul) a rfl rfl rfl
  refine Duo.Goal.jumpIn (k := 9) (e := .br ⟨1, [.val 5]⟩) (t := ⟨1, [.val 5]⟩) rfl rfl fun b hb => ?_
  cases hb
  have next := (h.inn (r := 5) (by decide) (by decide) z).out (r := 6) (by decide) (by decide) (by decide) (by decide) z
  refine Duo.Goal.jumpOut (k := 8) (e := .br ⟨1, [.val 6]⟩) (t := ⟨1, [.val 6]⟩) rfl rfl rfl ?_
  have e5 : (env.set (some 5) (some z)).val 5 = z := set_same _ _ _
  have e6 : (fnv.set (some 6) (some z)).val 6 = z := set_same _ _ _
  show (L W).Goal 8 true true [⟨0, 1, 0, (env.set (some 5) (some z)).set (some 1) (some ((env.set (some 5) (some z)).val 5)), ss, d⟩]
    ⟨0, 1, 0, (fnv.set (some 6) (some z)).set (some 4) (some ((fnv.set (some 6) (some z)).val 6)), ss, d'⟩ n m
  rw [e5, e6]
  exact cap_head (next.turn z)

theorem cap_entry (h : env.val 0 = fnv.val 0) : (L W).Goal 16 false false [⟨0, 0, 0, env, ss, d⟩] ⟨0, 0, 0, fnv, ss, d'⟩ n m := by
  refine Duo.Goal.jumpIn (k := 15) (e := .br ⟨1, [num 16 0]⟩) (t := ⟨1, [num 16 0]⟩) rfl rfl fun b hb => ?_
  cases hb
  have a0 : (env.set (some 1) (some (.int 16))).val 0 = fnv.val 0 := (set_other _ _ (by decide)).trans h
  show (L W).Goal 15 true false [⟨0, 1, 0, env.set (some 1) (some (.int 16)), ss, d⟩] ⟨0, 0, 0, fnv, ss, d'⟩ n m
  refine Duo.Goal.both (k := 13) (saneL W) (a := twice 2 (.val 0) 98192) (b := twice 1 (.val 0) 98192) rfl rfl nofun nofun
    (fun m fill => same_act (show [(env.set (some 1) (some (.int 16))).val 0, .int 2] = [fnv.val 0, .int 2] by rw [a0]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  replace a : Did W tab (twice 2 (.val 0) 98192) [(env.set (some 1) (some (.int 16))).val 0, .int 2] _ v n := a
  obtain ⟨y, rfl, hy⟩ := did_two (o := .mul) a rfl rfl rfl
  replace hy : Is W.toFixed .mul (fnv.val 0) y := a0 ▸ hy
  show (L W).Goal 13 true true [⟨0, 1, 1, (env.set (some 1) (some (.int 16))).set (some 2) (some y), ss, d⟩]
    ⟨0, 0, 1, fnv.set (some 1) (some y), ss, d'⟩ n m
  refine Duo.Goal.both (k := 11) (saneL W) (a := plusTwo 3 (.val 2)) (b := plusTwo 2 (.val 1)) rfl rfl nofun nofun
    (fun m fill => same_act (show [((env.set (some 1) (some (.int 16))).set (some 2) (some y)).val 2, .int 2] = [(fnv.set (some 1) (some y)).val 1, .int 2] by
        rw [set_same, set_same]) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  replace a : Did W tab (plusTwo 3 (.val 2)) [((env.set (some 1) (some (.int 16))).set (some 2) (some y)).val 2, .int 2] _ v n := a
  obtain ⟨z, rfl, hz⟩ := did_two (o := .add) a rfl rfl rfl
  replace hz : Is W.toFixed .add y z := set_same (env.set (some 1) (some (.int 16))) 2 y ▸ hz
  let e := ((env.set (some 1) (some (.int 16))).set (some 2) (some y)).set (some 3) (some z)
  let f := (fnv.set (some 1) (some y)).set (some 2) (some z)
  have b1 : e.val 1 = .int 16 := (set_other _ _ (by decide)).trans ((set_other _ _ (by decide)).trans (set_same _ _ _))
  have b0 : e.val 0 = f.val 0 := (set_other _ _ (by decide)).trans ((set_other _ _ (by decide)).trans
    (a0.trans ((set_other _ _ (by decide)).trans (set_other _ _ (by decide))).symm))
  have b3 : e.val 3 = f.val 2 := (set_same _ _ _).trans (set_same _ _ _).symm
  have c0 : f.val 0 = fnv.val 0 := (set_other _ _ (by decide)).trans (set_other _ _ (by decide))
  have c1 : f.val 1 = y := (set_other _ _ (by decide)).trans (set_same _ _ _)
  have c2 : f.val 2 = z := set_same _ _ _
  show (L W).Goal 11 true true [⟨0, 1, 2, e, ss, d⟩] ⟨0, 0, 2, f, ss, d'⟩ n m
  refine Duo.Goal.both (k := 9) (saneL W) (a := below 4 (.val 1) (.val 3)) (b := below 3 (num 16 0) (.val 2)) rfl rfl nofun nofun
    (fun m fill => same_act (congr (congrArg (fun x y => [x, y]) b1) b3) m fill rfl rfl rfl) rfl (.inl rfl)
    (act_calm rfl _ _ · · _ _ _) fun v n m a _ _ _ _ => ?_
  obtain rfl := did_below a
  clear_value e f
  show (L W).Goal 9 true true [⟨0, 1, 3, e.set (some 4) (some (less (e.val 1) (e.val 3))), ss, d⟩]
    ⟨0, 0, 3, f.set (some 3) (some (less (e.val 1) (e.val 3))), ss, d'⟩ n m
  rw [b1, b3]
  generalize hc : less (.int 16) (f.val 2) = c
  have start : Loop W (e.set (some 4) (some c)) ((f.set (some 3) (some c)).set (some 4) (some (.int 16))) := by
    refine ⟨?_, (set_other _ _ (by decide)).trans (b1.trans (set_same _ _ _).symm), ?_, ?_⟩
    · rw [set_other _ _ (by decide), set_other _ _ (by decide), set_other _ _ (by decide)]; exact b0
    · rw [set_other _ _ (by decide), set_other _ _ (by decide), set_other _ _ (by decide), set_other _ _ (by decide), c0, c1]; exact hy
    · rw [set_other _ _ (by decide), set_other _ _ (by decide), set_other _ _ (by decide), set_other _ _ (by decide), c1, c2]; exact hz
  have e4 : (e.set (some 4) (some c)).val 4 = c := set_same _ _ _
  have f3 : (f.set (some 3) (some c)).val 3 = c := set_same _ _ _
  refine Duo.Goal.fork c (fun t => ?_) fun t => ?_
  · refine Duo.Goal.jumpOut (k := 8) (e := .cbr (.val 3) ⟨4, []⟩ ⟨3, [num 16 0]⟩) (t := ⟨4, []⟩) rfl ?_ rfl ?_
    · show some (if (Env.val _ 3).isTrue then _ else _) = _; rw [f3, t]; rfl
    refine Duo.Goal.jumpOut (k := 7) (e := .br ⟨1, [num 16 0]⟩) (t := ⟨1, [num 16 0]⟩) rfl rfl rfl ?_
    show (L W).Goal 7 true true [⟨0, 1, 3, e.set (some 4) (some c), ss, d⟩]
      ⟨0, 1, 0, (f.set (some 3) (some c)).set (some 4) (some (.int 16)), ss, d'⟩ n m
    refine Duo.Goal.skipOut (k := 6) (b := below 5 (.val 4) (.val 2)) (v := some c) rfl nofun (fun fill => ?_) ?_
    · refine (act_below _ _ _ _ _).trans (congrArg (fun v => Act.val (some v) _) (Eq.trans ?_ hc))
      show less (((f.set (some 3) (some c)).set (some 4) (some (.int 16))).val 4) (((f.set (some 3) (some c)).set (some 4) (some (.int 16))).val 2) = _
      rw [set_same, set_other _ _ (by decide), set_other _ _ (by decide)]
    exact (cap_test (start.out (by decide) (by decide) (by decide) (by decide) c) (e4.trans (set_same _ 5 c).symm)).at_least (by omega)
  · refine Duo.Goal.jumpIn (k := 8) (e := .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩) (t := ⟨3, []⟩) rfl ?_ fun b hb => ?_
    · show some (if (Env.val _ 4).isTrue then _ else _) = _; rw [e4, t]; rfl
    cases hb
    refine Duo.Goal.jumpOut (k := 7) (e := .cbr (.val 3) ⟨4, []⟩ ⟨3, [num 16 0]⟩) (t := ⟨3, [num 16 0]⟩) rfl ?_ rfl ?_
    · show some (if (Env.val _ 3).isTrue then _ else _) = _; rw [f3, t]; rfl
    exact (cap_end ((set_other _ _ (by decide)).trans (b1.trans (set_same _ 7 (.int 16)).symm))).at_least (by omega)

end

theorem cap_walk (W : World) : Walks W capIn capOut capWalk 16 := by
  refine ⟨fun q x hx f g n m hq hr => ?_⟩
  unfold capWalk at hx
  split at hx
  · rename_i e
    subst hq
    obtain ⟨fn, blk, pos, env, slots, d⟩ := f
    obtain ⟨gn, clk, qos, fnv, tlots, d'⟩ := g
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h8⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · dsimp only [first] at *
      subst h1 h2 h3 h4 h5 h6 e
      exact cap_entry (h7 (0, .val 0) (by simp))
    · dsimp only at *
      subst h1 h2 h3 h4 h5 h6 e
      exact (cap_body ⟨h7 (0, .val 0) (by simp), h7 (1, .val 4) (by simp), h8 _ (.head _), h8 _ (.tail _ (.head _))⟩).at_least (by omega)
  · cases hx

theorem cap_refines (W : World) : Refines W capIn capOut := by
  refine refines (capIn_fine W) (capOut_fine W) rfl (fun q => ?_) (cap_walk W)
  match q with
  | 0 => exact .inr (.inr ⟨rfl, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩)
  | q + 1 => exact .inl ⟨rfl, rfl⟩

end Ir.Opt.Cases

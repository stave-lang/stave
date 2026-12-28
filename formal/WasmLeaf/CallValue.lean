import WasmLeaf.CallTable

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region Dest)
open Leaf (Contract Goes Reach Moves Turn Called AtCall)

inductive Cls
  | int | bool | addr | fat | code | bits (n : Nat) | agg
deriving DecidableEq, Repr

def cls (T : Types) (t : Ty) : Option Cls :=
  match T.key t with
  | .int _ _ | .char => some .int
  | .bool => some .bool
  | .ref _ u | .ptr _ u => some (if T.wide u then .fat else .addr)
  | .fn _ _ _ => some .code
  | .float w => some (.bits w.bytes)
  | .vec _ _ | .mask _ _ => some (.bits (T.lay t).size)
  | .array _ _ | .tuple _ | .adt _ _ => some .agg
  | .str | .slice _ _ => none

def clsV : Val → Cls
  | .int _ => .int | .bool _ => .bool | .addr _ => .addr | .fat _ _ => .fat | .code _ _ => .code
  | .bits bs => .bits bs.length | .agg _ | .enm _ _ => .agg

theorem has_cls {T : Types} : ∀ {n : Nat} {t : Ty} {v : Val}, T.has n t v = true → cls T t = some (clsV v)
  | 0, _, _, h => nomatch h
  | n + 1, t, v, h => by
    unfold Types.has at h
    unfold cls
    split at h
    all_goals first
      | (cases h; done)
      | (rename_i e; rw [e]; rfl)
      | (rename_i e; rw [e]; dsimp only; rw [ite_eq_left h]; rfl)
      | (rename_i e; rw [e]; dsimp only; rw [ite_eq_right (by simpa using h)]; rfl)
      | (rename_i e; rw [e]; dsimp only; rw [← eq_of_beq h]; rfl)
      | (rename_i e; rw [e]; dsimp only; rw [Bool.and_eq_true] at h; rw [← eq_of_beq h.1]; rfl)

theorem Args.cls {P : Prog} {T : Types} {g : Wasm.Memory} {top : Nat} : ∀ {ts : List Ty} {as : List Val} {vs : List Wasm.Value},
    Args P T g top ts as vs → ts.map (WasmLeaf.cls T) = as.map fun v => some (clsV v)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => (h : False).elim
  | _ :: _, [], _, h => (h : False).elim
  | t :: ts, v :: as, vs, h => by
    obtain ⟨p, q, _, h1, _, h2⟩ := (h : ∃ p q, vs = p ++ q ∧ Rep T g t v p ∧ Apart P T top t p ∧ Args P T g top ts as q)
    rw [List.map_cons, List.map_cons, Args.cls h2, has_cls h1.1]

def clash (T : Types) : List Ty → List (Option Cls) → Bool
  | [], _ => false
  | _ :: _, [] => true
  | t :: ts, c :: cs => decide (cls T t ≠ c) || clash T ts cs

theorem takes_clash {T : Types} : ∀ {ts : List Ty} {as : List Val}, Ir.takes T ts as = true →
    clash T ts (as.map fun v => some (clsV v)) = false
  | [], _, _ => rfl
  | _ :: _, [], h => nomatch h
  | t :: ts, v :: as, h => by
    rw [Ir.takes, Bool.and_eq_true] at h
    rw [List.map_cons, clash, takes_clash h.2, has_cls h.1]
    simp

def seen (P : Prog) (M : Ir.Module) (ps : List Ty) (ret : Option Ty) (ty : Nat) (g : FnId) (n : Nat) : Bool :=
  decide (n < P.mod.tableSize) && decide (n < 2 ^ 32) && match P.mod.slot n, M.head? g, P.fn g with
  | some w', some h, some w => decide (h.ret = ret) && callee P M g w && (P.mod.sig? w').isSome && decide (P.mod.types[ty]? = P.mod.sig? w') &&
    ((decide (h.params = ps) && thunk P w w') ||
      (decide (w = w') && match h.params.getLast? with
        | some t => decide (h.params = ps ++ [t]) && decide (shape M.tab.types t = .int64)
        | none => false))
  | _, _, _ => false

def barred (M : Ir.Module) (ps : List Ty) (ret : Option Ty) (g : FnId) : Bool :=
  match M.head? g with
  | none => true
  | some h => (ret.isSome && decide (h.ret ≠ ret)) || clash M.tab.types h.params (ps.map (cls M.tab.types) ++ [some .addr])

def siteFor (P : Prog) (M : Ir.Module) (ps : List Ty) (ret : Option Ty) (ty : Nat) (g : FnId) : Bool :=
  match P.slots g with
  | none => true
  | some n => ((M.body? g).isSome && barred M ps ret g) || seen P M ps ret ty g n

def takenBy (P : Prog) (M : Ir.Module) : List FnId := (List.range M.fns.size).filter fun g => (P.slots g).isSome

def siteOk (P : Prog) (M : Ir.Module) (ps : List Ty) (ret : Option Ty) (ty : Nat) : Bool := (takenBy P M).all (siteFor P M ps ret ty)

theorem taken_mem {P : Prog} {M : Ir.Module} {g : FnId} {G : Ir.Fn} (h : M.fn? g = some G) {n : Nat} (hs : P.slots g = some n) :
    g ∈ takenBy P M := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, by rw [hs]; rfl⟩
  unfold Ir.Module.fn? at h
  refine Nat.lt_of_not_le fun hz => ?_
  rw [Array.getElem?_eq_none hz] at h
  cases h

theorem ir_value {W : World} {M : Ir.Module} {fr : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {b : Ir.Block} {i : Ir.Inst}
    {o : Ir.Opnd} {os : List Ir.Opnd} {fv e : BitVec 64} (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i)
    (ho : i.op = .callInd) (ha : i.args = o :: os) (hv : Ir.opnd W.toFixed M.tab fr.env o = .code fv e) :
    (∃ w, Ir.Ends W M ⟨fr :: rest, m⟩ [] (.wrong w)) ∨ ∃ g G, W.fnAt fv = some g ∧ M.fn? g = some G ∧
      (G.body.isSome = true → Ir.takes M.tab.types G.head.params (os.map (Ir.opnd W.toFixed M.tab fr.env) ++ [.addr e]) = true ∧
        (i.ty.isSome = true → G.head.ret = i.ty) ∧
        AtCall W.toFixed M ⟨fr :: rest, m⟩ g (os.map (Ir.opnd W.toFixed M.tab fr.env) ++ [.addr e]) (Ir.dest i.res false)
          (fr.after none none :: rest)) := by
  let as := os.map (Ir.opnd W.toFixed M.tab fr.env) ++ [Val.addr e]
  have hne : i.op ≠ .slot := by rw [ho]; exact fun e => nomatch e
  have hact : ∀ fill, Ir.act W.toFixed M.tab m fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fr.env)) =
      match W.fnAt fv with | some g => .call g as false | none => .wrong .badFn := by
    intro fill
    rw [ho, ha, List.map_cons, hv]
    rfl
  have bad : ∀ w, (∀ c, Ir.stepInst W.toFixed M c fr rest m i = .fin (.wrong w)) →
      ∃ w, Ir.Ends W M ⟨fr :: rest, m⟩ [] (.wrong w) := by
    intro w h
    refine ⟨w, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
    unfold Ir.step
    dsimp only
    rw [hb]
    dsimp only
    rw [hi]
    exact h _
  cases hg : W.fnAt fv with
  | none =>
    rw [hg] at hact
    refine .inl (bad .badFn fun c => ?_)
    unfold Ir.stepInst
    rw [ite_eq_right hne, hact]
    rfl
  | some g =>
    rw [hg] at hact
    cases hG : M.fn? g with
    | none =>
      refine .inl ⟨.badFn, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
      unfold Ir.step
      dsimp only
      rw [hb]
      dsimp only
      rw [hi]
      dsimp only
      unfold Ir.stepInst
      rw [ite_eq_right hne, hact]
      unfold Ir.stepAct
      dsimp only
      rw [hG]
      rfl
    | some G =>
      cases hB : G.body with
      | none => exact .inr ⟨g, G, rfl, hG, fun h => by rw [hB] at h; cases h⟩
      | some bs =>
        by_cases hfit : G.head.fits M.tab.types as (Ir.wants i false) = true
        · refine .inr ⟨g, G, rfl, hG, fun _ => ?_⟩
          have h1 := hfit
          unfold Ir.Head.fits at h1
          rw [Bool.and_eq_true, Bool.or_eq_true] at h1
          refine ⟨h1.1, fun h2 => ?_, Leaf.atCall_of hb hi hne hact hG (by rw [hB]; rfl) hfit⟩
          rcases h1.2 with h3 | h3
          · unfold Ir.wants at h3
            cases ht : i.ty with
            | none => rw [ht] at h2; cases h2
            | some t => rw [ht] at h3; cases h3
          · exact eq_of_beq h3
        · refine .inl ⟨.badFn, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
          unfold Ir.step
          dsimp only
          rw [hb]
          dsimp only
          rw [hi]
          dsimp only
          unfold Ir.stepInst
          rw [ite_eq_right hne, hact]
          unfold Ir.stepAct
          dsimp only
          rw [hG]
          dsimp only
          rw [hB]
          dsimp only
          rw [ite_eq_right hfit]
          rfl

theorem small_trunc {n : Nat} (h : n < 2 ^ 32) : ((BitVec.ofNat 64 n).setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem turn_value {P : Prog} {M : Ir.Module} {f : FnId} {args : List Val} {own : List Region} {m0 m : Mem} {a0 a a1 : Wasm.State}
    {W : World} {calls : FnId → List FnId} {R : Ir.State → Wasm.State → Prop} {s : Ir.State} {fi : Ir.Frame} {b : Ir.Block} {i : Ir.Inst}
    {o : Ir.Opnd} {os : List Ir.Opnd} {fv e : BitVec 64} {ps : List Ty} {ty : Nat} {fr : Wasm.Frame} {rest : List Wasm.Frame}
    {vs st : List Wasm.Value} (hP : Placed P W) (E : Enter P M f args m0 a0) (hr : Ir.Runs W M s [] ⟨[fi], m⟩) (hf : fi.fn = f)
    (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) (ho : i.op = .callInd) (ha : i.args = o :: os)
    (hv : Ir.opnd W.toFixed M.tab fi.env o = .code fv e) (hm : Reach (contract P M) a1 a) (K : Keeps P M f own m0 a0 m a)
    (hl : a.left = a0.left) (hA : At P a fr rest (.callIndirect ty))
    (hs : fr.stack = .i32 (fv.setWidth 32) :: .i64 e :: (vs.reverse ++ st)) (hk : siteOk P M ps i.ty ty = true)
    (hcalls : ∀ g ∈ takenBy P M, g ∈ calls f)
    (hargs : if byArea M.tab.types i.ty then
        ∃ out xs, vs = .i64 out :: xs ∧ Args P M.tab.types a.mem (sp a) ps (os.map (Ir.opnd W.toFixed M.tab fi.env)) xs
      else Args P M.tab.types a.mem (sp a) ps (os.map (Ir.opnd W.toFixed M.tab fi.env)) vs)
    (hout : ∀ g h, M.head? g = some h → h.ret = i.ty → ∀ vs' x, vs'[0]? = vs[0]? → OutAt M g vs' x →
      (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false)
    (hR : ∀ g h vs' v m' b, M.head? g = some h → h.ret = i.ty → (vs' = vs ∨ vs' = vs ++ [.i64 e]) →
      Back P M f g own m0 a0 m a fr rest vs' st v m' b → R ⟨[{ fi.after none none with env := Ir.give (fi.after none none).env (Ir.dest i.res false) v }], m'⟩ b) :
    Turn (sized P M 2) W M calls f args m0 a0 (Late (sized P M 2) R) s a1 := by
  let as := os.map (Ir.opnd W.toFixed M.tab fi.env)
  rcases ir_value (rest := []) (m := m) hb hi ho ha hv with ⟨w, h1⟩ | ⟨g, G, h1, h2, h3⟩
  · exact .wrong (C := sized P M 2) w a (h1.pre hr) (goes_sized hm)
  obtain ⟨n, h4, rfl⟩ := hP.back fv g h1
  have h5 : siteFor P M ps i.ty ty g = true := List.all_eq_true.mp hk g (taken_mem h2 h4)
  have hh : M.head? g = some G.head := by unfold Ir.Module.head?; rw [h2]; rfl
  have hin := hcalls g (taken_mem h2 h4)
  have hcls : ∃ xs, Args P M.tab.types a.mem (sp a) ps as xs := by
    by_cases hz : byArea M.tab.types i.ty = true
    · rw [ite_eq_left hz] at hargs
      obtain ⟨_, xs, _, k⟩ := hargs
      exact ⟨xs, k⟩
    · rw [ite_eq_right hz] at hargs
      exact ⟨vs, hargs⟩
  obtain ⟨_, hx⟩ := hcls
  unfold siteFor at h5
  rw [h4] at h5
  dsimp only at h5
  rw [Bool.or_eq_true] at h5
  have hbar : G.body.isSome = true → barred M ps i.ty g = false := by
    intro hz
    obtain ⟨k1, k2, _⟩ := h3 hz
    unfold barred
    rw [hh]
    dsimp only
    have k3 := takes_clash k1
    rw [List.map_append, ← Args.cls hx] at k3
    have k3 : clash M.tab.types G.head.params (ps.map (cls M.tab.types) ++ [some .addr]) = false := k3
    rw [k3, Bool.or_false]
    cases hq : i.ty with
    | none => rfl
    | some t => rw [k2 (by rw [hq]; rfl), hq]; simp
  have hseen : seen P M ps i.ty ty g n = true := by
    rcases h5 with h5 | h5
    · rw [Bool.and_eq_true] at h5
      have hz : G.body.isSome = true := by
        have h6 := h5.1
        unfold Ir.Module.body? at h6
        rw [h2] at h6
        exact h6
      rw [hbar hz] at h5
      cases h5.2
    · exact h5
  unfold seen at hseen
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hseen
  obtain ⟨⟨k1, k2⟩, k3⟩ := hseen
  split at k3
  case h_2 => cases k3
  rename_i w' h w e1 e2 e3
  rw [hh] at e2
  cases e2
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k3
  obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := k3
  obtain ⟨h', b0, t, c, C⟩ := callee_sound q2
  have hq : h' = G.head := Option.some.inj (C.head.symm.trans hh)
  subst hq
  have hbody : G.body.isSome = true := by
    have h6 := C.block
    unfold Ir.Module.block? Ir.Module.body? at h6
    rw [h2] at h6
    cases hz : G.body with
    | none => simp [hz] at h6
    | some _ => rfl
  obtain ⟨p1, p2, p3⟩ := h3 hbody
  have hn : (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n := small_trunc k2
  obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp q3
  have hS : Slot P.mod ty w' (BitVec.setWidth 32 (BitVec.ofNat 64 n)) :=
    ⟨by rw [hn]; exact k1, by rw [hn]; exact e1, ⟨tw, q4.trans htw, htw⟩⟩
  rcases q5 with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · obtain ⟨t0, t', c', T⟩ := thunk_sound r2
    have hsent : Sent P M.tab.types a.mem (sp a) G.head as vs := by
      unfold Sent
      rw [q1, r1]
      exact hargs
    have hlen : ps.length = as.length := by
      have := congrArg List.length (Args.cls hx)
      simpa using this
    have hb0 : b0.params.length = as.length := by
      have := congrArg List.length C.params
      rw [List.length_map, r1] at this
      omega
    have ht : Ir.ArgsOk M g as := by
      refine ⟨G.head, hh, by rw [r1]; exact hlen, ?_⟩
      have h6 : Ir.takes M.tab.types G.head.params as = true := by
        have : ∀ (ts : List Ty) (xs : List Val), ts.length ≤ xs.length → Ir.takes M.tab.types ts (xs ++ [.addr e]) = true →
            Ir.takes M.tab.types ts xs = true := by
          intro ts
          induction ts with
          | nil => intro _ _ _; rfl
          | cons t ts ih =>
            intro xs h7 h8
            cases xs with
            | nil => cases h7
            | cons x xs =>
              rw [List.cons_append, Ir.takes, Bool.and_eq_true] at h8
              rw [Ir.takes, Bool.and_eq_true]
              exact ⟨h8.1, ih xs (Nat.le_of_succ_le_succ h7) h8.2⟩
        exact this _ _ (by rw [r1]; exact Nat.le_of_eq hlen) p1
      exact takes_ok h6 (by rw [r1]; exact hlen)
    have S : Sends P M f g as m a0 a vs := C.sends hsent ht (hout g G.head hh q1 vs · rfl)
    refine turn_of (d := Ir.dest i.res false) (fi := fi.after none none) (J := fun v m' b' => ∃ d, Reach (contract P M) b' d ∧
      Back P M f g own m0 a0 m a fr rest vs st v m' d) E hr (atCall_drop p3 C.block (Nat.le_of_eq hb0)) hf hin hm
      (thunk_here E K hl S C hsent T hA hS hs) ?_
    rintro v m' b' ⟨d, d1, d2⟩
    exact ⟨d, goes_sized d1, hR g G.head vs v m' d hh q1 (.inl rfl) d2⟩
  · subst r1
    split at r2
    case h_2 => cases r2
    rename_i t1 e4
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at r2
    obtain ⟨r2, r3⟩ := r2
    have hlen : ps.length = as.length := by
      have := congrArg List.length (Args.cls hx)
      simpa using this
    have hlen' : G.head.params.length = (as ++ [Val.addr e]).length := by rw [r2, List.length_append, List.length_append, hlen]; rfl
    have hok := takes_ok p1 hlen'
    have ht1 : M.tab.types.ok t1 (.addr e) := hok ps.length t1 (.addr e) (by rw [r2]; simp) (by
      show (as ++ [Val.addr e])[ps.length]? = _
      rw [hlen]; simp)
    have hrep : Rep M.tab.types a.mem t1 (.addr e) [.i64 e] := ⟨ht1, by rw [r3]; rfl⟩
    have hap : Apart P M.tab.types (sp a) t1 [.i64 e] := fun x hz => by rw [r3] at hz; cases hz
    have hsent : Sent P M.tab.types a.mem (sp a) G.head (as ++ [.addr e]) (vs ++ [.i64 e]) := by
      unfold Sent
      rw [q1, r2]
      by_cases hz : byArea M.tab.types i.ty = true
      · rw [ite_eq_left hz] at hargs ⊢
        obtain ⟨out, xs, rfl, k⟩ := hargs
        exact ⟨out, xs ++ [.i64 e], rfl, k.snoc hrep hap⟩
      · rw [ite_eq_right hz] at hargs ⊢
        exact hargs.snoc hrep hap
    have S : Sends P M f g (as ++ [.addr e]) m a0 a (vs ++ [.i64 e]) := by
      refine C.sends hsent ⟨G.head, hh, hlen', hok⟩ fun x hx => ?_
      obtain ⟨h7, o7, j1, j2, j3, j4⟩ := hx
      rw [hh] at j1
      cases j1
      rw [q1] at j2
      rw [ite_eq_left j2] at hargs
      obtain ⟨out, xs, rfl, _⟩ := hargs
      exact hout g G.head hh q1 _ x rfl ⟨G.head, o7, hh, by rw [q1]; exact j2, j3, j4⟩
    obtain ⟨new, T⟩ := C.target hsent
    have hs' : fr.stack = .i32 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) :: ((vs ++ [Wasm.Value.i64 e]).reverse ++ st) := by
      rw [hs, List.reverse_append]; rfl
    refine turn_of (d := Ir.dest i.res false) (fi := fi.after none none) (J := fun v m' b' =>
      Back P M f g own m0 a0 m a fr rest (vs ++ [.i64 e]) st v m' b') E hr p3 hf hin hm ?_ ?_
    · rcases call_by E K hl S C.fn hA.ask T.body (step_indirect hA hS T hs') with h8 | ⟨b', h8, h9, h10, h11, h12⟩
      · exact .inl ⟨a, .here (C := contract P M) _, h8⟩
      · exact .inr ⟨b', .inl ⟨b', h8, .here (C := contract P M) _⟩, h9, h10, by omega, h12⟩
    · exact fun v m' b' B => .now (hR g G.head _ v m' b' hh q1 (.inr rfl) B)

end WasmLeaf

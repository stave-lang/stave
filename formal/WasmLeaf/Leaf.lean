import WasmLeaf.Frame

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Body)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World Lay)

def guessWith (n : Nat) (ls : List Lay) : Nat × List Nat :=
  ls.foldl (fun (r : Nat × List Nat) l =>
    let a := max l.align 1
    let o := (r.1 + a - 1) / a * a
    (o + max l.size 1, o :: r.2)) (n, [])

def guessOffs (ls : List Lay) : List Nat := (guessWith 0 ls).2.reverse

def aggs (T : Types) (cs : Array Ir.Block) : List (Ir.Vid × Lay) :=
  let big := fun (r : Ir.Vid) (t : Ty) => match T.key t with
    | .array _ _ | .tuple _ | .adt _ _ => if (T.lay t).size = 0 then none else some (r, T.lay t)
    | _ => none
  let l := cs.toList.zipIdx.flatMap fun b => (if b.2 = 0 then [] else b.1.params.filterMap fun p => big p.1 p.2) ++
    b.1.insts.toList.filterMap fun i => match i.res, i.ty with
      | some r, some t => big r t
      | _, _ => none
  l.mergeSort fun a b => a.1 ≤ b.1

def roomsOf (T : Types) (cs : Array Ir.Block) (body : Body) : List (Ir.Vid × Nat) :=
  match Pro.find body.code, cs[0]? with
  | some p, some b =>
    let vs := aggs T cs
    let os := (guessWith (guessWith 0 (Ir.slotLays T b)).1 (vs.map (·.2))).2.reverse
    (vs.zip os).map fun q => (q.1.1, p.F.toNat - q.2)
  | _, _ => []

def unitOf (P : Prog) (M : Ir.Module) (f : Ir.FnId) (cap : Nat) (z : Bool) : Option Unit' :=
  match P.fn f, M.head? f, M.body? f with
  | some w, some hd, some cs => match P.mod.body? w, P.mod.sig? w with
    | some body, some t => some ⟨P, M, cs, hd, body, w, t.results.length, cap, z, roomsOf M.tab.types cs body⟩
    | _, _ => none
  | _, _, _ => none

def thin (T : Types) (t : Ty) : Bool := match T.key t with
  | .ref _ u => match T.key u with | .slice e _ => 0 < (T.lay e).size | _ => false
  | _ => false

def Shorts (T : Types) : List Ty → List Val → Prop
  | t :: ts, x :: xs => (thin T t = true → ∀ p n, x = .fat p n → n.toNat < 2 ^ 32) ∧ Shorts T ts xs
  | _, _ => True

def Short (M : Ir.Module) (f : Ir.FnId) (args : List Val) : Prop := ∀ h, M.head? f = some h → Shorts M.tab.types h.params args

def trimSV (z : Bool) (T : Types) (t : Ty) (n : Nat) (sh : Sh) : List SV :=
  if z = true ∧ thin T t = true ∧ sh = .fat then [⟨.i64, .atom n⟩, ⟨.i64, .low (.atom (n + 1))⟩] else paramSV n sh.tys

def argsP (z : Bool) (T : Types) : Nat → List Ty → Option (List Arg × List SV)
  | _, [] => some ([], [])
  | n, t :: ts => match kind T t with
    | none => none
    | some sh => (argsP z T (n + sh.tys.length) ts).map fun r => ((sh, trimSV z T t n sh) :: r.1, trimSV z T t n sh ++ r.2)

theorem trim_is {z : Bool} {T : Types} {t : Ty} {θ : Env} {sh : Sh} {x : Val} {n : Nat} (h : Is θ sh x (paramSV n sh.tys))
    (hz : z = true → thin T t = true → ∀ p n, x = .fat p n → n.toNat < 2 ^ 32) :
    Is θ sh x (trimSV z T t n sh) ∧ (trimSV z T t n sh).map (val θ) = (paramSV n sh.tys).map (val θ) := by
  unfold trimSV
  split
  · rename_i hc
    obtain ⟨c1, c2, rfl⟩ := hc
    obtain ⟨p, k, a, b, rfl, h2, h3, h4⟩ := h
    cases h2
    have hk := hz c1 c2 p k rfl
    have e : eval θ (.low (.atom (n + 1))) = eval θ (.atom (n + 1)) := by
      refine BitVec.eq_of_toNat_eq ?_
      have h4 : eval θ (.atom (n + 1)) = k := h4
      show (up (lo (eval θ (.atom (n + 1))))).toNat = _
      rw [h4]
      unfold up lo
      simp only [BitVec.toNat_setWidth]
      omega
    refine ⟨⟨p, k, _, _, rfl, rfl, h3, e.trans h4⟩, ?_⟩
    show [val θ _, val θ _] = [val θ _, val θ _]
    congr 2
    unfold val
    dsimp only [svAtom]
    rw [e]
  · exact ⟨h, rfl⟩

theorem Atoms.split {θ : Env} : ∀ {p q : List Value} {n : Nat}, Atoms θ n (p ++ q) → Atoms θ n p ∧ Atoms θ (n + p.length) q := by
  intro p
  induction p with
  | nil => intro q n h; exact ⟨trivial, h⟩
  | cons v p ih =>
    intro q n h
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    rw [List.length_cons, show n + (p.length + 1) = n + 1 + p.length by omega]
    exact h2

theorem paramSV_len : ∀ (l : List ValTy) (n : Nat), (paramSV n l).length = l.length := by
  intro l
  induction l with
  | nil => intro n; rfl
  | cons t l ih => intro n; simp [paramSV, ih]

theorem argsP_ok {P : Prog} {T : Types} {g : Memory} {top : Nat} {θ : Env} : ∀ {ts : List Ty} {xs : List Val} {vs : List Value} {n : Nat}
    {r : List Arg × List SV} {z : Bool}, argsP z T n ts = some r → Args P T g top ts xs vs → (z = true → Shorts T ts xs) → Atoms θ n vs → Ars θ r.1 xs ∧ r.2.map (val θ) = vs := by
  intro ts
  induction ts with
  | nil =>
    intro xs vs n r z h hx _ _
    cases h
    cases xs with
    | nil => cases hx; exact ⟨trivial, rfl⟩
    | cons x xs => exact hx.elim
  | cons t ts ih =>
    intro xs vs n r z h hx hz ha
    cases xs with
    | nil => exact hx.elim
    | cons x xs =>
      obtain ⟨p, q, rfl, h1, _, h2⟩ := hx
      unfold argsP at h
      split at h
      · cases h
      · rename_i sh hk
        obtain ⟨r', h3, h4⟩ := Option.map_eq_some_iff.mp h
        cases h4
        obtain ⟨ha1, ha2⟩ := ha.split
        obtain ⟨h5, h6⟩ := rep_is hk h1 ha1
        obtain ⟨h9, h10⟩ := trim_is (z := z) (T := T) (t := t) h5 fun k => (hz k).1
        have hl : p.length = sh.tys.length := by rw [← h6, List.length_map, paramSV_len]
        rw [hl] at ha2
        obtain ⟨h7, h8⟩ := ih h3 h2 (fun k => (hz k).2) ha2
        exact ⟨⟨h9, h7⟩, by rw [List.map_append, h10, h6, h8]⟩

def zeros (b : Body) : List SV := b.locals.flatMap fun p => List.replicate p.1 ⟨p.2, .const 0⟩

theorem zeros_val (θ : Env) (b : Body) : (zeros b).map (val θ) = b.locals.flatMap fun p => List.replicate p.1 p.2.zero := by
  unfold zeros
  rw [List.map_flatMap]
  congr 1
  funext p
  rw [List.map_replicate]
  rcases p with ⟨n, t⟩
  cases t <;> rfl

def plainSym (U : Unit') (b : Ir.Block) (r : List Arg × List SV) : Sym :=
  { at_ := .run 0 0, env := bindP b.params r.1 [], pc := 0, locals := r.2 ++ zeros U.body, stack := [], labels := [],
    sp := .low (.atom 0), slots := [], pend := [], ver := 0, facts := [], mapd := [], im := false, wm := false }

def startArgs (z : Bool) (T : Types) (hd : Ir.Head) : Option (List Arg × List SV) :=
  if byArea T hd.ret then (argsP z T 2 hd.params).map fun r => (r.1, ⟨.i64, .atom 1⟩ :: r.2) else argsP z T 1 hd.params

structure Start where
  S : Sym
  pro : Option (Pro × Arm × List Nat)

def slotT (F : BitVec 32) (o : Nat) : Tm :=
  mkAdd .i64 (mkBin .i32 .sub (.low (.atom 0)) (.const (up F))) (.const (BitVec.ofNat 64 o))

def proFacts (p : Pro) : List Fact :=
  [(mkRel .i32 .ltU (.low (.atom 0)) (.const (up p.F)), false),
   (mkRel .i32 .ltU (mkBin .i32 .sub (.low (.atom 0)) (.const (up p.F))) (.const (up p.G)), false)] ++
  (if p.F.toNat + p.G.toNat < 2 ^ 32 then [(.rel .i32 .ltU (.low (.atom 0)) (.const (up (p.F + p.G))), false)] else [])

def Pro.fine (P : Prog) (w cap : Nat) (p : Pro) (m : Arm) (body : Body) (n : Nat) (ls : List Lay) (os : List Nat) : Prop :=
  p.holds body.code n ∧ m.holds P body.code ∧ (body.span 10).isSome = true ∧ p.F.toNat % 16 = 0 ∧ slotsFit p.F.toNat ls os = true ∧
    p.G.toNat ≤ P.floor w ∧ p.F.toNat ≤ P.need w ∧ P.lo ≤ p.G.toNat ∧ cap ≤ P.lo ∧ 0 < p.F.toNat

instance (P : Prog) (w cap : Nat) (p : Pro) (m : Arm) (body : Body) (n : Nat) (ls : List Lay) (os : List Nat) :
    Decidable (p.fine P w cap m body n ls os) := by unfold Pro.fine; infer_instance

def entryOf (U : Unit') (guess : List Lay → List Nat) : Option Start :=
  match U.cs[0]?, startArgs U.trim U.M.tab.types U.hd with
  | some b, some r =>
      let S := plainSym U b r
      let ls := Ir.slotLays U.M.tab.types b
      let plain := if ls = [] then some ⟨S, none⟩ else none
      match Pro.find U.body.code with
      | none => plain
      | some p =>
        let m := Arm.find U.body.code
        let os := guess ls
        if p.fine U.P U.w U.cap m U.body S.locals.length ls os then
          some ⟨{ S with slots := os.map (slotT p.F), facts := proFacts p }, some (p, m, os)⟩
        else plain
  | _, _ => none

def env0 (a0 : Wasm.State) (vs : List Value) : Env :=
  ⟨fun n => match n with | 0 => BitVec.ofNat 64 (sp a0) | n + 1 => (vs.map bitsV).getD n 0, fun _ => a0.mem⟩

theorem env0_atoms (a0 : Wasm.State) (vs : List Value) : Atoms (env0 a0 vs) 1 vs := by
  have key : ∀ (q p : List Value), vs = p ++ q → Atoms (env0 a0 vs) (p.length + 1) q := by
    intro q
    induction q with
    | nil => intro p _; trivial
    | cons v q ih =>
      intro p h
      refine ⟨?_, ?_⟩
      · show (vs.map bitsV).getD p.length 0 = _
        rw [h, List.map_append, List.map_cons]
        simp [List.getD]
      · have := ih (p ++ [v]) (by rw [h]; simp)
        simpa using this
  exact key vs [] rfl

theorem startArgs_ok {P : Prog} {T : Types} {hd : Ir.Head} {a0 : Wasm.State} {args : List Val} {vs : List Value} {r : List Arg × List SV}
    {z : Bool} (h : startArgs z T hd = some r) (hz : z = true → Shorts T hd.params args)
    (h9 : if byArea T hd.ret then ∃ out as, vs = .i64 out :: as ∧ Args P T a0.mem (sp a0) hd.params args as
      else Args P T a0.mem (sp a0) hd.params args vs) :
    Ars (env0 a0 vs) r.1 args ∧ r.2.map (val (env0 a0 vs)) = vs ∧
      (byArea T hd.ret = true → ∃ as, vs = .i64 ((env0 a0 vs).atom 1) :: as) := by
  unfold startArgs at h
  split at h
  · rename_i e
    rw [e] at h9
    simp only [ite_true] at h9
    obtain ⟨out, as, rfl, h9⟩ := h9
    obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
    subst h2
    obtain ⟨p1, p2⟩ := argsP_ok h1 h9 hz (env0_atoms a0 (.i64 out :: as)).2
    refine ⟨p1, ?_, fun _ => ⟨as, rfl⟩⟩
    rw [List.map_cons, p2]
    rfl
  · rename_i e
    rw [ite_eq_right e] at h9
    obtain ⟨p1, p2⟩ := argsP_ok h h9 hz (env0_atoms a0 vs)
    exact ⟨p1, p2, fun k => absurd k e⟩

theorem slotT_eval {a0 : Wasm.State} {vs : List Value} {F : BitVec 32} {o : Nat} (h : F.toNat ≤ sp a0) (h2 : sp a0 < 2 ^ 32) :
    eval (env0 a0 vs) (slotT F o) = BitVec.ofNat 64 (sp a0 - F.toNat + o) := by
  unfold slotT
  rw [mkAdd_eval, mkBin_eval]
  simp only [binV, tot, IntBin.eval, eval, env0, lo_up]
  apply BitVec.eq_of_toNat_eq
  have := F.isLt
  rw [BitVec.toNat_add, up_toNat, BitVec.toNat_sub, lo_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem place_sizes : ∀ {ls : List Lay} {bs : List W64} {l rs : List Region}, Ir.place ls bs l = some rs → rs.map (·.size) = ls.map (·.size) := by
  intro ls
  induction ls with
  | nil => intro bs l rs h; cases bs <;> cases h; rfl
  | cons a ls ih =>
    intro bs l rs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      unfold Ir.place at h
      dsimp only at h
      split at h
      · obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.mp h
        subst h2
        rw [List.map_cons, List.map_cons, ih h1]
      · cases h

theorem proFacts_ok {a0 : Wasm.State} {vs : List Value} {p : Pro} (h : p.F.toNat + p.G.toNat ≤ sp a0) (h2 : sp a0 < 2 ^ 32) :
    Holds (env0 a0 vs) (proFacts p) := by
  have key : ∀ (x y : BitVec 32), ¬ x.toNat < y.toNat → ((relV .i32 .ltU (up x) (up y) ≠ 0) ↔ false = true) := by
    intro x y hxy
    rw [relV_ne]
    simp only [lo_up, ultN, hxy, Bool.false_eq_true]
  have e0 : up (lo (BitVec.ofNat 64 (sp a0))) = up (BitVec.ofNat 32 (sp a0)) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [lo_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hF := p.F.isLt
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  case inr =>
    split at hf
    · rename_i hs
      cases List.mem_singleton.mp hf
      dsimp only
      simp only [eval, env0]
      rw [e0]
      exact key _ _ (by rw [BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
    · cases hf
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only
    rw [mkRel_eval]
    simp only [eval, env0]
    rw [e0]
    exact key _ _ (by rw [BitVec.toNat_ofNat]; omega)
  · rcases List.mem_cons.mp hf with rfl | hf
    · dsimp only
      rw [mkRel_eval, mkBin_eval]
      simp only [binV, tot, IntBin.eval, eval, env0, lo_up]
      exact key _ _ (by rw [BitVec.toNat_sub, lo_toNat, BitVec.toNat_ofNat]; omega)
    · cases hf

def Tall (M : Ir.Module) (f : Ir.FnId) (a : Wasm.State) (m : Mem) : Prop := High a m ∧ ∀ x, OutArea M f a x → sp a ≤ x.toNat

def Room (M : Ir.Module) (f : Ir.FnId) (st : Start) (cap : Nat) (a : Wasm.State) (m : Mem) : Prop :=
  (st.pro = none ∧ cap = 0) ∨ Tall M f a m

theorem entry_rel {P : Prog} {W : World} {M : Ir.Module} {f : Ir.FnId} {cap : Nat} {z : Bool} {U : Unit'} (hU : unitOf P M f cap z = some U)
    (hP : P.Ok) (hQ : Path.Quiet P) (hU' : Path.Mute W) (hW : Placed P W) {guess : List Lay → List Nat} {E : Start} (hE : entryOf U guess = some E)
    (hcap : cap ≤ P.lo) {args : List Val} {m0 : Mem} {a0 : Wasm.State} (he : Enter P M f args m0 a0) (hl : Room M f E cap a0 m0) (hz : z = true → Short M f args) :
    (∃ c s0, Ir.start M c f args m0 = some s0 ∧ Fault P a0) ∨
    ∃ (C : Ctx), C.P = P ∧ C.W = W ∧ C.M = M ∧ C.f = f ∧ C.m0 = m0 ∧ C.a0 = a0 ∧ Fits' C U ∧ C.Ok ∧
      ∃ c s0, Ir.start M c f args m0 = some s0 ∧ ∃ θ, Rel C θ E.S s0 a0 := by
  obtain ⟨h, b, w, fr, caller, rest, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := he.head
  obtain ⟨v, gs, hg⟩ := he.stack
  have hsp : sp a0 = v.toNat := by unfold sp Wasm.State.sp?; rw [hg]; rfl
  have hv := v.isLt
  unfold unitOf at hU
  rw [h6, h1] at hU
  split at hU
  · rename_i w' hd cs e1 e2 e3
    cases e1; cases e2
    split at hU
    · rename_i body t e4 e5
      cases hU
      unfold entryOf at hE
      have h2' : cs[0]? = some b := by unfold Ir.Module.block? at h2; rw [e3] at h2; exact h2
      dsimp only at hE
      rw [h2'] at hE
      split at hE
      · rename_i b' r e6 e7
        cases e6
        · have hact : fr = ⟨w, 0, t.results.length, vs ++ (body.locals.flatMap fun p => List.replicate p.1 p.2.zero), [], []⟩ := by
            unfold Wasm.Module.activation at h8
            rw [e4, e5] at h8
            cases h8; rfl
          obtain ⟨p1, p2, p3⟩ := startArgs_ok e7 (fun k => hz k _ h1) h9
          have hloc : (r.2 ++ zeros body).map (val (env0 a0 vs)) = vs ++ (body.locals.flatMap fun p => List.replicate p.1 p.2.zero) := by
            rw [List.map_append, p2, zeros_val]
          have hlen : ¬ args.length < b.params.length := by
            obtain ⟨h', q1, q2, _⟩ := he.typed
            rw [h1] at q1; cases q1
            have := congrArg List.length h5
            rw [List.length_map] at this
            omega
          have begin_ : ∀ {ch : Ir.Choice} {rs : List Region}, Ir.place (Ir.slotLays M.tab.types b) ch.slots m0.live = some rs →
              Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ := by
            intro ch rs hp
            unfold Ir.start Ir.enter
            rw [h2]
            dsimp only
            rw [ite_eq_right hlen, hp]
          have fit : ∀ {rs : List Region} {sl : List Tm} {fs : List Fact} {ch : Ir.Choice},
              Ir.place (Ir.slotLays M.tab.types b) ch.slots m0.live = some rs →
              (∀ r ∈ rs, P.lo ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ sp a0) → rs.Pairwise (fun a b => a.apart b = true) →
              (∀ q ∈ m0.live, ∀ r ∈ rs, r.apart q = true) → ((∀ r ∈ m0.live, ∀ x : W64, r.has x 1 = true → cap ≤ x.toNat) ∧
                ∀ x, OutArea M f a0 x → cap ≤ x.toNat) →
              sl.map (eval (env0 a0 vs)) = rs.map (·.base) → Holds (env0 a0 vs) fs →
              ∃ (C : Ctx), C.P = P ∧ C.W = W ∧ C.M = M ∧ C.f = f ∧ C.m0 = m0 ∧ C.a0 = a0 ∧ Fits' C ⟨P, M, cs, h, body, w, t.results.length, cap, z, roomsOf M.tab.types cs body⟩ ∧ C.Ok ∧
                ∃ c s0, Ir.start M c f args m0 = some s0 ∧ ∃ θ, Rel C θ
                  { plainSym ⟨P, M, cs, h, body, w, t.results.length, cap, z, roomsOf M.tab.types cs body⟩ b r with slots := sl, facts := fs } s0 a0 := by
            intro rs sl fs ch q1 q2 q3 q4 q5 q6 q7
            let C : Ctx := ⟨P, W, M, f, w, t.results.length, cap, rs, m0, a0, caller, rest, gs, h, (env0 a0 vs).atom 1⟩
            have hC : C.Ok := by
              refine ⟨hW, hP, hQ, he.mem.size.2, ?_, ?_, he.mem, ?_, ?_, h1, ⟨fr, h7, fun k => ?_⟩, hU', he.high, fun cs' b' g1 g2 => ?_, fun x hx => ?_⟩
              · intro q hq x hx
                rcases List.mem_append.mp hq with hq | hq
                · have := q2 q hq
                  rw [has_iff] at hx
                  show cap ≤ _
                  omega
                · exact q5.1 q hq x hx
              · intro q hq x hx
                have := q2 q hq
                rw [has_iff] at hx
                show P.lo ≤ _ ∧ _ < sp a0
                omega
              · intro q hq hq2
                have := q4 q hq q hq2
                unfold Region.apart at this
                rw [Bool.and_eq_true, bne_iff_ne] at this
                exact this.1 rfl
              · show a0.globals = _
                rw [hg, hsp]
                congr 2
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat]
                exact (Nat.mod_eq_of_lt v.isLt).symm
              · obtain ⟨as, has⟩ := p3 k
                rw [hact]
                dsimp only
                rw [has]
                rfl
              · cases e3.symm.trans g1
                cases h2'.symm.trans g2
                exact place_sizes q1
              · obtain ⟨g1, g2, g3⟩ := he.out x hx
                exact ⟨g1, fun hb => absurd hb.2 (Nat.not_lt.mpr g2), g3, q5.2 x hx⟩
            refine ⟨C, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, e3, rfl, e4, rfl, rfl, rfl⟩, hC, ch, _, begin_ q1, env0 a0 vs, ?_⟩
            refine ⟨?_, ?_, ?_, rfl, rfl, q6, ?_, q7, fun x hx => (nomatch hx), ⟨rfl, rfl⟩, HeldOk.nil⟩
            · exact .run rfl rfl rfl rfl rfl (bindP_ok p1 fun v a hv => (nomatch hv))
            · rw [h7, hact, ← hloc]
              rfl
            · show a0.globals = _
              rw [hg]
              simp only [plainSym, eval, env0, lo_up, hsp]
              congr 2
              apply BitVec.eq_of_toNat_eq
              rw [lo_toNat, BitVec.toNat_ofNat]
              omega
            · have k := mem_open he.mem q3 q4 fun r hr => by
                have := q2 r hr; have := he.high; have := he.mem.size.1; omega
              exact ⟨k.ok, k.agree, k.live, k.size, fun x b h1 h2 h3 _ => k.kept x b h1 h2 h3⟩
          have none_ : Ir.slotLays M.tab.types b = [] → ((∀ r ∈ m0.live, ∀ x : W64, r.has x 1 = true → cap ≤ x.toNat) ∧
                ∀ x, OutArea M f a0 x → cap ≤ x.toNat) →
              ∃ (C : Ctx), C.P = P ∧ C.W = W ∧ C.M = M ∧ C.f = f ∧ C.m0 = m0 ∧ C.a0 = a0 ∧ Fits' C ⟨P, M, cs, h, body, w, t.results.length, cap, z, roomsOf M.tab.types cs body⟩ ∧ C.Ok ∧
                ∃ c s0, Ir.start M c f args m0 = some s0 ∧ ∃ θ, Rel C θ (plainSym ⟨P, M, cs, h, body, w, t.results.length, cap, z, roomsOf M.tab.types cs body⟩ b r) s0 a0 := by
            intro hn hc
            exact fit (rs := []) (sl := []) (fs := []) (ch := ⟨true, [], fun _ => 0⟩) (by rw [hn]; rfl) (fun r hr => (nomatch hr)) .nil
              (fun q _ r hr => (nomatch hr)) hc rfl (fun x hx => (nomatch hx))
          have hlow : ∀ {E : Start}, Room M f E cap a0 m0 → (∀ r ∈ m0.live, ∀ x : W64, r.has x 1 = true → cap ≤ x.toNat) ∧
              ∀ x, OutArea M f a0 x → cap ≤ x.toNat := by
            intro E hE
            have := he.low
            refine ⟨fun r hr x hx => ?_, fun x hx => ?_⟩ <;> rcases hE with hE | hE
            · rw [hE.2]; exact Nat.zero_le _
            · have := (hE.1 r hr).1
              rw [has_iff] at hx
              omega
            · rw [hE.2]; exact Nat.zero_le _
            · have := hE.2 x hx
              omega
          split at hE
          · split at hE
            · rename_i hn
              cases hE
              exact .inr (none_ hn (hlow hl))
            · cases hE
          · rename_i p hp
            split at hE
            · rename_i hfine
              cases hE
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfine
              have hT := hl.resolve_left fun k => nomatch k.1
              have hH : High a0 m0 := hT.1
              have hF := p.F.isLt
              have halign := he.align
              by_cases hroom : v.toNat < p.F.toNat + p.G.toNat
              · refine .inl ⟨⟨true, (guess (Ir.slotLays M.tab.types b)).map fun o => BitVec.ofNat 64 (2 ^ 32 + 16 + o), fun _ => 0⟩, _, begin_
                  (place_ok (by decide) (by decide) (by omega) f5 (high_apart hH he.mem (.inr rfl) (by omega) f5)), ?_⟩
                have hloc' : (r.2 ++ zeros body).length = (vs ++ (body.locals.flatMap fun p => List.replicate p.1 p.2.zero)).length := by
                  rw [← hloc, List.length_map]
                obtain ⟨b', k1, k2⟩ := tight_runs e4 (show p.holds body.code _ from hloc' ▸ f1) f2 f3 (h7.trans (by rw [hact])) hg hroom
                refine .frame (w := w) (b := b') ?_ ?_ k1 k2
                · unfold Wasm.State.at?
                  rw [h7, hact]
                  rfl
                · rw [hsp]
                  omega
              · have hB : sp a0 - p.F.toNat + p.F.toNat = sp a0 := by omega
                have hB2 : sp a0 - p.F.toNat + p.F.toNat < 2 ^ 64 := by omega
                refine .inr (fit (rs := regs (sp a0 - p.F.toNat) (Ir.slotLays M.tab.types b) (guess (Ir.slotLays M.tab.types b)))
                  (ch := ⟨true, (guess (Ir.slotLays M.tab.types b)).map fun o => BitVec.ofNat 64 (sp a0 - p.F.toNat + o), fun _ => 0⟩)
                  (place_ok (by have := hP.low; omega) (by omega) hB2 f5 (high_apart hH he.mem (.inl (by omega)) hB2 f5)) ?_
                  (regs_pair hB2 f5) (high_apart hH he.mem (.inl (by omega)) hB2 f5) (hlow (.inr hT) (E := ⟨default, none⟩)) ?_
                  (proFacts_ok (by omega) (by omega)))
                · intro q hq
                  obtain ⟨o, g1, g2, g3, _⟩ := regs_in f5 q hq
                  have e1 : q.base.toNat = sp a0 - p.F.toNat + o := by rw [g1, BitVec.toNat_ofNat]; omega
                  omega
                · have key : ∀ (ls : List Lay) (os : List Nat), slotsFit p.F.toNat ls os = true →
                      (os.map (slotT p.F)).map (eval (env0 a0 vs)) = (regs (sp a0 - p.F.toNat) ls os).map (·.base) := by
                    intro ls
                    induction ls with
                    | nil => intro os ho; cases os with | nil => rfl | cons o os => cases ho
                    | cons l ls ih =>
                      intro os ho
                      cases os with
                      | nil => cases ho
                      | cons o os =>
                        unfold slotsFit at ho
                        rw [Bool.and_eq_true] at ho
                        unfold regs
                        rw [List.map_cons, List.map_cons, List.map_cons, ih os ho.2, slotT_eval (by omega) (by omega)]
                  exact key _ _ f5
            · split at hE
              · rename_i hn
                cases hE
                exact .inr (none_ hn (hlow hl))
              · cases hE
      · cases hE
    · cases hU
  · cases hU

def fuel : Nat := 100000

def findCuts (U : Unit') (E : Sym) : Except String (Array Sym × Marks) :=
  (infer U (marks U.cs U.body) fuel 2000 ⟨#[E], #[none], [], #[[]]⟩ [0]).map fun r => (r.cuts, r.spots)

def entryWhy (U : Unit') : String :=
  let T := U.M.tab.types
  let slots := (U.cs[0]?).map fun b => (Ir.slotLays T b).length
  let bad := U.hd.params.filter fun t => (kind T t).isNone
  let ret := match U.hd.ret with | none => "" | some t => (toString (repr (shape T t))).replace "WasmLeaf.Shape." ""
  "entry" ++ (if slots = some 0 then "" else " slots") ++ (if byArea T U.hd.ret then " result " ++ ret else "") ++
    (if bad.isEmpty then "" else s!" param {bad.map fun t => (toString (repr (shape T t))).replace "WasmLeaf.Shape." ""}")

def callsOut (P : Prog) (b : Body) : Bool := b.code.any fun i => match i with
  | .call f => P.handler != some f
  | .callIndirect _ => true
  | _ => false

def leafSites (P : Prog) (M : Ir.Module) (f : Ir.FnId) (cap : Nat) (z : Bool) : Except String Marks :=
  match unitOf P M f cap z with
  | none => .error "no body"
  | some U => if callsOut P U.body then .error "calls" else match entryOf U guessOffs with
    | none => .error (entryWhy U)
    | some E => (findCuts U E.S).map (·.2)

def leafCheck (P : Prog) (M : Ir.Module) (f : Ir.FnId) (cap : Nat) (z : Bool) : Bool :=
  match unitOf P M f cap z with
  | none => false
  | some U => match entryOf U guessOffs with
    | none => false
    | some E => match findCuts U E.S with
      | .error _ => false
      | .ok r => decide (cap ≤ P.lo) && sound U (strategy U (marks U.cs U.body)) {} find fuel (E.S :: r.1.toList)

def leafWhy (P : Prog) (M : Ir.Module) (f : Ir.FnId) (cap : Nat) (z : Bool) : String :=
  match unitOf P M f cap z with
  | none => "no body"
  | some U => match entryOf U guessOffs with
    | none => entryWhy U
    | some E => match findCuts U E.S with
      | .error e => e
      | .ok r => whyNot U (marks U.cs U.body) fuel (E.S :: r.1.toList)

theorem tight_turn {P : Prog} {W : World} {M : Ir.Module} {f : Ir.FnId} {args : List Val} {m0 : Mem} {a0 : Wasm.State} (he : a0.left ≤ P.limit)
    {c : Ir.Choice} {s0 : Ir.State} (h1 : Ir.start M c f args m0 = some s0) (h2 : Fault P a0) :
    ∃ R, Leaf.FnSim (contract P M) W M (fun _ => []) f args m0 a0 R := by
  refine ⟨fun s a => s = s0 ∧ a = a0, ⟨c, s0, h1, rfl, rfl⟩, ?_⟩
  rintro s a ⟨rfl, rfl⟩
  exact .tight a (show a.left < P.limit + 1 by omega) (.here _) h2

def Fair (P : Prog) (M : Ir.Module) (f : Ir.FnId) (cap : Nat) (a : Wasm.State) (m : Mem) : Prop :=
  (cap = 0 ∧ ∀ w b, P.fn f = some w → P.mod.body? w = some b → Pro.find b.code = none) ∨ Tall M f a m

theorem leafCheck_sound {P : Prog} {W : World} {M : Ir.Module} {f : Ir.FnId} {cap : Nat} {z : Bool} (hP : P.Ok) (hQ : Path.Quiet P) (hU' : Path.Mute W) (hW : Placed P W)
    (h : leafCheck P M f cap z = true) {args : List Val} {m0 : Mem} {a0 : Wasm.State} (he : Enter P M f args m0 a0) (hl : Fair P M f cap a0 m0) (hz : z = true → Short M f args) :
    ∃ R, Leaf.FnSim (contract P M) W M (fun _ => []) f args m0 a0 R := by
  unfold leafCheck at h
  split at h
  · cases h
  · rename_i U hU
    split at h
    · cases h
    · rename_i E hE
      split at h
      · cases h
      · rename_i r hc
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hcap, h⟩ := h
        have hR : Room M f E cap a0 m0 := by
          refine hl.imp (fun k => ⟨?_, k.1⟩) id
          have k2 : Pro.find U.body.code = none := by
            unfold unitOf at hU
            split at hU
            · rename_i w hd cs e1 e2 e3
              split at hU
              · rename_i body t e4 e5
                cases hU
                exact k.2 w body e1 e4
              · cases hU
            · cases hU
          unfold entryOf at hE
          split at hE
          · dsimp only at hE
            rw [k2] at hE
            dsimp only at hE
            split at hE
            · cases hE; rfl
            · cases hE
          · cases hE
        rcases entry_rel hU hP hQ hU' hW hE hcap he hR hz with ⟨c, s0, h1, h2⟩ | ⟨C, rfl, rfl, rfl, rfl, rfl, rfl, hF, hC, c, s0, h1, θ, h2⟩
        · exact tight_turn he.left h1 h2
        · exact ⟨Inv C (E.S :: r.1.toList), ⟨c, s0, h1, E.S, List.mem_cons_self .., θ, h2⟩, fun s a hi => sound_ok hF hC h args s a hi⟩

theorem tall_all {P : Prog} {M : Ir.Module} {f : Ir.FnId} {args : List Val} {m0 : Mem} {a0 : Wasm.State} (he : Enter P M f args m0 a0) :
    Tall M f a0 m0 := ⟨he.mem.off, fun x hx => (he.out x hx).2.1⟩

theorem leafCheck_goal {P : Prog} {W : World} {M : Ir.Module} {f : Ir.FnId} {cap : Nat} {z : Bool} (hP : P.Ok) (hW : Placed P W)
    (hz : z = true → ∀ args m0 a0, Enter P M f args m0 a0 → Short M f args) (h : leafCheck P M f cap z = true) :
    Goal P W M (fun _ => []) f :=
  fun args m0 a0 he => leafCheck_sound hP (Path.quiet_all P) hW.mute hW h he (.inr (tall_all he)) (fun k => hz k args m0 a0 he)

end WasmLeaf

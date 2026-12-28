import WasmLeaf.CallGo
import WasmLeaf.Access

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

inductive Pt
  | run (blk pos : Nat)
  | trap (k : Ir.TrapKind) (st : Option Nat)
  | ret (r : Option Arg)
  | done
  | halt
deriving DecidableEq, Repr, Inhabited

structure Sym where
  at_ : Pt
  env : VEnv
  pc : Nat
  locals : List SV
  stack : List SV
  labels : List Label
  sp : Tm
  slots : List Tm
  pend : List Pend
  ver : Nat
  facts : List Fact
  mapd : List (Tm × Nat)
  im : Bool
  wm : Bool
  held : List (Ir.Vid × Ty × Nat) := []
deriving Repr, Inhabited

structure Ctx where
  P : Prog
  W : World
  M : Ir.Module
  f : Ir.FnId
  w : Nat
  ar : Nat
  cap : Nat
  sl : List Region
  m0 : Mem
  a0 : Wasm.State
  caller : Wasm.Frame
  rest : List Wasm.Frame
  gs : List Value
  h : Ir.Head
  o : W64

variable (C : Ctx)

def Mapped (θ : Env) (size cap : Nat) (l : List (Tm × Nat)) : Prop :=
  ∀ p ∈ l, (eval θ p.1).toNat + p.2 ≤ size ∧ cap ≤ (eval θ p.1).toNat

def Ctx.step (c : Ir.Choice) (s : Ir.State) : Ir.Out := Ir.step C.W.toFixed C.M c s

inductive AtOk (θ : Env) (g : Memory) (env : VEnv) (s : Ir.State) : Pt → Prop
  | run {fr : Ir.Frame} {blk pos : Nat} : s.frames = [fr] → fr.fn = C.f → fr.slots = C.sl → fr.blk = blk → fr.pos = pos →
      EnvOk θ env fr.env → AtOk θ g env s (.run blk pos)
  | trap {k : Ir.TrapKind} {st : Option Nat} (c : Ir.Choice) : C.step c s = .fin (.trap k st s.mem) → AtOk θ g env s (.trap k st)
  | void (c : Ir.Choice) : C.step c s = .fin (.ret none (s.mem.close C.sl)) → AtOk θ g env s (.ret none)
  | ret {a : Arg} {v : Val} (c : Ir.Choice) : C.step c s = .fin (.ret (some v) (s.mem.close C.sl)) → Is θ a.1 v a.2 →
      AtOk θ g env s (.ret (some a))
  | done {t : Ty} {v : Val} (c : Ir.Choice) : C.step c s = .fin (.ret (some v) (s.mem.close C.sl)) → C.h.ret = some t →
      C.M.tab.types.ok t v → ImageAt g (C.M.tab.types.store t v) C.o → AtOk θ g env s .done
  | halt {as : List Val} {k : List UInt8 → Mem → Ir.State} (c : Ir.Choice) : C.step c s = .ask (.sys .wasmUnreachable) as k → AtOk θ g env s .halt

def frameOf (θ : Env) (S : Sym) : Wasm.Frame :=
  ⟨C.w, S.pc, C.ar, S.locals.map (val θ), S.stack.map (val θ), S.labels⟩

def HeldOk (g : Memory) (s : Ir.State) (l : List (Ir.Vid × Ty × Nat)) : Prop :=
  ∀ q ∈ l, ∃ fr v, s.frames = [fr] ∧ fr.env[q.1]? = some v ∧ C.M.tab.types.ok q.2.1 v ∧ q.2.2 ≤ sp C.a0 ∧
    (C.M.tab.types.store q.2.1 v).length = (C.M.tab.types.lay q.2.1).size ∧
    (∀ r ∈ C.sl ++ C.m0.live, ∀ x : W64, r.has x 1 = true → x.toNat < sp C.a0 - q.2.2 ∨ sp C.a0 - q.2.2 + (C.M.tab.types.lay q.2.1).size ≤ x.toNat) ∧
    ∀ (i : Nat) (b : UInt8), (C.M.tab.types.store q.2.1 v)[i]? = some (some b) → g.get (sp C.a0 - q.2.2 + i) = b

structure Rel (θ : Env) (S : Sym) (s : Ir.State) (a : Wasm.State) : Prop where
  at_ : AtOk C θ (doS θ S.pend a.mem) S.env s S.at_
  frames : a.frames = frameOf C θ S :: C.caller :: C.rest
  globals : a.globals = .i32 (lo (eval θ S.sp)) :: C.gs
  left : a.left = C.a0.left
  ver : θ.mem S.ver = a.mem
  slots : S.slots.map (eval θ) = C.sl.map (·.base)
  mem : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem s.mem (doS θ S.pend a.mem)
  facts : Holds θ S.facts
  mapd : Mapped θ C.a0.mem.size C.cap S.mapd
  base : θ.atom 0 = BitVec.ofNat 64 (sp C.a0) ∧ θ.atom 1 = C.o
  held : HeldOk C (doS θ S.pend a.mem) s S.held

structure Ctx.Ok : Prop where
  placed : Placed C.P C.W
  pok : C.P.Ok
  quiet : Path.Quiet C.P
  size : C.a0.mem.size ≤ 2 ^ 32
  low : ∀ r ∈ C.sl ++ C.m0.live, ∀ x : W64, r.has x 1 = true → C.cap ≤ x.toNat
  mine : ∀ r ∈ C.sl, ∀ x : W64, r.has x 1 = true → Below C.P (sp C.a0) x
  entry : MemOk C.P (sp C.a0) C.m0 C.a0.mem
  apart : ∀ r ∈ C.m0.live, r ∉ C.sl
  glob : C.a0.globals = .i32 (BitVec.ofNat 32 (sp C.a0)) :: C.gs
  head : C.M.head? C.f = some C.h
  frames : ∃ fr, C.a0.frames = fr :: C.caller :: C.rest ∧ (byArea C.M.tab.types C.h.ret = true → fr.locals[0]? = some (.i64 C.o))
  mute : Path.Mute C.W
  top : sp C.a0 ≤ C.P.hi
  sizes : ∀ cs b, C.M.body? C.f = some cs → cs[0]? = some b → C.sl.map (·.size) = (Ir.slotLays C.M.tab.types b).map (·.size)
  area : ∀ x, OutArea C.M C.f C.a0 x → (∃ b : BitVec 8, C.a0.mem.fn x = some b) ∧ ¬ Below C.P (sp C.a0) x ∧
    (∀ r ∈ C.m0.live, r.has x 1 = false) ∧ C.cap ≤ x.toNat

inductive Stop (s : Ir.State) (a : Wasm.State) : Prop
  | wrong (c : Ir.Choice) (w : Ir.Wrong) : C.step c s = .fin (.wrong w) → Stop s a
  | wrong2 (c c' : Ir.Choice) (t : Ir.State) (w : Ir.Wrong) : C.step c s = .next t → C.step c' t = .fin (.wrong w) → Stop s a
  | trap (c : Ir.Choice) (k : Ir.TrapKind) (st : Option Nat) (m : Mem) : C.step c s = .fin (.trap k st m) → Trapped C.P k st m a →
      (k = .stackOverflow → st ≠ none) → Stop s a
  | ret (c : Ir.Choice) (v : Option Val) (m : Mem) (b : Wasm.State) : C.step c s = .fin (.ret v m) → move C.P a = some b →
      Leave C.P C.M C.f C.m0 C.a0 v m b → Stop s a
  | halt (c : Ir.Choice) (as : List Val) (k : List UInt8 → Mem → Ir.State) : C.step c s = .ask (.sys .wasmUnreachable) as k → Agree s.mem a.mem →
      Wasm.step C.P.mod a = .trap .unreachable → Stop s a

def Adv (S : Sym) (s : Ir.State) (a : Wasm.State) (l : List Sym) : Prop :=
  Stop C s a ∨ ∃ S' ∈ l, ∃ θ s' b, Rel C θ S' s' b ∧
    ((s' = s ∧ S'.im = S.im) ∨ ((∃ c, C.step c s = .next s' ∨ ∃ t c', C.step c s = .next t ∧ C.step c' t = .next s') ∧ S'.im = true)) ∧
    ((b = a ∧ S'.wm = S.wm) ∨ (move C.P a = some b ∧ S'.wm = true))

variable {C}

theorem HeldOk.nil {g : Memory} {s : Ir.State} : HeldOk C g s [] := fun _ h => nomatch h

def unheld (l : List (Ir.Vid × Ty × Nat)) : Option Ir.Vid → List (Ir.Vid × Ty × Nat)
  | none => l
  | some r => l.filter (·.1 != r)

theorem HeldOk.after {g : Memory} {m : Mem} {fr : Ir.Frame} {l : List (Ir.Vid × Ty × Nat)} (h : HeldOk C g ⟨[fr], m⟩ l) {res : Option Ir.Vid} {v : Option Val} {m' : Mem} :
    HeldOk C g ⟨[fr.after res v], m'⟩ (unheld l res) := by
  intro q hq
  have key : q ∈ l ∧ (fr.after res v).env[q.1]? = fr.env[q.1]? := by
    unfold Ir.Frame.after Ir.Env.set
    dsimp only
    cases res with
    | none => cases v <;> exact ⟨hq, rfl⟩
    | some r =>
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
      refine ⟨h1, ?_⟩
      cases v with
      | none => rfl
      | some v =>
        dsimp only
        rw [Std.TreeMap.getElem?_insert]
        exact ite_eq_right (by simpa using fun k => (by simpa using h2 : ¬ q.1 = r) k.symm)
  obtain ⟨fr0, x, h1, h2⟩ := h q key.1
  cases h1
  exact ⟨_, x, rfl, by rw [key.2]; exact h2.1, h2.2⟩

theorem bind_other {r : Ir.Vid} : ∀ {ps : List (Ir.Vid × Ty)} {vs : List Val} {e : Ir.Env}, ps.all (·.1 != r) = true → (Ir.bind ps vs e)[r]? = e[r]? := by
  intro ps
  induction ps with
  | nil => intro vs e _; rfl
  | cons p ps ih =>
    intro vs e h
    cases vs with
    | nil => rfl
    | cons v vs =>
      rw [List.all_cons, Bool.and_eq_true] at h
      show (Ir.bind ps vs (e.insert p.1 v))[r]? = _
      rw [ih h.2, Std.TreeMap.getElem?_insert]
      exact ite_eq_right (by simpa using h.1)

theorem HeldOk.jump {g : Memory} {m m' : Mem} {fr fr' : Ir.Frame} {l : List (Ir.Vid × Ty × Nat)} (h : HeldOk C g ⟨[fr], m⟩ l) {ps : List (Ir.Vid × Ty)} {vs : List Val}
    (he : fr'.env = Ir.bind ps vs fr.env) : HeldOk C g ⟨[fr'], m'⟩ (l.filter fun q => ps.all (·.1 != q.1)) := by
  intro q hq
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
  obtain ⟨fr0, x, h3, h4⟩ := h q h1
  cases h3
  exact ⟨fr', x, rfl, by rw [he, bind_other h2]; exact h4.1, h4.2⟩

theorem HeldOk.put {g : Memory} {s : Ir.State} {l : List (Ir.Vid × Ty × Nat)} (h : HeldOk C g s l) {y : W64} {bs : List UInt8}
    (hr : ∃ r ∈ C.sl ++ C.m0.live, r.has y bs.length = true) (hz : y.toNat + bs.length ≤ 2 ^ 32) {s' : Ir.State} (hs : s'.frames = s.frames) : HeldOk C (g.put y.toNat bs) s' l := by
  intro q hq
  obtain ⟨fr, v, h1, h2, h3, h0, h4, h5, h6⟩ := h q hq
  refine ⟨fr, v, hs.trans h1, h2, h3, h0, h4, h5, fun i b hb => ?_⟩
  have hi : i < (C.M.tab.types.lay q.2.1).size := by
    rcases Nat.lt_or_ge i (C.M.tab.types.store q.2.1 v).length with l | l
    · omega
    · rw [List.getElem?_eq_none l] at hb; cases hb
  rw [Memory.get_put]
  split
  · rename_i k
    have : ¬ sp C.a0 - q.2.2 + i - y.toNat < bs.length := by
      intro k2
      obtain ⟨r, r1, r2⟩ := hr
      have hx : (y + BitVec.ofNat 64 (sp C.a0 - q.2.2 + i - y.toNat)).toNat = sp C.a0 - q.2.2 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have := h5 r r1 (y + BitVec.ofNat 64 (sp C.a0 - q.2.2 + i - y.toNat)) (by
        rw [has_iff] at r2 ⊢
        rw [hx]
        omega)
      omega
    rw [List.getElem?_eq_none (by omega)]
    exact h6 i b hb
  · exact h6 i b hb

theorem Adv.mono {S : Sym} {s : Ir.State} {a : Wasm.State} {l l' : List Sym} (h : Adv C S s a l) (hl : ∀ x ∈ l, x ∈ l') : Adv C S s a l' := by
  rcases h with h | ⟨S', h1, h2⟩
  · exact .inl h
  · exact .inr ⟨S', hl _ h1, h2⟩

def branchOn (fs : List Fact) (c : Tm) (k : Bool → List Fact → Option (List Sym)) : Option (List Sym) :=
  match decideT fs c with
  | some b => k b fs
  | none => (if dead (learn fs c true) then some [] else k true (learn fs c true)).bind fun l =>
      (if dead (learn fs c false) then some [] else k false (learn fs c false)).map fun r => l ++ r

theorem branchOn_ok {fs : List Fact} {c : Tm} {k : Bool → List Fact → Option (List Sym)} {l : List Sym} {θ : Env}
    (h : branchOn fs c k = some l) (hf : Holds θ fs) :
    ∃ b fs' l', k b fs' = some l' ∧ (∀ x ∈ l', x ∈ l) ∧ Holds θ fs' ∧ (eval θ c ≠ 0 ↔ b = true) := by
  unfold branchOn at h
  split at h
  · rename_i b hb
    exact ⟨b, fs, l, h, fun _ h => h, hf, decideT_eval hf hb⟩
  · obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l2, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    subst h4
    by_cases hc : eval θ c ≠ 0
    · have hb : eval θ c ≠ 0 ↔ true = true := ⟨fun _ => rfl, fun _ => hc⟩
      rw [dead_ok (learn_holds hf hb)] at h1
      exact ⟨true, _, l1, h1, fun _ h => List.mem_append_left _ h, learn_holds hf hb, hb⟩
    · have hb : eval θ c ≠ 0 ↔ false = true := ⟨fun k => absurd k hc, fun h => nomatch h⟩
      rw [dead_ok (learn_holds hf hb)] at h3
      exact ⟨false, _, l2, h3, fun _ h => List.mem_append_right _ h, learn_holds hf hb, hb⟩

def runPlan (fs : List Fact) (onVal : List SV → List Fact → Option (List Sym)) (onTrap : Ir.TrapKind → List Fact → Option (List Sym)) :
    Plan → Option (List Sym)
  | .val ss => onVal ss fs
  | .trap k => onTrap k fs
  | .none => some []
  | .ite c p q => match decideT fs c with
    | some true => runPlan fs onVal onTrap p
    | some false => runPlan fs onVal onTrap q
    | none => (if dead (learn fs c true) then some [] else runPlan (learn fs c true) onVal onTrap p).bind fun l =>
        (if dead (learn fs c false) then some [] else runPlan (learn fs c false) onVal onTrap q).map fun r => l ++ r

theorem runPlan_ok {onVal : List SV → List Fact → Option (List Sym)} {onTrap : Ir.TrapKind → List Fact → Option (List Sym)}
    {A : List SV → Prop} {B : Ir.TrapKind → Prop} {θ : Env} {p : Plan} (hp : Got A B θ p) :
    ∀ {fs : List Fact} {l : List Sym}, runPlan fs onVal onTrap p = some l → Holds θ fs →
    ∃ fs' l', (∀ x ∈ l', x ∈ l) ∧ Holds θ fs' ∧
      ((∃ ss, onVal ss fs' = some l' ∧ A ss) ∨ ∃ k, onTrap k fs' = some l' ∧ B k) := by
  induction hp with
  | val h => intro fs l h1 hf; exact ⟨fs, l, fun _ h => h, hf, .inl ⟨_, h1, h⟩⟩
  | trap h => intro fs l h1 hf; exact ⟨fs, l, fun _ h => h, hf, .inr ⟨_, h1, h⟩⟩
  | yes hc _ ih =>
    rename_i c p q _
    intro fs l h1 hf
    unfold runPlan at h1
    split at h1
    · exact ih h1 hf
    · rename_i hb; exact absurd ((decideT_eval hf hb).mp hc) (by decide)
    · obtain ⟨l1, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨l2, h4, h5⟩ := Option.map_eq_some_iff.mp h3
      subst h5
      have hl := learn_holds hf (t := c) (b := true) ⟨fun _ => rfl, fun _ => hc⟩
      rw [dead_ok hl] at h2
      obtain ⟨fs', l', h6, h7, h8⟩ := ih h2 hl
      exact ⟨fs', l', fun x hx => List.mem_append_left _ (h6 x hx), h7, h8⟩
  | no hc _ ih =>
    rename_i c p q _
    intro fs l h1 hf
    unfold runPlan at h1
    split at h1
    · rename_i hb; exact absurd hc ((decideT_eval hf hb).mpr rfl)
    · exact ih h1 hf
    · obtain ⟨l1, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨l2, h4, h5⟩ := Option.map_eq_some_iff.mp h3
      subst h5
      have hl := learn_holds hf (t := c) (b := false) ⟨fun k => absurd hc k, fun h => nomatch h⟩
      rw [dead_ok hl] at h4
      obtain ⟨fs', l', h6, h7, h8⟩ := ih h4 hl
      exact ⟨fs', l', fun x hx => List.mem_append_right _ (h6 x hx), h7, h8⟩

def next? (S : Sym) (env : VEnv) (res : Option Ir.Vid) (sh : Option Sh) (ss : List SV) (fs : List Fact) : Option Sym :=
  match S.at_ with
  | .run b p => some { S with
      at_ := .run b (p + 1)
      env := (match res, sh with | some r, some sh => (r, (sh, ss)) :: env | _, _ => env)
      facts := fs, im := true, held := unheld S.held res }
  | _ => none

def goto (cs : Array Ir.Block) (T : Types) (L : Where) (strs : Array (List UInt8)) (S : Sym) (t : Ir.Target) (fs : List Fact) : Option (List Sym) :=
  match cs[t.blk]? with
  | none => some []
  | some b => (opndsP T L strs S.env t.args).map fun as => [{ S with at_ := .run t.blk 0, env := bindP b.params as S.env, facts := fs, im := true, held := S.held.filter fun q => b.params.all (·.1 != q.1) }]

def cases (cs : Array Ir.Block) (T : Types) (L : Where) (strs : Array (List UInt8)) (S : Sym) (it : IT) (c : Tm) (d : Ir.Target) :
    List (Int × Ir.Target) → List Fact → Option (List Sym)
  | [], fs => goto cs T L strs S d fs
  | (z, t) :: r, fs => if it.fits z then
      branchOn fs (mkRel (wd it.bits) .eq c (lit it z)) fun b fs => if b then goto cs T L strs S t fs else cases cs T L strs S it c d r fs
    else cases cs T L strs S it c d r fs

def instI (B : Tables) (L : Where) (S : Sym) (p : Nat) (i : Ir.Inst) : Option (List Sym) :=
  let T := B.types
  if i.op = .slot then
    match S.slots[p]? with
    | some t => (next? S S.env i.res (some .ptr) [⟨.i64, t⟩] S.facts).map ([·])
    | none => some []
  else if T.param i.op (i.ty.getD 0) (keysOf T i.tys) = true then none
  else (opndsP T L B.strs S.env i.args).bind fun as =>
    match i.op with
    | .load => match i.ty, as with
      | some t, [a] => match kind T t, word a.1 a.2 with
        | some sh, some p => if (T.lay t).size = sh.size ∧ sh.size ≠ 0 ∧ S.pend = [] then
            (next? { S with mapd := spans p sh ++ S.mapd } S.env i.res (some sh) (loadSV S.ver p sh) S.facts).map ([·])
          else none
        | _, _ => none
      | _, _ => none
    | .store | .storeStream => match as with
      | [a, v] =>
        let t := T.pointee ((i.tys.getD 0 none).getD 0)
        match kind T t, word a.1 a.2 with
        | some sh, some p => if (T.lay t).size = sh.size ∧ sh.size ≠ 0 ∧ v.1 = sh then
            (next? { S with mapd := spans p sh ++ S.mapd, pend := S.pend ++ storeP p sh v.2 } S.env i.res none [] S.facts).map ([·])
          else none
        | _, _ => none
      | _ => none
    | .sys .wasmUnreachable => some [{ S with at_ := .halt, env := [] }]
    | op => (opP T L op i.ty i.tys as).bind fun r =>
      runPlan S.facts (fun ss fs => (next? S S.env i.res r.1 ss fs).map ([·]))
        (fun k fs => some [{ S with at_ := .trap k i.site, env := [], facts := fs }]) r.2

def termI (B : Tables) (cs : Array Ir.Block) (L : Where) (S : Sym) : Ir.Term → Option (List Sym)
  | .br t => goto cs B.types L B.strs S t S.facts
  | .cbr c t f => (opndP B.types L B.strs S.env c).bind fun a => (cond a.1 a.2).bind fun c =>
      branchOn S.facts c fun b fs => goto cs B.types L B.strs S (if b then t else f) fs
  | .switch c ts d => (opndP B.types L B.strs S.env c).bind fun a => (scal a.1 a.2).bind fun p =>
      cases cs B.types L B.strs S p.1 p.2 d ts S.facts
  | .ret none => some [{ S with at_ := .ret none, env := [] }]
  | .ret (some o) => (opndP B.types L B.strs S.env o).map fun a => [{ S with at_ := .ret (some a), env := [] }]
  | .unreachable => some []

def stepI (B : Tables) (cs : Array Ir.Block) (L : Where) (S : Sym) : Option (List Sym) :=
  match S.at_ with
  | .run b p => match cs[b]? with
    | none => some []
    | some blk => match blk.insts[p]? with
      | some i => instI B L S p i
      | none => termI B cs L S blk.term
  | _ => none

end WasmLeaf

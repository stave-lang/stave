import WasmLeaf.CallStep

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region Dest)
open Leaf (AtCall)

def Shape.types : Shape → Option (List Wasm.ValTy)
  | .zero => some []
  | .int32 => some [.i32]
  | .int64 | .area => some [.i64]
  | .f32 => some [.f32]
  | .f64 => some [.f64]
  | .pair => some [.i64, .i64]
  | .none => Option.none

def typesOf (T : Types) : List Ty → Option (List Wasm.ValTy)
  | [] => some []
  | t :: ts => match (shape T t).types, typesOf T ts with
    | some a, some b => some (a ++ b)
    | _, _ => none

def resultOf (T : Types) (t : Option Ty) : Option (List Wasm.ValTy) :=
  match t with
  | none => some []
  | some t => if byArea T (some t) then some [] else (shape T t).types

def sigOf (T : Types) (h : Ir.Head) : Option Wasm.FuncTy :=
  match typesOf T h.params, resultOf T h.ret with
  | some ps, some r => some ⟨if byArea T h.ret then .i64 :: ps else ps, r⟩
  | _, _ => none

theorem Rep.types {T : Types} {g : Wasm.Memory} {t : Ty} {v : Val} {vs : List Wasm.Value} (h : Rep T g t v vs) :
    (shape T t).types = some (vs.map Wasm.Value.type) := by
  have h := h.2
  split at h <;> rename_i e <;> rw [e]
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl
  · obtain ⟨_, _, h⟩ := h; rw [h]; rfl
  · obtain ⟨_, _, h⟩ := h; rw [h]; rfl
  · rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl
  · obtain ⟨_, h, _⟩ := h; rw [h]; rfl
  · exact h.elim

theorem Args.types {P : Prog} {T : Types} {g : Wasm.Memory} {top : Nat} : ∀ {ts : List Ty} {as : List Val} {vs : List Wasm.Value},
    Args P T g top ts as vs → typesOf T ts = some (vs.map Wasm.Value.type)
  | [], [], vs, h => by
    have h : vs = [] := h
    rw [h]; rfl
  | [], _ :: _, _, h => (h : False).elim
  | _ :: _, [], _, h => (h : False).elim
  | t :: ts, v :: as, vs, h => by
    obtain ⟨p, q, rfl, h1, _, h2⟩ := (h : ∃ p q, vs = p ++ q ∧ Rep T g t v p ∧ Apart P T top t p ∧ Args P T g top ts as q)
    unfold typesOf
    rw [h1.types, Args.types h2, List.map_append]

def Sent (P : Prog) (T : Types) (g : Wasm.Memory) (top : Nat) (h : Ir.Head) (as : List Val) (vs : List Wasm.Value) : Prop :=
  if byArea T h.ret then ∃ out xs, vs = .i64 out :: xs ∧ Args P T g top h.params as xs else Args P T g top h.params as vs

theorem Sent.sig {P : Prog} {T : Types} {g : Wasm.Memory} {top : Nat} {h : Ir.Head} {as : List Val} {vs : List Wasm.Value}
    (k : Sent P T g top h as vs) {t : Wasm.FuncTy} (ht : sigOf T h = some t) : t.params = vs.map Wasm.Value.type := by
  unfold sigOf at ht
  unfold Sent at k
  by_cases hb : byArea T h.ret = true
  · rw [ite_eq_left hb] at k
    obtain ⟨out, xs, rfl, k⟩ := k
    rw [k.types] at ht
    split at ht
    · rename_i e _
      cases e
      cases ht
      rw [ite_eq_left hb]
      rfl
    · cases ht
  · rw [ite_eq_right hb] at k
    rw [k.types] at ht
    split at ht
    · rename_i e _
      cases e
      cases ht
      rw [ite_eq_right hb]
    · cases ht

theorem returned_types {T : Types} {vs : List Wasm.Value} {g : Wasm.Memory} {t : Option Ty} {v : Option Val} {ws : List Wasm.Value}
    (h : Returned T vs g t v ws) : resultOf T t = some (ws.map Wasm.Value.type) := by
  unfold Returned at h
  unfold resultOf
  split at h
  · rw [h]; rfl
  · dsimp only
    split at h
    · rename_i hb
      rw [ite_eq_left hb, h.1]; rfl
    · rename_i hb
      rw [ite_eq_right hb]; exact h.types
  · exact h.elim

def callee (P : Prog) (M : Ir.Module) (g : FnId) (w : Nat) : Bool :=
  decide (P.fn g = some w) && match M.head? g, M.block? g 0 with
    | some h, some b => h.hasBody && !h.variadic && decide (b.params.map Prod.snd = h.params) && (sigOf M.tab.types h).isSome &&
      decide (P.mod.sig? w = sigOf M.tab.types h) && (P.mod.body? w).isSome
    | _, _ => false

structure Callee (P : Prog) (M : Ir.Module) (g : FnId) (w : Nat) (h : Ir.Head) (b : Ir.Block) (t : Wasm.FuncTy) (c : Wasm.Body) : Prop where
  fn : P.fn g = some w
  head : M.head? g = some h
  block : M.block? g 0 = some b
  hasBody : h.hasBody = true
  variadic : h.variadic = false
  params : b.params.map Prod.snd = h.params
  sig : P.mod.sig? w = some t
  want : sigOf M.tab.types h = some t
  body : P.mod.body? w = some c

theorem callee_sound {P : Prog} {M : Ir.Module} {g : FnId} {w : Nat} (k : callee P M g w = true) :
    ∃ h b t c, Callee P M g w h b t c := by
  unfold callee at k
  rw [Bool.and_eq_true] at k
  obtain ⟨k1, k2⟩ := k
  split at k2
  · rename_i h b e1 e2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k2
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := k2
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h4
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h6
    exact ⟨h, b, t, c, of_decide_eq_true k1, e1, e2, h1, h2, h3, h5.trans ht, ht, hc⟩
  · cases k2

theorem Callee.target {P : Prog} {M : Ir.Module} {g : FnId} {w : Nat} {h : Ir.Head} {b : Ir.Block} {t : Wasm.FuncTy}
    {c : Wasm.Body} (C : Callee P M g w h b t c) {as : List Val} {vs : List Wasm.Value} {m : Wasm.Memory} {top : Nat}
    (k : Sent P M.tab.types m top h as vs) : ∃ new, Target P.mod w vs new := by
  refine ⟨⟨w, 0, t.results.length, vs ++ (c.locals.flatMap fun p => List.replicate p.1 p.2.zero), [], []⟩,
    ⟨t, C.sig, by rw [k.sig C.want, List.length_map]⟩, ?_⟩
  unfold Wasm.Module.activation
  rw [C.body, C.sig]
  rfl

theorem Callee.sends {P : Prog} {M : Ir.Module} {f g : FnId} {w : Nat} {h : Ir.Head} {b : Ir.Block} {t : Wasm.FuncTy}
    {c : Wasm.Body} (C : Callee P M g w h b t c) {as : List Val} {vs : List Wasm.Value} {m : Mem} {a0 a : Wasm.State}
    (k : Sent P M.tab.types a.mem (sp a) h as vs) (ht : Ir.ArgsOk M g as)
    (ho : ∀ x, OutAt M g vs x → (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false) :
    Sends P M f g as m a0 a vs :=
  ⟨⟨h, b, C.head, C.block, C.hasBody, C.variadic, C.params, k⟩, ht, ho⟩

def apartFrom (own : List (Nat × Nat)) (off n : Nat) : Bool := own.all fun p => off + n ≤ p.1 || p.1 + p.2 ≤ off

section Clear

variable {P : Prog} {M : Ir.Module} {f : FnId} {args : List Val} {own : List Region} {m0 m : Mem} {a0 a : Wasm.State}

theorem Keeps.clear (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) {x : BitVec 64} (hx : Home (sp a) (sp a0) x)
    (h : ∀ r ∈ own, r.has x 1 = false) : ∀ r ∈ m.live, r.has x 1 = false := by
  intro r hr
  cases hz : r.has x 1 with
  | false => rfl
  | true =>
    have hlo := K.low
    have hhi := E.high
    have hsz := E.mem.size.1
    have hb : Below P (sp a0) x := ⟨by have := hx.1; omega, hx.2⟩
    rcases K.live r hr with h1 | h1 | h1
    · exact absurd hb (E.mem.apart r h1 x hz)
    · rw [h r h1] at hz; cases hz
    · rcases h1.2 x hz with h2 | ⟨q, hq, h2⟩
      · have := fn_none.mp h2
        have := hx.2
        omega
      · exact absurd hb (E.mem.apart q hq x h2)

theorem Keeps.clear_out (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) {x : BitVec 64} (hx : OutArea M f a0 x) :
    ∀ r ∈ m.live, r.has x 1 = false := by
  intro r hr
  obtain ⟨⟨c, hc⟩, h1, h2⟩ := E.out x hx
  cases hz : r.has x 1 with
  | false => rfl
  | true =>
    have hlo := K.low
    rcases K.live r hr with h3 | h3 | h3
    · rw [h2 r h3] at hz; cases hz
    · have h4 := (K.mine r h3).2.2 x hz
      exact absurd h4.2 (Nat.not_lt.mpr h1)
    · rcases h3.2 x hz with h4 | ⟨q, hq, h4⟩
      · rw [hc] at h4; cases h4
      · rw [h2 q hq] at h4; cases h4

theorem out_home (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) {g : FnId} {h : Ir.Head} {off : Nat}
    {xs : List Wasm.Value} (hh : M.head? g = some h) {places : List (Nat × Nat)}
    (hp : ∀ r ∈ own, ∃ p ∈ places, r.base.toNat = sp a + p.1 ∧ r.size = p.2)
    (hs : apartFrom places off (outSize M.tab.types h.ret) = true) (hf : sp a + off + outSize M.tab.types h.ret ≤ sp a0) :
    ∀ x, OutAt M g (.i64 (BitVec.ofNat 64 (sp a + off)) :: xs) x →
      (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false := by
  rintro x ⟨h', o, h1, h2, h3, i, hi, rfl⟩
  rw [hh] at h1
  cases h1
  cases h3
  have hhi := E.high
  have hsz := E.mem.size
  have e : (BitVec.ofNat 64 (sp a + off) + BitVec.ofNat 64 i).toNat = sp a + off + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hx : Home (sp a) (sp a0) (BitVec.ofNat 64 (sp a + off) + BitVec.ofNat 64 i) := by
    unfold Home
    rw [e]
    omega
  refine ⟨.inl hx, K.clear E hx fun r hr => ?_⟩
  obtain ⟨p, hp1, hp2, hp3⟩ := hp r hr
  have h4 := List.all_eq_true.mp hs p hp1
  unfold Region.has
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4
  rw [e, hp2, hp3]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem out_through (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) {g : FnId} {hf hg : Ir.Head} {out : BitVec 64}
    {xs : List Wasm.Value} {fr : Wasm.Frame} {rest : List Wasm.Frame} (h1 : M.head? g = some hg) (h2 : M.head? f = some hf)
    (hb : byArea M.tab.types hf.ret = true) (hs : outSize M.tab.types hg.ret ≤ outSize M.tab.types hf.ret)
    (hr : a0.frames = fr :: rest) (ho : fr.locals[0]? = some (.i64 out)) :
    ∀ x, OutAt M g (.i64 out :: xs) x → (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false := by
  rintro x ⟨h', o, k1, _, k3, i, hi, rfl⟩
  rw [h1] at k1
  cases k1
  cases k3
  have hx : OutArea M f a0 (out + BitVec.ofNat 64 i) := ⟨hf, fr, rest, out, h2, hb, hr, ho, i, Nat.lt_of_lt_of_le hi hs, rfl⟩
  exact ⟨.inr hx, K.clear_out E hx⟩

end Clear

theorem out_none {M : Ir.Module} {f g : FnId} {m : Mem} {a0 a : Wasm.State} {h : Ir.Head} {vs : List Wasm.Value}
    (hh : M.head? g = some h) (hb : byArea M.tab.types h.ret = false) :
    ∀ x, OutAt M g vs x → (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false := by
  rintro x ⟨h', _, h1, h2, _⟩
  rw [hh] at h1
  cases h1
  rw [hb] at h2
  cases h2

theorem takes_ok {T : Types} : ∀ {ts : List Ty} {as : List Val}, Ir.takes T ts as = true → ts.length = as.length →
    ∀ (i t : Nat) (v : Val), ts[i]? = some t → as[i]? = some v → T.ok t v
  | [], _, _, _, i, _, _, h, _ => by cases i <;> cases h
  | _ :: _, [], _, h, _, _, _, _, _ => nomatch h
  | t0 :: ts, v0 :: as, h, hl, i, t, v, h1, h2 => by
    rw [Ir.takes, Bool.and_eq_true] at h
    cases i with
    | zero => cases h1; cases h2; exact h.1
    | succ i => exact takes_ok h.2 (Nat.succ.inj hl) i t v h1 h2

theorem ir_call {W : World} {M : Ir.Module} {fr : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {b b0 : Ir.Block} {i : Ir.Inst}
    {g : FnId} {h : Ir.Head} (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i) (ho : i.op = .call g)
    (hh : M.head? g = some h) (h0 : M.block? g 0 = some b0) (hn : i.args.length = h.params.length) :
    (∃ w, Ir.Ends W M ⟨fr :: rest, m⟩ [] (.wrong w)) ∨
      (AtCall W.toFixed M ⟨fr :: rest, m⟩ g (i.args.map (Ir.opnd W.toFixed M.tab fr.env)) (Ir.dest i.res false)
        (fr.after none none :: rest) ∧ Ir.ArgsOk M g (i.args.map (Ir.opnd W.toFixed M.tab fr.env))) := by
  let as := i.args.map (Ir.opnd W.toFixed M.tab fr.env)
  have hact : ∀ fill, Ir.act W.toFixed M.tab m fill i.op i.ty i.tys as = .call g as false := by
    intro fill
    rw [ho]
    rfl
  unfold Ir.Module.head? at hh
  unfold Ir.Module.block? Ir.Module.body? at h0
  cases hG : M.fn? g with
  | none => rw [hG] at hh; cases hh
  | some G =>
    rw [hG] at hh h0
    cases hh
    cases hB : G.body with
    | none => simp [hB] at h0
    | some bs =>
      by_cases hfit : G.head.fits M.tab.types as (Ir.wants i false) = true
      · refine .inr ⟨Leaf.atCall_of hb hi (by rw [ho]; exact fun e => nomatch e) hact hG (by rw [hB]; rfl) hfit, G.head, ?_, ?_, ?_⟩
        · unfold Ir.Module.head?; rw [hG]; rfl
        · rw [List.length_map, hn]
        · unfold Ir.Head.fits at hfit
          rw [Bool.and_eq_true] at hfit
          exact takes_ok hfit.1 (by rw [List.length_map, hn])
      · refine .inl ⟨.badFn, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
        unfold Ir.step
        dsimp only
        rw [hb]
        dsimp only
        rw [hi]
        dsimp only
        unfold Ir.stepInst
        rw [ite_eq_right (by rw [ho]; exact fun e => nomatch e), hact]
        unfold Ir.stepAct
        dsimp only
        rw [hG]
        dsimp only
        rw [hB]
        dsimp only
        rw [ite_eq_right hfit]
        rfl

inductive Kind
  | report | direct (w : Nat) | indirect (ty : Nat)
deriving DecidableEq, Repr

def kindAt (P : Prog) (i : Wasm.Instr) : Option Kind :=
  match i with
  | .call w => some (if P.handler = some w then .report else .direct w)
  | .callIndirect ty => some (.indirect ty)
  | _ => none

def callsIn (P : Prog) (c : Wasm.Body) : Array (Nat × Kind) :=
  (Array.range c.code.size).filterMap fun pc => (c.code[pc]?).bind fun i => (kindAt P i).bind fun k =>
    if k = .report then none else some (pc, k)

def target? : Ir.Op → Option FnId
  | .call g => some g
  | _ => none

def irCalls (bs : Array Ir.Block) : Array (Ir.Bid × Nat × FnId) :=
  (Array.range bs.size).flatMap fun k => match bs[k]? with
    | none => #[]
    | some b => (Array.range b.insts.size).filterMap fun i => (b.insts[i]?).bind fun x => (target? x.op).map fun g => (k, i, g)

def calleesOf (M : Ir.Module) (f : FnId) : Array FnId := match M.body? f with
  | none => #[]
  | some bs => (irCalls bs).map (·.2.2)

theorem calleesOf_mem {M : Ir.Module} {f : FnId} {k : Ir.Bid} {b : Ir.Block} {n : Nat} {i : Ir.Inst} {g : FnId}
    (hb : M.block? f k = some b) (hi : b.insts[n]? = some i) (ho : i.op = .call g) : g ∈ calleesOf M f := by
  unfold Ir.Module.block? at hb
  unfold calleesOf
  cases hB : M.body? f with
  | none => rw [hB] at hb; cases hb
  | some bs =>
    rw [hB] at hb
    have hb : bs[k]? = some b := hb
    dsimp only
    refine Array.mem_map.mpr ⟨(k, n, g), ?_, rfl⟩
    unfold irCalls
    refine Array.mem_flatMap.mpr ⟨k, Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1, ?_⟩
    rw [hb]
    dsimp only
    refine Array.mem_filterMap.mpr ⟨n, Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).1, ?_⟩
    rw [hi]
    show (target? i.op).map _ = _
    rw [ho]
    rfl

end WasmLeaf

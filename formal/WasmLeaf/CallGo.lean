import WasmLeaf.CallSlots
import WasmLeaf.CloseSet
import WasmLeaf.CallValue

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn)

def sameS (n : Nat) (s t : SV) : Bool := s.ty == t.ty && (s.tm == t.tm || (s.ty == .i32 && mkLow s.tm == mkLow t.tm) || (s.ty == .i32 && off32 s.tm t.tm 0) || same64 s.tm t.tm ||
  match fo n s.tm, fo n t.tm with | some i, some j => i == j | _, _ => false)

structure Based (θ : Env) (n : Nat) : Prop where
  low : n ≤ (θ.atom 0).toNat
  high : (θ.atom 0).toNat < 2 ^ 32

theorem sameS_ok {θ : Env} {n : Nat} (B : Based θ n) {s t : SV} (h : sameS n s t = true) : val θ s = val θ t := by
  unfold sameS at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, (((h2 | ⟨h2, h3⟩) | ⟨h2, h3⟩) | h2) | h2⟩ := h
  · unfold val; rw [h1, h2]
  · rw [val32 h2, val32 (h1.symm.trans h2)]
    have := congrArg (eval θ) h3
    rw [mkLow_eval, mkLow_eval] at this
    rw [up_inj this]
  · rw [val32 h2, val32 (h1.symm.trans h2), off32_ok h3 θ]
    congr 1
    exact BitVec.add_zero _
  · unfold val; rw [h1, same64_ok h2 θ]
  · split at h2
    · rename_i i j e1 e2
      have h3 := (fo_ok B.low B.high e1).1
      have h4 := (fo_ok B.low B.high e2).1
      rw [beq_iff_eq.mp h2] at h3
      unfold val
      rw [h1, BitVec.eq_of_toNat_eq (h3.trans h4.symm)]
    · cases h2

def popS (n : Nat) : List SV → List SV → Option (List SV)
  | [], st => some st
  | v :: vs, s :: st => if sameS n s v then popS n vs st else none
  | _ :: _, [] => none

theorem popS_ok {θ : Env} {n : Nat} (B : Based θ n) : ∀ {vs st r : List SV}, popS n vs st = some r → st.map (val θ) = vs.map (val θ) ++ r.map (val θ)
  | [], st, r, h => by cases h; rfl
  | v :: vs, [], r, h => by cases h
  | v :: vs, s :: st, r, h => by
    unfold popS at h
    split at h
    · rename_i h1
      rw [List.map_cons, List.map_cons, List.cons_append, sameS_ok B h1, popS_ok B h]
    · cases h

def flat (as : List Arg) : List SV := as.flatMap (·.2)

def takeK (T : Types) : List Ty → List Arg → Bool
  | [], [] => true
  | t :: ts, a :: as => kind T t == some a.1 && takeK T ts as
  | _, _ => false

theorem not_area {sh : Sh} : sh.shape ≠ .area := by
  cases sh with
  | int it => show (if _ then _ else _) ≠ _; split <;> exact fun e => (nomatch e)
  | _ => exact fun e => (nomatch e)

theorem takeK_ok {P : Prog} {T : Types} {g : Memory} {top : Nat} {θ : Env} : ∀ {ts : List Ty} {as : List Arg} {xs : List Val},
    takeK T ts as = true → Ars θ as xs → Args P T g top ts xs ((flat as).map (val θ))
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => (h : False).elim
  | t :: ts, a :: as, [], _, h => (h : False).elim
  | t :: ts, a :: as, x :: xs, h, hx => by
    unfold takeK at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨a.2.map (val θ), (flat as).map (val θ), ?_, kind_rep h.1 hx.1 g, ?_, takeK_ok h.2 hx.2⟩
    · unfold flat; rw [List.flatMap_cons, List.map_append]
    · intro p hp
      rw [kind_shape h.1] at hp
      exact absurd hp not_area
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h

def leaves (i : Instr) (w : Spot) : Bool :=
  match i with
  | .return_ => true
  | .end_ => w.labels.isEmpty
  | .br l => l == w.labels.length
  | _ => false

theorem leaves_ok {i : Instr} {w : Spot} (h : leaves i w = true) {M : Wasm.Module} {b : Wasm.Body} {a : Wasm.State} {θ : Env}
    {wf ar : Nat} {rest : List Wasm.Frame} :
    Wasm.exec M b a (frameOf θ wf ar w) rest i = Wasm.leave a (frameOf θ wf ar w) rest := by
  unfold leaves at h
  split at h
  · rfl
  · have h := List.isEmpty_iff.mp h
    unfold Wasm.exec frameOf
    dsimp only
    rw [h]
  · have h := beq_iff_eq.mp h
    subst h
    show Wasm.branch a _ rest _ = _
    unfold Wasm.branch frameOf
    dsimp only
    rw [ite_eq_left rfl]
  · cases h

def sayS (P : Prog) (wf pc : Nat) (q : Ir.TrapKind) (st : Option Nat) (s : Tm) : Bool :=
  match mkLow s with
  | .const v => (v.toNat == 4294967295 && P.siteAt wf pc == some (q, st)) || (decide (v.toNat < 4294967295) && st == some v.toNat)
  | _ => false

def canonS : Sh → List SV → List SV
  | .bool, [⟨.i32, a⟩] => [⟨.i32, mkNot (mkNot a)⟩]
  | _, ss => ss

theorem canonS_ok {θ : Env} {sh : Sh} {x : Val} {ss : List SV} (h : Is θ sh x ss) :
    Is θ sh x (canonS sh ss) ∧ (canonS sh ss).map (val θ) = ss.map (val θ) := by
  cases sh with
  | bool =>
    obtain ⟨b, a, rfl, rfl, e⟩ := h
    have e2 : eval θ (mkNot (mkNot a)) = b2 b := by
      rw [mkNot_eval, mkNot_eval, e]
      cases b <;> decide
    refine ⟨⟨b, _, rfl, rfl, e2⟩, ?_⟩
    show [val θ ⟨.i32, mkNot (mkNot a)⟩] = [val θ ⟨.i32, a⟩]
    unfold val
    rw [e2, e]
  | _ => exact ⟨h, rfl⟩

structure Head where
  know : Know
  pt : Pt
  spot : Spot
  atoms : Nat
  ver : Nat
deriving Repr, Inhabited

structure Ctx where
  P : Prog
  M : Ir.Module
  f : FnId
  wf : Nat
  ar : Nat
  body : Wasm.Body
  cuts : List Nat
  heads : List Head

def finR (C : Ctx) (n : Nat) (w : Spot) (v : Option Arg) : Bool :=
  match C.body.code[w.pc]?, C.M.head? C.f with
  | some i, some h => leaves i w && match h.ret, v with
    | none, none => C.ar == 0
    | some t, some a => !byArea C.M.tab.types (some t) && kind C.M.tab.types t == some a.1 && C.ar == a.2.length && (popS n a.2 w.stack).isSome
    | _, _ => false
  | _, _ => false

def resets (k : Know) (t : SV) : Bool := t.ty == .i32 && fo k.need t.tm == some k.need

def fin (C : Ctx) (k : Know) (w : Spot) : Eff → Bool
  | .ret v => if k.need = 0 then finR C k.need w v else match C.body.code[w.pc]?, w.stack with
    | some (.globalSet 0), t :: st => resets k t && (C.P.asks C.wf (w.pc + 1)).isNone && finR C k.need (w.go st) v
    | _, _ => false
  | .trap q st => match C.body.code[w.pc]?, w.stack with
    | some (.call h), s :: c :: _ => C.P.handler == some h && s.ty == .i32 && c.ty == .i32 &&
        mkLow c.tm == .const (BitVec.ofNat 64 (kindCode q)) && q != .stackOverflow && sayS C.P C.wf w.pc q st s.tm
    | _, _ => false
  | .halt => C.body.code[w.pc]? == some .unreachable
  | _ => false

def storeOk (op : StoreOp) : Sh → Bool
  | .int it => (it.bits == 64 && op == .i64) || (it.bits == 32 && op == .i32) || (it.bits == 16 && op == .b16) || (it.bits == 8 && op == .b8)
  | .bool => op == .b8
  | .ptr => op == .i64
  | _ => false

def wsteps (C : Ctx) (k : Know) : Nat → Spot → Spot
  | 0, w => w
  | n + 1, w => if (C.P.asks C.wf w.pc).isNone then match wnext C.body k w with
    | .to w' => wsteps C k n w'
    | _ => w
    else w

def next8 (t : Tm) : Tm := mkAdd .i64 t (.const 8)

def bare (k : Know) : Know := { k with spans := [], cells := [], ver := k.ver + 1 }

def over (C : Ctx) (k : Know) (p : Pt) (w : Spot) : Eff → Option (Know × Pt × Spot)
  | .store t ty v => match C.body.code[w.pc]?, w.stack, v.2 with
    | some (.store .i64 x), b :: a :: st, [s1, s2] =>
      let ss := (next8 t, 8) :: (t, 16) :: k.spans
      let w1 := wsteps C (bare k) 12 (w.go st)
      match C.body.code[w1.pc]?, w1.stack with
      | some (.store .i64 y), d :: c :: st1 =>
        if a.ty = .i32 ∧ c.ty = .i32 ∧ kind C.M.tab.types ty = some v.1 ∧ (C.M.tab.types.lay ty).size = 16 ∧ sameS k.need b s1 = true ∧
          sameS k.need d s2 = true ∧ covers { k with spans := ss } a.tm x.offset 8 (t, 16) = true ∧
          covers { k with spans := ss } c.tm y.offset 8 (next8 t, 8) = true ∧ closed k p w = true ∧ inT k.atoms k.ver t = true ∧
          inT k.atoms k.ver (next8 t) = true ∧ inS k.atoms k.ver w1.locals = true ∧ inS k.atoms k.ver w1.stack = true ∧
          (C.P.asks C.wf w1.pc).isNone = true ∧ s1.ty = .i64 ∧ s2.ty = .i64
        then some ({ k with spans := ss, ver := k.ver + 1 }, p.next none none, w1.go st1) else none
      | _, _ => none
    | some (.store op x), b :: a :: st, [s] =>
      let ss := (t, op.bytes) :: k.spans
      if a.ty = .i32 ∧ kind C.M.tab.types ty = some v.1 ∧ (C.M.tab.types.lay ty).size = op.bytes ∧ storeOk op v.1 = true ∧
        sameS k.need b s = true ∧ covers { k with spans := ss } a.tm x.offset op.bytes (t, op.bytes) = true ∧ closed k p w = true ∧ inT k.atoms k.ver t = true
      then some ({ k with spans := ss, ver := k.ver + 1 }, p.next none none, w.go st) else none
    | _, _, _ => none
  | .call g res as => match C.body.code[w.pc]?, C.M.head? g with
    | some (.call wg), some h =>
      if callee C.P C.M g wg = true ∧ as.length = h.params.length ∧ takeK C.M.tab.types h.params as = true ∧
        byArea C.M.tab.types h.ret = false ∧ closed k p w = true ∧ (res.isSome = true → h.ret.isSome = true)
      then (popS k.need (flat as).reverse w.stack).bind fun st => match h.ret with
        | none => some ({ k with ver := k.ver + 1 }, p.next none none, w.go st)
        | some t => (kind C.M.tab.types t).map fun sh =>
          let ss := canonS sh (paramSV k.atoms sh.tys)
          ({ k with atoms := k.atoms + ss.length, ver := k.ver + 1 }, p.next res (some (sh, ss)), w.go (ss ++ st))
      else none
    | _, _ => none
  | _ => none

def Head.pin (h : Head) : Tm → Option Nat
  | .atom i => if h.atoms ≤ i then some (i - h.atoms) else none
  | _ => none

def fitE (h : Head) (ps : List Tm) (x y : SV) : Bool := x.ty == y.ty && match h.pin x.tm with
  | some j => ps.getD j (.const 0) == y.tm
  | none => inT h.atoms h.ver x.tm && x.tm == y.tm

def fitL (h : Head) (ps : List Tm) (n : Nat) (x y : SV) : Bool := match h.pin x.tm with
  | some j => sameS n ⟨x.ty, ps.getD j (.const 0)⟩ y
  | none => inT h.atoms h.ver x.tm && sameS n x y

def all2 (f : SV → SV → Bool) : List SV → List SV → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && all2 f xs ys
  | _, _ => false

def Head.ok (h : Head) : Bool := decide (1 < h.atoms ∧ h.atoms ≤ h.know.atoms) && inK { h.know with atoms := h.atoms, ver := h.ver } && h.know.ver == h.ver + 1 && h.pt.pos == 0

def land (h : Head) (ps : List Tm) (k : Know) (blk : Nat) (env : VEnv) (w : Spot) : Bool :=
  (h.ok && h.pt.blk == blk && decide (h.know.need = k.need ∧ h.know.offs = k.offs ∧ h.know.cap = k.cap)) &&
  (h.know.facts.all (fun f => decide (f ∈ k.facts)) && h.know.spans.all (fun f => decide (f ∈ k.spans)) &&
    h.know.cells.all (fun f => decide (f ∈ k.cells))) &&
  h.pt.env.all (fun e => match env.lookup e.1 with | some a => decide (a.1 = e.2.1) && all2 (fitE h ps) e.2.2 a.2 | none => false) &&
  (decide (h.spot.pc = w.pc ∧ h.spot.labels = w.labels) && all2 (fitL h ps k.need) h.spot.locals w.locals &&
    all2 (fitL h ps k.need) h.spot.stack w.stack)

def pairsOf (h : Head) (env : VEnv) (w : Spot) : List (SV × SV) :=
  (h.pt.env.map fun e => match env.lookup e.1 with | some a => e.2.2.zip a.2 | none => []).flatten ++ h.spot.locals.zip w.locals ++ h.spot.stack.zip w.stack

def pins (h : Head) (env : VEnv) (w : Spot) : List Tm :=
  let ps := (pairsOf h env w).filterMap fun x => (h.pin x.1.tm).map fun j => (j, x.2.tm)
  (List.range (h.know.atoms - h.atoms)).map fun j => (ps.lookup j).getD (.const 0)

def meet (C : Ctx) (k : Know) (w : Spot) : Eff → Bool
  | .cut blk env => match wnext C.body k w with
    | .to w' => C.heads.any fun h => land h (pins h env w') k blk env w'
    | _ => false
  | _ => false

def Ctx.box (C : Ctx) : Bool := match C.M.head? C.f with | some h => byArea C.M.tab.types h.ret | none => false

def quits (C : Ctx) (k : Know) (w : Spot) : Bool := C.ar == 0 && (C.P.asks C.wf w.pc).isNone && match C.body.code[w.pc]?, w.stack with
  | some (.globalSet 0), t :: st => resets (bare k) t && (C.P.asks C.wf (w.pc + 1)).isNone && (match C.body.code[w.pc + 1]? with
      | some i => leaves i (w.go st)
      | none => false)
  | some i, _ => k.need == 0 && leaves i w
  | _, _ => false

def finA (C : Ctx) (k : Know) (w : Spot) : Eff → Bool
  | .ret (some (sh, [s1, s2])) => match C.M.head? C.f, C.body.code[w.pc]?, w.stack with
    | some h, some (.store .i64 x), sb :: sa :: st =>
      let w1 := wsteps C (bare k) 12 (w.go st)
      match h.ret, C.body.code[w1.pc]?, w1.stack with
      | some t, some (.store .i64 y), sd :: sc :: st1 =>
        decide (kind C.M.tab.types t = some sh ∧ (C.M.tab.types.lay t).size = 16 ∧ byArea C.M.tab.types (some t) = true ∧ sa.ty = .i32 ∧
          mkLow sa.tm = .low (.atom 1) ∧ x.offset = 0 ∧ sameS k.need sb s1 = true ∧ s1.ty = .i64 ∧ s2.ty = .i64 ∧ sc.ty = .i32 ∧
          mkLow sc.tm = .low (.atom 1) ∧ y.offset = 8 ∧ sameS k.need sd s2 = true ∧ closed k ⟨0, 0, [], []⟩ w = true ∧
          inS k.atoms k.ver [s1, s2] = true ∧ inS k.atoms k.ver w1.locals = true ∧ inS k.atoms k.ver w1.stack = true ∧
          (C.P.asks C.wf w1.pc).isNone = true) && quits C k (wsteps C (bare k) 12 (w1.go st1))
      | _, _, _ => false
    | _, _, _ => false
  | _ => false

def spared (cs : List (Nat × LoadOp × SV)) (j n : Nat) : List (Nat × LoadOp × SV) := cs.filter fun c => decide (c.1 + c.2.1.bytes ≤ j ∨ j + n ≤ c.1)

def overB (C : Ctx) (k : Know) (p : Pt) (w : Spot) : Eff → Option (Know × Pt × Spot)
  | .call g res as => match C.body.code[w.pc]?, C.M.head? g with
    | some (.call wg), some h => match popS k.need (flat as).reverse w.stack, h.ret with
      | some (t0 :: st), some t => match fo k.need t0.tm, kind C.M.tab.types t with
        | some j, some sh =>
          if callee C.P C.M g wg = true ∧ as.length = h.params.length ∧ takeK C.M.tab.types h.params as = true ∧
            byArea C.M.tab.types (some t) = true ∧ closed k p w = true ∧ t0.ty = .i64 ∧ shape C.M.tab.types t = .pair ∧ (C.M.tab.types.lay t).size = 16 ∧
            j + 16 ≤ k.need ∧ apartFrom k.offs j 16 = true ∧ apartFrom k.offs j 8 = true ∧ apartFrom k.offs (j + 8) 8 = true ∧ sh.tys = [.i64, .i64] ∧
            inS k.atoms k.ver st = true
          then some ({ k with cells := (j, .i64, ⟨.i64, .atom k.atoms⟩) :: (j + 8, .i64, ⟨.i64, .atom (k.atoms + 1)⟩) :: spared k.cells j 16,
                              atoms := k.atoms + 2, ver := k.ver + 1 }, p.next res (some (sh, paramSV k.atoms sh.tys)), w.go st)
          else none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | _ => none

def wideOp : Sh → Option (StoreOp × LoadOp)
  | .int it => if it.bits = 64 then some (.i64, .i64) else if it.bits = 32 then some (.i32, .i32) else none
  | .ptr => some (.i64, .i64)
  | _ => none

def partsOk (T : Types) (cs : List (Nat × LoadOp × SV)) (n j : Nat) : Nat → List Ty → List Nat → List Arg → Option Nat
  | cur, [], [], [] => some cur
  | cur, u :: us, o :: os, (sh, [v]) :: as => match wideOp sh with
    | some op => if o = cur ∧ kind T u = some sh ∧ (T.lay u).size = op.1.bytes ∧ storeOk op.1 sh = true ∧
        (cs.any fun c => c.1 == j + cur && c.2.1 == op.2 && sameS n c.2.2 v) = true
      then partsOk T cs n j (cur + op.1.bytes) us os as else none
    | none => none
  | _, _, _, _ => none

def fieldsOf (T : Types) (t : Ty) (n : Nat) : Option (List Ty × List Nat) := match T.key t with
  | .tuple us => some (us, (T.lay t).offs.headD [])
  | .adt _ _ => match T.shape t with
    | .struct us => some (us, (T.lay t).offs.headD [])
    | _ => none
  | .array u _ => some (List.replicate n u, (List.range n).map (· * (T.lay u).size))
  | _ => none

def build (C : Ctx) (p : Pt) : Option (Tm × Ty × List Arg × Pt) :=
  match C.M.block? C.f p.blk with
  | none => none
  | some b => match b.insts[p.pos]?, b.insts[p.pos + 1]? with
    | some i, some i2 => match i.op, i2.op, i.res, i2.res, i2.args, opndsP C.M.tab.types C.P.places C.M.tab.strs p.env i.args with
      | .make, .store, some r, none, [o, .val r'], some as =>
        if r' = r then
          let env := p.env.filter fun e => e.1 != r
          (opndP C.M.tab.types C.P.places C.M.tab.strs env o).bind fun x => (word x.1 x.2).map fun t =>
            (t, C.M.tab.types.pointee ((i2.tys.getD 0 none).getD 0), as, ⟨p.blk, p.pos + 1 + 1, env, []⟩)
        else none
      | _, _, _, _, _, _ => none
    | _, _ => none

def overC (C : Ctx) (k : Know) (w : Spot) (x : Tm × Ty × List Arg × Pt) : Option (Know × Spot) :=
  let T := C.M.tab.types
  let size := (T.lay x.2.1).size
  match C.body.code[w.pc]?, w.stack with
  | some .memoryCopy, c :: s :: d :: st => match fo k.need s.tm, fieldsOf T x.2.1 x.2.2.1.length with
    | some j, some fs =>
      if c.ty = .i32 ∧ s.ty = .i32 ∧ d.ty = .i32 ∧ mkLow c.tm = .const (BitVec.ofNat 64 size) ∧ 0 < size ∧ size < 4294967296 ∧ j + size ≤ k.need ∧
        0 < T.keys.size ∧ partsOk T k.cells k.need j 0 fs.1 fs.2 x.2.2.1 = some size ∧
        covers { k with spans := (x.1, size) :: k.spans } d.tm 0 size (x.1, size) = true ∧ closed k x.2.2.2 w = true ∧ inT k.atoms k.ver x.1 = true
      then some ({ k with spans := (x.1, size) :: k.spans, ver := k.ver + 1 }, w.go st) else none
    | _, _ => none
  | _, _ => none

def afterCall (C : Ctx) (k : Know) (p : Pt) (w : Spot) (ret : Option Ty) (res : Option Vid) (st : List SV) : Option (Know × Pt × Spot) :=
  match ret with
  | none => some ({ k with ver := k.ver + 1 }, p.next none none, w.go st)
  | some t => (kind C.M.tab.types t).map fun sh =>
    let ss := canonS sh (paramSV k.atoms sh.tys)
    ({ k with atoms := k.atoms + ss.length, ver := k.ver + 1 }, p.next res (some (sh, ss)), w.go (ss ++ st))

structure Held where
  callee : FnId
  res : Option Vid
  parts : List Arg
  reg : Vid
  args : List Ir.Opnd
  pt : Pt

def held (C : Ctx) (p : Pt) : Option Held :=
  match C.M.block? C.f p.blk with
  | none => none
  | some b => match b.insts[p.pos]?, b.insts[p.pos + 1]? with
    | some i, some i2 => match i.op, i2.op, i.res, opndsP C.M.tab.types C.P.places C.M.tab.strs p.env i.args with
      | .make, .call g, some r, some as => some ⟨g, i2.res, as, r, i2.args, ⟨p.blk, p.pos + 1, p.env.filter fun e => e.1 != r, []⟩⟩
      | _, _, _, _ => none
    | _, _ => none

def madeOk (T : Types) (k : Know) (t : Ty) (as : List Arg) (s : SV) : Bool :=
  match fo k.need s.tm, fieldsOf T t as.length with
  | some j, some fs => decide (s.ty = .i64 ∧ shape T t = .area ∧ 0 < (T.lay t).size ∧ j + (T.lay t).size ≤ k.need ∧ 0 < T.keys.size) &&
    (partsOk T k.cells k.need j 0 fs.1 fs.2 as == some (T.lay t).size)
  | _, _ => false

def sameL (n : Nat) : List SV → List SV → Bool
  | [], [] => true
  | a :: as, b :: bs => sameS n a b && sameL n as bs
  | _, _ => false

def takeM (C : Ctx) (k : Know) (h : Held) : List Ty → List Ir.Opnd → List SV → Bool
  | [], [], [] => true
  | t :: ts, o :: os, vs => if o = .val h.reg then match vs with
      | s :: vs => madeOk C.M.tab.types k t h.parts s && takeM C k h ts os vs
      | [] => false
    else match opndP C.M.tab.types C.P.places C.M.tab.strs h.pt.env o with
      | some a => kind C.M.tab.types t == some a.1 && sameL k.need a.2 (vs.take a.2.length) && takeM C k h ts os (vs.drop a.2.length)
      | none => false
  | _, _, _ => false

def overM (C : Ctx) (k : Know) (w : Spot) (h : Held) : Option (Know × Pt × Spot) :=
  match C.body.code[w.pc]?, C.M.head? h.callee with
  | some (.call wg), some hd => match (sigOf C.M.tab.types hd).map (·.params.length) with
    | some n =>
      if callee C.P C.M h.callee wg = true ∧ h.args.length = hd.params.length ∧ takeM C k h hd.params h.args (w.stack.take n).reverse = true ∧
        byArea C.M.tab.types hd.ret = false ∧ closed k h.pt w = true ∧ (h.res.isSome = true → hd.ret.isSome = true)
      then afterCall C k h.pt w hd.ret h.res (w.stack.drop n) else none
    | none => none
  | _, _ => none

def hasInd (M : Ir.Module) (f : FnId) : Bool := match M.body? f with
  | some bs => bs.any fun b => b.insts.any fun i => match i.op with | .callInd => true | _ => false
  | none => false

def bigOf (p : Pt) (v : Vid) : Option Big := (p.big.find? fun e => e.1 == v).map (·.2)

def index (T : Types) : Ir.Opnd → Option Nat
  | .int z none => some z.toNat
  | .int z (some t) => match kind T t with
    | some (.int _) => some z.toNat
    | _ => none
  | _ => none

def wideHi (a b : Tm) : Tm :=
  let m := Tm.const 0xffffffff#64
  let c := Tm.const 32#64
  let al := mkBin .i64 .and a m
  let ah := mkBin .i64 .shrU a c
  let bl := mkBin .i64 .and b m
  let bh := mkBin .i64 .shrU b c
  let p0 := mkBin .i64 .mul al bl
  let p1 := mkBin .i64 .mul al bh
  let p2 := mkBin .i64 .mul ah bl
  let mid := mkBin .i64 .add (mkBin .i64 .add (mkBin .i64 .shrU p0 c) (mkBin .i64 .and p1 m)) (mkBin .i64 .and p2 m)
  mkBin .i64 .add (mkBin .i64 .add (mkBin .i64 .add (mkBin .i64 .mul ah bh) (mkBin .i64 .shrU p1 c)) (mkBin .i64 .shrU p2 c)) (mkBin .i64 .shrU mid c)

def part (C : Ctx) (p : Pt) (i : Ir.Inst) : Option (Sum Big Arg) :=
  match i.op, i.args with
  | .make, os => (opndsP C.M.tab.types C.P.places C.M.tab.strs p.env os).map fun as => .inl (.agg as)
  | .enumMake v, os => (opndsP C.M.tab.types C.P.places C.M.tab.strs p.env os).map fun as => .inl (.enm v as)
  | .get, [.val x, o] => match bigOf p x, index C.M.tab.types o with
    | some (.agg as), some n => (as[n]?).map .inr
    | _, _ => none
  | .total .mulWide, [o1, o2] => match opndP C.M.tab.types C.P.places C.M.tab.strs p.env o1, opndP C.M.tab.types C.P.places C.M.tab.strs p.env o2,
      C.M.tab.types.key (i.ty.getD 0) with
    | some (.int ⟨false, 64⟩, [x]), some (.int ⟨false, 64⟩, [y]), .tuple [h, l] =>
      if kind C.M.tab.types h = some (.int ⟨false, 64⟩) ∧ kind C.M.tab.types l = some (.int ⟨false, 64⟩) ∧
        kind C.M.tab.types ((i.tys.getD 0 none).getD 0) = some (.int ⟨false, 64⟩) ∧
        C.M.tab.types.param (.total .mulWide) (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false
      then some (.inl (.agg [(.int ⟨false, 64⟩, [⟨.i64, wideHi x.tm y.tm⟩]), (.int ⟨false, 64⟩, [⟨.i64, mkBin .i64 .mul x.tm y.tm⟩])])) else none
    | _, _, _ => none
  | .enumTag, [.val x] => match bigOf p x, kind C.M.tab.types (i.ty.getD 0) with
    | some (.enm v _), some (.int it) => if it.fits (v : Int) then some (.inr (.int it, [⟨vt it.bits, lit it (v : Int)⟩])) else none
    | _, _ => none
  | .enumGet v f, [.val x] => match bigOf p x with
    | some (.enm k as) => if k = v then (as[f]?).map .inr else none
    | _ => none
  | _, _ => none

def argB (C : Ctx) (p : Pt) (o : Ir.Opnd) : Option (Sum Big Arg) :=
  match (match o with | .val v => bigOf p v | _ => none) with
  | some b => some (.inl b)
  | none => (opndP C.M.tab.types C.P.places C.M.tab.strs p.env o).map .inr

def argsB (C : Ctx) (p : Pt) : List Ir.Opnd → Option (List (Sum Big Arg))
  | [] => some []
  | o :: os => (argB C p o).bind fun q => (argsB C p os).map (q :: ·)

def bindB : List (Vid × Ty) → List (Sum Big Arg) → VEnv × List (Vid × Big) → VEnv × List (Vid × Big)
  | p :: ps, .inl b :: qs, e => bindB ps qs (e.1.filter fun y => y.1 != p.1, (p.1, b) :: e.2.filter fun y => y.1 != p.1)
  | p :: ps, .inr a :: qs, e => bindB ps qs ((p.1, a) :: e.1, e.2.filter fun y => y.1 != p.1)
  | _, _, e => e

def bigJump (C : Ctx) (p : Pt) (t : Ir.Term) : Option Pt :=
  match t with
  | .br t => if t.blk ∈ C.cuts then none else match C.M.block? C.f t.blk, argsB C p t.args with
    | some b, some qs => let r := bindB b.params qs (p.env, p.big); some ⟨t.blk, 0, r.1, r.2⟩
    | _, _ => none
  | _ => none

def bigStep (C : Ctx) (p : Pt) : Option Pt :=
  match C.M.block? C.f p.blk with
  | none => none
  | some b => match b.insts[p.pos]? with
    | none => bigJump C p b.term
    | some i => match i.res, part C p i with
      | some r, some (.inl b) => some ⟨p.blk, p.pos + 1, p.env.filter fun e => e.1 != r, (r, b) :: p.big.filter fun e => e.1 != r⟩
      | some r, some (.inr a) => some (p.keep (some r) (some a))
      | _, _ => none

def loadF (T : Types) (k : Know) (a : Tm) (size : Nat) : List Ty → List Nat → Option (List (Tm × Nat) × List Arg)
  | [], [] => some ([], [])
  | u :: us, o :: os => match kind T u with
    | some sh => if 0 < wide sh ∧ o + wide sh ≤ size then
        (readS k sh (mkAdd .i64 a (.const (BitVec.ofNat 64 o)))).bind fun r => (loadF T k a size us os).map fun q => (r.1 ++ q.1, (sh, r.2) :: q.2)
      else none
    | none => none
  | _, _ => none

def loadParts (T : Types) (t : Ty) : Option (List Ty × List Nat) := match T.key t with
  | .array _ _ => none
  | _ => fieldsOf T t 0

def bigLoad (C : Ctx) (k : Know) (p : Pt) : Option (Know × Pt) :=
  match C.M.block? C.f p.blk with
  | none => none
  | some b => match b.insts[p.pos]? with
    | none => none
    | some i => match i.op, i.res, opndsP C.M.tab.types C.P.places C.M.tab.strs p.env i.args with
      | .load, some r, some [x] => match word x.1 x.2, loadParts C.M.tab.types (i.ty.getD 0) with
        | some t, some fs =>
          let size := (C.M.tab.types.lay (i.ty.getD 0)).size
          if 0 < size ∧ 0 < C.M.tab.types.keys.size then (loadF C.M.tab.types k t size fs.1 fs.2).map fun q =>
            ({ k with spans := q.1 ++ k.spans }, ⟨p.blk, p.pos + 1, p.env.filter fun e => e.1 != r, (r, .agg q.2) :: p.big.filter fun e => e.1 != r⟩)
          else none
        | _, _ => none
      | _, _, _ => none

def pending (C : Ctx) (p : Pt) : Bool := match C.M.block? C.f p.blk with
  | some b => match b.insts[p.pos]? with
    | some i => match i.op with | .callInd => true | _ => false
    | none => false
  | none => false

def overV (C : Ctx) (k : Know) (p : Pt) (w : Spot) : Option (Know × Pt × Spot) :=
  match C.M.block? C.f p.blk with
  | none => none
  | some b => match b.insts[p.pos]? with
    | none => none
    | some i => match i.op, i.args with
      | .callInd, o :: os => match opndP C.M.tab.types C.P.places C.M.tab.strs p.env o, opndsP C.M.tab.types C.P.places C.M.tab.strs p.env os,
          C.body.code[w.pc]?, w.stack with
        | some (.code, [c1, c2]), some as, some (.callIndirect ty), s1 :: s2 :: st0 => match popS k.need (flat as).reverse st0 with
          | some st =>
            if hasInd C.M C.f = true ∧ sameS k.need s1 ⟨.i32, c1.tm⟩ = true ∧ sameS k.need s2 c2 = true ∧
              takeK C.M.tab.types ((i.tys.drop 1).map (·.getD 0)) as = true ∧ byArea C.M.tab.types i.ty = false ∧ closed k p w = true ∧
              siteOk C.P C.M ((i.tys.drop 1).map (·.getD 0)) i.ty ty = true ∧ (i.res.isSome = true → i.ty.isSome = true) ∧ inS k.atoms k.ver st = true
            then afterCall C k p w i.ty i.res st else none
          | none => none
        | _, _, _, _ => none
      | _, _ => none

def fills (C : Ctx) (k : Know) (w : Spot) : Option (Know × Spot) :=
  match C.body.code[w.pc]?, w.stack with
  | some .memoryFill, c :: v :: d :: st => match fo k.need d.tm, mkLow c.tm with
    | some j, .const z =>
      if c.ty = .i32 ∧ v.ty = .i32 ∧ d.ty = .i32 ∧ (C.P.asks C.wf w.pc).isNone = true ∧ z.toNat < 4294967296 ∧ j + z.toNat ≤ k.need ∧
        apartFrom k.offs j z.toNat = true
      then some ({ k with cells := awayFrom j z.toNat k.cells }, w.go st) else none
    | _, _ => none
  | _, _ => none

def chunks (k : Know) (op : LoadOp) (s : Tm) (j : Nat) : Nat → Option (List (Nat × LoadOp × SV))
  | 0 => some []
  | m + 1 => (chunks k op s j m).bind fun cs => (loadS k op s (op.bytes * m)).map fun v => (j + op.bytes * m, op, v) :: cs

def copies (C : Ctx) (k : Know) (w : Spot) : Option (Know × Spot) :=
  match C.body.code[w.pc]?, w.stack with
  | some .memoryCopy, c :: s :: d :: st => match fo k.need d.tm, mkLow c.tm with
    | some j, .const z =>
      let op := if z.toNat % 8 = 0 then LoadOp.i64 else .i32
      let m := z.toNat / op.bytes
      match chunks k op s.tm j m with
      | some cs =>
        if c.ty = .i32 ∧ s.ty = .i32 ∧ d.ty = .i32 ∧ (C.P.asks C.wf w.pc).isNone = true ∧ z.toNat < 4294967296 ∧ j + z.toNat ≤ k.need ∧
          apartFrom k.offs j z.toNat = true ∧ 0 < m ∧ z.toNat = op.bytes * m ∧ (cs.all fun c => apartFrom k.offs c.1 c.2.1.bytes) = true
        then some ({ k with cells := cs ++ awayFrom j z.toNat k.cells }, w.go st) else none
      | none => none
    | _, _ => none
  | _, _ => none

def shifts (C : Ctx) (k : Know) (w : Spot) : Option (Know × Spot) :=
  match C.body.code[w.pc]?, w.stack with
  | some .memoryCopy, c :: s :: d :: st => match fo k.need d.tm, mkLow c.tm, fo k.need s.tm with
    | some j, .const z, some i =>
      let cs := (k.cells.filter fun c => decide (i ≤ c.1 ∧ c.1 + c.2.1.bytes ≤ i + z.toNat)).map fun c => (j + (c.1 - i), c.2)
      if c.ty = .i32 ∧ s.ty = .i32 ∧ d.ty = .i32 ∧ (C.P.asks C.wf w.pc).isNone = true ∧ z.toNat < 4294967296 ∧ j + z.toNat ≤ k.need ∧
        apartFrom k.offs j z.toNat = true ∧ i + z.toNat ≤ k.need ∧ (cs.all fun c => apartFrom k.offs c.1 c.2.1.bytes) = true
      then some ({ k with cells := cs ++ awayFrom j z.toNat k.cells }, w.go st) else none
    | _, _, _ => none
  | _, _ => none

def bulk (C : Ctx) (k : Know) (w : Spot) : Option (Know × Spot) := match fills C k w with
  | some y => some y
  | none => (copies C k w).or (shifts C k w)

def go (C : Ctx) : Nat → Know → Pt → Spot → Bool
  | 0, _, _, _ => false
  | n + 1, k, p, w => match bulk C k w with
  | some y => go C n y.1 p y.2
  | none => match inext C.P C.M C.f C.cuts k p with
    | .wrong => true
    | .stop => match build C p with
      | none => match held C p with
        | none => match bigStep C p with
          | some p' => go C n k p' w
          | none => match bigLoad C k p with
          | some y => go C n y.1 y.2 w
          | none => pending C p && (C.P.asks C.wf w.pc).isNone && match overV C k p w with
          | some y => go C n y.1 y.2.1 y.2.2
          | none => match wnext C.body k w with
            | .to w' => go C n k p w'
            | .put w' i op v => go C n (k.put i op v) p w'
            | .ask t => go C n (k.learn t true) p w && go C n (k.learn t false) p w
            | .stop => false
        | some x => (C.P.asks C.wf w.pc).isNone && match overM C k w x with
          | some y => go C n y.1 y.2.1 y.2.2
          | none => match wnext C.body k w with
            | .to w' => go C n k p w'
            | .put w' i op v => go C n (k.put i op v) p w'
            | .ask t => go C n (k.learn t true) p w && go C n (k.learn t false) p w
            | .stop => false
      | some x => (C.P.asks C.wf w.pc).isNone && match overC C k w x with
        | some y => go C n y.1 x.2.2.2 y.2
        | none => match wnext C.body k w with
          | .to w' => go C n k p w'
          | .put w' i op v => go C n (k.put i op v) p w'
          | .ask t => go C n (k.learn t true) p w && go C n (k.learn t false) p w
          | .stop => false
    | .to k' p' => go C n k' p' w
    | .ask t => go C n (k.learn t true) p w && go C n (k.learn t false) p w
    | .eff e => (C.P.asks C.wf w.pc).isNone && (fin C k w e || meet C k w e || finA C k w e || match over C k p w e with
      | some x => go C n x.1 x.2.1 x.2.2
      | none => match overB C k p w e with
      | some x => go C n x.1 x.2.1 x.2.2
      | none => match wnext C.body k w with
        | .to w' => go C n k p w'
        | .put w' i op v => go C n (k.put i op v) p w'
        | .ask t => go C n (k.learn t true) p w && go C n (k.learn t false) p w
        | .stop => false)

structure Rel (C : Ctx) (own : List Region) (m0 : Mem) (a0 : Wasm.State) (rest : List Wasm.Frame) (θ : Env) (k : Know) (p : Pt) (w : Spot)
    (s : Ir.State) (a : Wasm.State) : Prop where
  ir : ∃ fi, s.frames = [fi] ∧ Here C.f own θ p fi
  frames : a.frames = frameOf θ C.wf C.ar w :: rest
  left : a.left = a0.left
  top : (θ.atom 0).toNat = sp a0
  area : C.box = true → 1 < k.atoms ∧ ∀ fr, a0.frames = fr :: rest → fr.locals[0]? = some (.i64 (θ.atom 1))
  globals : ∃ v gs, a0.globals = .i32 v :: gs ∧ a.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs
  mine : own = slotsAt θ k.need k.offs
  offs : ∀ o ∈ k.offs, o.1 < k.need
  cap : k.cap ≤ C.P.lo
  keeps : Keeps C.P C.M C.f own m0 a0 s.mem a
  knows : Knows θ a.mem k

def Told (P : Prog) (q : Ir.TrapKind) (st : Option Nat) (a : Wasm.State) : Prop :=
  ∃ h b fr rest tl w pc, P.handler = some h ∧ a.frames = fr :: rest ∧ P.mod.body? fr.fn = some b ∧ b.code[fr.pc]? = some (.call h) ∧
    fr.stack = .i32 (BitVec.ofNat 32 (2 ^ 32 - 1)) :: .i32 (BitVec.ofNat 32 (kindCode q)) :: tl ∧
    a.at? = some (w, pc) ∧ P.siteAt w pc = some (q, st)

def Mute (W : World) : Prop := ∀ as m r seen m', ¬ W.outside (.sys .wasmUnreachable) as m r seen m'

def Quiet (P : Prog) : Prop := ∀ q st a, Told P q st a → Tells P q st a

theorem quiet_all (P : Prog) : Quiet P := by
  rintro q st a ⟨h, b, fr, rest, tl, w, pc, h1, h2, h3, h4, h5, h6, h7⟩
  exact .inr ⟨h, b, fr, rest, 2 ^ 32 - 1, tl, h1, h2, h3, h4, h5, .inr ⟨rfl, .inr ⟨w, pc, h6, h7⟩⟩⟩

theorem Knows.learn {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) (t : Tm) :
    (Knows θ g (k.learn t true)) ∨ Knows θ g (k.learn t false) := by
  by_cases h : eval θ t = 0
  · exact .inr ⟨learnN_holds 3 K.facts ⟨fun e => absurd h e, fun e => (nomatch e)⟩, ⟨K.view.size, K.view.get⟩, K.spans, K.size, K.base, K.cells⟩
  · exact .inl ⟨learnN_holds 3 K.facts ⟨fun _ => rfl, fun _ => h⟩, ⟨K.view.size, K.view.get⟩, K.spans, K.size, K.base, K.cells⟩

theorem cell_scr {θ : Env} {need : Nat} {offs : List (Nat × Nat)} (hb : need ≤ (θ.atom 0).toNat) {i n j : Nat} (h1 : i + n ≤ need)
    (h2 : apartFrom offs i n = true) (hj : j < n) : Scr θ need offs ((θ.atom 0).toNat - need + i + j) := by
  refine ⟨by omega, by omega, fun o ho => ?_⟩
  have := List.all_eq_true.mp h2 o ho
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem Knows.bump {θ θ' : Env} {g g' : Memory} {k : Know} (K : Knows θ g k) (S : Same k.atoms k.ver θ θ') (c : inK k = true)
    (hz : g.size ≤ g'.size) (h32 : g'.size ≤ 2 ^ 32) (hm : θ'.mem (k.ver + 1) = g')
    (hc : ∀ y, Scr θ k.need k.offs y → g'.get y = g.get y) (n : Nat) : Knows θ' g' { k with ver := k.ver + 1, atoms := n } := by
  unfold inK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := c
  have hb := K.base
  refine ⟨S.facts c1 K.facts, ⟨by show (θ'.mem (k.ver + 1)).size = _; rw [hm], fun x _ => by show (θ'.mem (k.ver + 1)).get x = _; rw [hm]⟩,
    S.spans c0 c2 hz K.spans, h32, ?_, ?_⟩
  · show k.need ≤ (θ'.atom 0).toNat ∧ (θ'.atom 0).toNat ≤ g'.size ∧ (θ'.atom 0).toNat < 2 ^ 32
    rw [S.atom 0 c0]
    exact ⟨hb.1, Nat.le_trans hb.2.1 hz, hb.2.2⟩
  · intro c hc'
    obtain ⟨h1, h2, h3⟩ := K.cells c hc'
    refine ⟨h1, h2, ?_⟩
    show c.2.1.value (Ir.nat (g'.slice ((θ'.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = val θ' c.2.2
    have e : g'.slice ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes = g.slice ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes := by
      unfold Memory.slice
      exact List.map_congr_left fun j hj => hc _ (cell_scr hb.1 h1 h2 (List.mem_range.mp hj))
    have e2 := S.eval (List.all_eq_true.mp c3 c hc')
    rw [S.atom 0 c0, e, h3]
    unfold val
    rw [e2]

theorem Knows.based {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) : Based θ k.need := ⟨K.base.1, K.base.2.2⟩

section Rel

variable {C : Ctx} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k k' : Know} {p : Pt} {w : Spot}
    {s : Ir.State} {a : Wasm.State} {args : List Val}

theorem Rel.learn (R : Rel C own m0 a0 rest θ k p w s a) (t : Tm) :
    Rel C own m0 a0 rest θ (k.learn t true) p w s a ∨ Rel C own m0 a0 rest θ (k.learn t false) p w s a := by
  rcases R.knows.learn t with h | h
  · exact .inl ⟨R.ir, R.frames, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, R.keeps, h⟩
  · exact .inr ⟨R.ir, R.frames, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, R.keeps, h⟩

theorem Rel.at_sp (R : Rel C own m0 a0 rest θ k p w s a) : WasmLeaf.sp a = (θ.atom 0).toNat - k.need := by
  obtain ⟨v, gs, _, h⟩ := R.globals
  have hb := R.knows.base
  have := frT_ok (j := 0) hb.1 hb.2.2 (Nat.zero_le _)
  rw [sp_of h, lo_toNat, this]
  omega

theorem Rel.outside (R : Rel C own m0 a0 rest θ k p w s a) {i n j : Nat} (h1 : i + n ≤ k.need) (h2 : apartFrom k.offs i n = true)
    (hj : j < n) {y : Ir.Word} (hy : y.toNat = (θ.atom 0).toNat - k.need + i + j) : ∀ r ∈ own, r.has y 1 = false := by
  intro r hr
  rw [R.mine] at hr
  obtain ⟨o, ho, rfl⟩ := regs_mem hr
  have h3 := (cell_scr R.knows.base.1 h1 h2 hj).2.2 o ho
  have hb := R.knows.base
  have := R.offs o ho
  cases h4 : Region.has _ y 1 with
  | false => rfl
  | true =>
    rw [Ir.Region.has_one] at h4
    dsimp only at h4
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h4
    omega

theorem Rel.clear (E : Enter C.P C.M C.f args m0 a0) (H : Above C.P C.M C.f) (R : Rel C own m0 a0 rest θ k p w s a) : Clear θ k s.mem := by
  intro r hr x hx
  refine ⟨fun h => ?_, Nat.le_trans R.cap (R.keeps.floor E H r hr x hx)⟩
  have hs := R.at_sp
  have ht := R.top
  have hb := R.knows.base
  have := R.keeps.clear E (x := x) ⟨by have := h.1; omega, by have := h.2.1; omega⟩ (fun q hq => ?_) r hr
  · rw [hx] at this; cases this
  · rw [R.mine] at hq
    obtain ⟨o, ho, rfl⟩ := regs_mem hq
    have h3 := h.2.2 o ho
    have := R.offs o ho
    cases h4 : Region.has _ x 1 with
    | false => rfl
    | true =>
      rw [Ir.Region.has_one] at h4
      dsimp only at h4
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h4
      omega

theorem Rel.low (R : Rel C own m0 a0 rest θ k p w s a) : ∀ r ∈ own, r.base.toNat < sp a0 := by
  intro r hr
  rw [R.mine] at hr
  obtain ⟨o, ho, rfl⟩ := regs_mem hr
  have := R.offs o ho
  have := R.top
  have hb := R.knows.base
  show (BitVec.ofNat 64 _).toNat < _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Rel

end WasmLeaf.Path

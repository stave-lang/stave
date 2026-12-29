import Leaf.CallSetSplit
import A64Leaf.Agg

set_option autoImplicit false

namespace Leaf.CallA

open Ir (Module FnId Block Inst Head)
open A64Leaf (Code TrapEnv CheckConfig FnHint LocHint BlockHint checkLeafBodyOps isScalarTy Refusal CutSpec CutBinding CutPlace
  FrameMode Known resolveCuts checkBlock checkPrologue hasNonNopSetup closeFn calleeSavedNoLr bodyOf needsCut guessLocs factsAt heldAt)
open A64Leaf.Agg (argRegs)
open Leaf.Split (Piece calls sited splitFn)

structure Callee where
  base : BitVec 64
  size : Nat
  push : Bool := false
  deriving DecidableEq, Repr

structure Info where
  calls : List FnId
  size : Nat
  own : Nat
  deriving DecidableEq, Repr

def each {α : Type} (f : α → Except Refusal Unit) : List α → Except Refusal Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .ok () => each f xs
    | .error e => .error e

theorem each_ok {α : Type} {f : α → Except Refusal Unit} : ∀ {xs : List α}, each f xs = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => nomatch hx
  | x :: xs, h, y, hy => by
    unfold each at h
    split at h
    · rename_i h1
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact each_ok h y hy
    · cases h

theorem unless_ok {α : Type} {c : Bool} {e : Refusal} {x : Except Refusal α} {y : α} (h : (if !c then .error e else x) = .ok y) :
    c = true ∧ x = .ok y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

def areaOf (h : Head) : Nat := 8 * (h.params.length - argRegs.length)

def argLoc (j : Nat) : Loc A64.Reg :=
  match argRegs[j]? with
  | some r => .reg r
  | none => .mem (8 * (j - argRegs.length))

def callAbi (h : Head) : Abi A64.Reg :=
  ⟨(List.range h.params.length).map fun j => [argLoc j], if h.ret.isSome then [0#5] else [], areaOf h, none⟩

def argPlace (j : Nat) : CutPlace :=
  match argRegs[j]? with
  | some r => .reg r
  | none => .slotSp (8 * (j - argRegs.length)) 8

def keptPlace (area locals : Nat) : CutPlace → Bool
  | .reg r => decide (r ∈ calleeSavedNoLr)
  | .slotSp off size => decide (area ≤ off ∧ off + size ≤ locals)
  | .const _ => true
  | .addr _ _ => false

def nextBind (locals : Nat) (hd : Head) (I : Inst) (K : CutSpec) (q : CutBinding) : Bool :=
  decide (I.res = some q.vid ∧ hd.ret = some q.ty ∧ q.place = .reg 0#5 ∧ q.mode = .canon) ||
    (decide (I.res ≠ some q.vid ∧ q ∈ K.bindings) && keptPlace (areaOf hd) locals q.place)

def nextOk (locals : Nat) (tbl : Known) (cuts : List CutSpec) (cs : Array Block) (src : Array Piece) (hd : Head) (I : Inst)
    (K : CutSpec) (b i : Nat) (N : CutSpec) : Bool :=
  decide (src[N.blk]? = some (.part b (i + 1)) ∧ N.blk ≠ 0 ∧ N.pc = K.pc + 4#64 ∧ N.saved = K.saved ∧ N.spDelta = K.spDelta ∧
      factsAt tbl N.blk = [] ∧ heldAt tbl N.blk = []) && (cs[N.blk]?).isSome &&
    N.bindings.all (nextBind locals hd I K)

def sentBind (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Opnd) (q : CutBinding) : Option CutBinding :=
  (ps.zip as).findSome? fun x => match x.2 with
    | .val v => if x.1 = (q.vid, q.ty) then some { q with vid := v } else none
    | _ => none

def hopOk (locals : Nat) (tbl : Known) (cuts : List CutSpec) (blocks cs : Array Block) (src : Array Piece) (hd : Head) (I : Inst)
    (K : CutSpec) (b i : Nat) (N : CutSpec) : Bool :=
  match blocks[K.blk + 1]? with
  | some C => match C.term with
    | .br t => match blocks[t.blk]?, N.bindings.mapM (sentBind ((blocks[t.blk]?.map (·.params)).getD []) t.args) with
      | some _, some qs =>
        decide (C.insts = #[] ∧ t.blk = N.blk ∧ N.blk ≠ 0 ∧ sited src N.blk = false ∧ factsAt tbl N.blk = [] ∧ heldAt tbl N.blk = []) &&
          nextOk locals tbl cuts cs src hd I K b i { N with blk := K.blk + 1, bindings := qs }
      | _, _ => false
    | _ => false
  | none => false

def argOk (K : CutSpec) (C : Block) (hd : Head) (j : Nat) : Bool :=
  match C.params[j]?, hd.params[j]? with
  | some p, some t => decide ((⟨p.1, t, argPlace j, .canon⟩ : CutBinding) ∈ K.bindings)
  | _, _ => false

def outside (d : Callee) (x : BitVec 64) : Bool := decide (x.toNat < d.base.toNat ∨ d.base.toNat + d.size ≤ x.toNat)

def siteCheck (M : Module) (f : FnId) (c : Code) (who : FnId → Option Callee) (fm : FrameMode) (tbl : Known) (cuts : List CutSpec)
    (bs blocks cs : Array Block) (src : Array Piece) (K : CutSpec) : Except Refusal FnId :=
  match src[K.blk]?, cs[K.blk]?, fm with
  | some (.site b i), some C, .leafFrame locals [] =>
    match bs[b]? with
    | none => .error (.badBlockHint K.blk "no such block")
    | some B =>
      match B.insts[i]? with
      | none => .error (.badBlockHint b "no such instruction")
      | some I =>
        match calls I with
        | none => .error (.badBlockHint b "not a call")
        | some g =>
          match M.head? g, M.block? g 0, who g with
          | some hd, some b0, some d =>
            match c.decodeAt K.pc with
            | some (_, .bl imm) =>
              if !(hd.hasBody && !hd.variadic) then .error (.unsupportedAbi s!"callee {g} is variadic or has no body")
              else if !decide (b0.params.map Prod.snd = hd.params) then .error (.unsupportedAbi s!"parameters of callee {g}")
              else if !(decide (hd.params.length ≤ argRegs.length) || d.push) then
                .error (.unsupportedAbi s!"callee {g} takes arguments on the stack and does not begin with its frame record")
              else if !hd.params.all (isScalarTy M.tab.types) then .error (.unsupportedAbi s!"callee {g} has a parameter that is not scalar")
              else if !hd.ret.toList.all (isScalarTy M.tab.types) then .error (.unsupportedAbi s!"callee {g} has a result that is not scalar")
              else if !decide (I.args.length = hd.params.length) then .error (.badBlockHint b s!"another number of arguments for callee {g}")
              else if !(I.ty.isNone || decide (hd.ret = I.ty)) then .error (.badBlockHint b s!"another result type for callee {g}")
              else if !decide (K.blk ≠ 0) then .error (.badBlockHint b "a call at the entry")
              else if !decide (K.pc.toNat % 4 = 0 ∧ c.inBounds K.pc 4 = true) then .error (.badCodeBounds K.pc)
              else if !decide (K.spDelta = -((16 + locals : Nat) : Int)) then .error (.badSp K.pc "the call is not at the bottom of the frame")
              else if !decide (areaOf hd ≤ locals) then .error (.badSp K.pc "no room for the stack arguments")
              else if !(K.saved.all fun p => decide (8 ≤ p.2 ∧ p.2 + areaOf hd ≤ locals)) then .error (.badPrologue K.pc "saved registers outside the frame")
              else if !decide (K.pc + (imm.signExtend 64 <<< 2) = d.base) then .error (.badBranchTarget b K.pc (K.pc + (imm.signExtend 64 <<< 2)))
              else if !(decide (g = f) || outside d (K.pc + 4#64)) then .error (.badBlockHint b "return address in the callee")
              else if !(List.range hd.params.length).all (argOk K C hd) then
                .error (.badBlockHint b s!"an argument of callee {g} is in another place")
              else if !(cuts.any (nextOk locals tbl cuts cs src hd I K b i) || cuts.any (hopOk locals tbl cuts blocks cs src hd I K b i) ||
                  decide (i + 1 = B.insts.size ∧ B.term = .unreachable)) then
                .error (.badBlockHint b s!"after the call of {g} a value is not where it was")
              else .ok g
            | _ => .error (.badBlockHint b "no call instruction")
          | _, _, _ => .error (.badBlockHint b s!"callee {g} is not known")
  | _, _, _ => .error (.badBlockHint K.blk "not a call site of a function with a frame")

structure SiteGood (M : Module) (f : FnId) (c : Code) (who : FnId → Option Callee) (locals : Nat) (tbl : Known) (cuts : List CutSpec)
    (bs blocks cs : Array Block) (src : Array Piece) (K : CutSpec) (g : FnId) (b i : Nat) (B C b0 : Block) (I : Inst) (hd : Head)
    (d : Callee) (w : BitVec 32) (imm : BitVec 26) : Prop where
  piece : src[K.blk]? = some (.site b i)
  here : cs[K.blk]? = some C
  block : bs[b]? = some B
  inst : B.insts[i]? = some I
  call : calls I = some g
  head : M.head? g = some hd
  first : M.block? g 0 = some b0
  who : who g = some d
  code : c.decodeAt K.pc = some (w, .bl imm)
  hasBody : hd.hasBody = true
  variadic : hd.variadic = false
  params : b0.params.map Prod.snd = hd.params
  few : hd.params.length ≤ argRegs.length ∨ d.push = true
  scalar : ∀ t ∈ hd.params, isScalarTy M.tab.types t = true
  scalarRet : ∀ t, hd.ret = some t → isScalarTy M.tab.types t = true
  count : I.args.length = hd.params.length
  ty : (I.ty.isNone || decide (hd.ret = I.ty)) = true
  later : K.blk ≠ 0
  aligned : K.pc.toNat % 4 = 0
  inside : c.inBounds K.pc 4 = true
  bottom : K.spDelta = -((16 + locals : Nat) : Int)
  room : areaOf hd ≤ locals
  saved : ∀ p ∈ K.saved, 8 ≤ p.2 ∧ p.2 + areaOf hd ≤ locals
  target : K.pc + (imm.signExtend 64 <<< 2) = d.base
  away : g ≠ f → outside d (K.pc + 4#64) = true
  args : ∀ j, j < hd.params.length → argOk K C hd j = true
  next : (∃ N ∈ cuts, nextOk locals tbl cuts cs src hd I K b i N = true) ∨
    (∃ N ∈ cuts, hopOk locals tbl cuts blocks cs src hd I K b i N = true) ∨ (i + 1 = B.insts.size ∧ B.term = .unreachable)

theorem site_good {M : Module} {f : FnId} {c : Code} {who : FnId → Option Callee} {fm : FrameMode} {tbl : Known} {cuts : List CutSpec}
    {bs blocks cs : Array Block} {src : Array Piece} {K : CutSpec} {g : FnId} (h : siteCheck M f c who fm tbl cuts bs blocks cs src K = .ok g) :
    ∃ locals b i B C b0 I hd d w imm, fm = .leafFrame locals [] ∧
      SiteGood M f c who locals tbl cuts bs blocks cs src K g b i B C b0 I hd d w imm := by
  unfold siteCheck at h
  split at h
  case h_2 => cases h
  rename_i b i C locals hs hC
  split at h
  · cases h
  rename_i B hB
  split at h
  · cases h
  rename_i I hI
  split at h
  · cases h
  rename_i g' hg
  split at h
  case h_2 => cases h
  rename_i hd b0 d h1 h2 h3
  split at h
  case h_2 => cases h
  rename_i w imm hdec
  obtain ⟨k1, h⟩ := unless_ok h
  obtain ⟨k2, h⟩ := unless_ok h
  obtain ⟨k3, h⟩ := unless_ok h
  obtain ⟨k4, h⟩ := unless_ok h
  obtain ⟨k5, h⟩ := unless_ok h
  obtain ⟨k6, h⟩ := unless_ok h
  obtain ⟨k7, h⟩ := unless_ok h
  obtain ⟨k8, h⟩ := unless_ok h
  obtain ⟨p1, h⟩ := unless_ok h
  obtain ⟨p2, h⟩ := unless_ok h
  obtain ⟨p4, h⟩ := unless_ok h
  obtain ⟨p3, h⟩ := unless_ok h
  obtain ⟨k9, h⟩ := unless_ok h
  obtain ⟨k10, h⟩ := unless_ok h
  obtain ⟨k11, h⟩ := unless_ok h
  obtain ⟨k12, h⟩ := unless_ok h
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k1
  have p1 := of_decide_eq_true p1
  refine ⟨locals, b, i, B, C, b0, I, hd, d, w, imm, rfl, hs, hC, hB, hI, hg, h1, h2, h3, hdec, k1.1, k1.2, of_decide_eq_true k2,
    by simpa using k3, List.all_eq_true.mp k4, fun t ht => List.all_eq_true.mp k5 t (by rw [ht]; exact List.mem_singleton_self t),
    of_decide_eq_true k6, k7, of_decide_eq_true k8, p1.1, p1.2, of_decide_eq_true p2, of_decide_eq_true p4,
    fun p hp => of_decide_eq_true (List.all_eq_true.mp p3 p hp), of_decide_eq_true k9, fun hn => ?_,
    fun j hj => List.all_eq_true.mp k11 j (List.mem_range.mpr hj), ?_⟩
  · rcases Bool.or_eq_true_iff.mp k10 with h | h
    · exact absurd (of_decide_eq_true h) hn
    · exact h
  · rcases Bool.or_eq_true_iff.mp k12 with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .inl (List.any_eq_true.mp h)
      · exact .inr (.inl (List.any_eq_true.mp h))
    · exact .inr (.inr (of_decide_eq_true h))

def callOffs (c : Code) : List (Nat × BitVec 64) :=
  (List.range (c.size / 4)).filterMap fun k =>
    match c.decodeAt (c.base + BitVec.ofNat 64 (4 * k)) with
    | some (_, .bl imm) => some (4 * k, c.base + BitVec.ofNat 64 (4 * k) + (imm.signExtend 64 <<< 2))
    | _ => none

def blockStart (hint : FnHint) (b : Nat) : Option Nat :=
  if b = 0 then some 0
  else hint.blocks.findSome? fun h => match h with
    | .atPc b' off => if b' = b then some off else none
    | _ => none

def blockEnd (hint : FnHint) (c : Code) (b lo : Nat) : Nat :=
  hint.blocks.foldl (fun hi h => match h with
    | .atPc b' off => if b' ≠ b ∧ lo < off ∧ off < hi then off else hi
    | _ => hi) c.size

structure SiteAt where
  blk : Nat
  next : Nat
  lo : Nat
  hi : Nat

def callAt (bs : Array Block) (b i : Nat) : Option FnId := (bs[b]?.bind fun B => B.insts[i]?).bind calls

def siteAts (hint : FnHint) (c : Code) (who : FnId → Option Callee) (bs : Array Block) (src : Array Piece) : List SiteAt :=
  let offs := callOffs c
  let sites : List (Nat × Nat × Nat) := (List.range src.size).filterMap fun k => match (src[k]? : Option Piece) with
    | some (.site b i) => some (k, b, i)
    | _ => none
  sites.filterMap fun (k, b, i) =>
    (blockStart hint b).bind fun lo =>
      let hi := blockEnd hint c b lo
      let nth := (sites.filter fun s => s.2.1 == b && decide (s.2.2 < i) && callAt bs s.2.1 s.2.2 == callAt bs b i).length
      let to := ((callAt bs b i).bind who).map (·.base)
      let mine := offs.filter fun o => decide (lo ≤ o.1) && decide (o.1 < hi) && some o.2 == to
      (mine[nth]?).map fun o => ⟨k, k + 1, o.1, o.1 + 4⟩

def hintAt : CutPlace → A64Leaf.Place
  | .reg r => .regX r.toNat
  | .slotSp off size => .slotSp off size
  | .const v => .const v
  | .addr off _ => .slotAddr off

def earlyEntry (M' : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : FnId) : Nat :=
  match resolveCuts M' c hint tenv f with
  | .ok (fm, K :: _) => match checkPrologue c fm K with
    | .ok after => (after - c.base).toNat
    | .error _ => hint.entryOff
  | _ => hint.entryOff

def splitHint (hint : FnHint) (c : Code) (who : FnId → Option Callee) (bs cs : Array Block) (src : Array Piece) : FnHint :=
  let ats := siteAts hint c who bs src
  let hop := fun (s : SiteAt) => (cs[s.next]? : Option Block).bind fun C => match C.term with
    | .br t => if C.insts.isEmpty && hint.blocks.contains (.atPc t.blk s.hi) then some t.blk else none
    | _ => none
  let ends := fun (s : SiteAt) => (hop s).isSome ||
    ((cs[s.next]? : Option Block).map fun C => C.insts.isEmpty && decide (C.term = .unreachable)).getD false
  let blocks := ats.flatMap fun s => (if s.lo = hint.entryOff then [] else [BlockHint.atPc s.blk s.lo]) ++
    (if ends s then [] else [.atPc s.next s.hi])
  let locs := ats.flatMap fun s =>
    let C := (cs[s.blk]?).getD ⟨[], #[], .unreachable⟩
    let N := (cs[s.next]?).getD ⟨[], #[], .unreachable⟩
    let args := C.params.zipIdx.map fun p => (⟨p.1.1, hintAt (argPlace p.2), s.lo, s.lo + 1, false⟩ : LocHint)
    let res := N.params.map fun p => (⟨p.1, .regX 0, s.hi, s.hi + 1, false⟩ : LocHint)
    let kept := (hint.locs.filter fun l => decide (l.lo ≤ s.hi) && decide (s.hi < l.hi)).map fun l => { l with lo := s.lo, hi := s.lo + 1 }
    args ++ res ++ kept
  let old := hint.blocks.filter fun h => match h with
    | .atPc b off => b == 0 || !(ats.any fun s => (s.hi == off && hop s != some b) || s.lo == off)
    | _ => true
  { hint with blocks := old ++ blocks, locs := locs ++ hint.locs, relocs := [], facts := false }

def isCut (src : Array Piece) (b : Nat) : Bool :=
  match src[b]? with
  | some (.site _ _) => true
  | some (.part _ i) => i != 0
  | none => false

def hopsTo (cs : Array Block) (src : Array Piece) : List Ir.Bid :=
  (List.range cs.size).filterMap fun k => (cs[k]? : Option Block).bind fun C => match C.term with
    | .br t => if isCut src k && C.insts.isEmpty then some t.blk else none
    | _ => none

def followCalls (M1 : Module) (c : Code) (tenv : TrapEnv) (f : FnId) (src : Array Piece) (hint : FnHint) : FnHint :=
  let cuts := hint.blocks.filter fun h => match h with
    | .atPc b _ => isCut src b || (hopsTo (bodyOf M1 f) src).contains b || needsCut c tenv (bodyOf M1 f) h
    | .bypassed _ => false
  let closed := match closeFn M1 f with
    | .ok M' => bodyOf M' f
    | .error _ => #[]
  { hint with
    blocks := cuts
    locs := hint.locs ++ cuts.flatMap (guessLocs closed hint.locs)
    facts := true }

theorem follow_mode (M1 : Module) (c : Code) (tenv : TrapEnv) (f : FnId) (src : Array Piece) (hint : FnHint) :
    (followCalls M1 c tenv f src hint).frameMode = hint.frameMode := rfl

def siteCallee (bs : Array Block) (src : Array Piece) (K : CutSpec) : Option FnId :=
  match src[K.blk]? with
  | some (.site b i) => callAt bs b i
  | _ => none

def knownAt (cfg : CheckConfig) (M' : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : FnId) (blocks : Array Block)
    (src : Array Piece) (fm : FrameMode) (cuts : List CutSpec) (after : BitVec 64) : Known :=
  let facts := X64Leaf.Cuts.factsOf M' hint f blocks
  let hops := hopsTo blocks src
  { facts := facts.mapIdx fun b l => if isCut src b || hops.contains b then [] else l
    held := if hint.facts then (A64Leaf.Held.infer cfg c tenv fm cuts after).filter fun p => !(isCut src p.1 || hops.contains p.1) else []
    ret := 0#5 }

def checkCut (cfg : CheckConfig) (M M' : Module) (f : FnId) (c : Code) (tenv : TrapEnv) (who : FnId → Option Callee) (fm : FrameMode)
    (cuts : List CutSpec) (blocks bs cs : Array Block) (src : Array Piece) (after : BitVec 64) (setup : Bool) (tbl : Known)
    (first : Option CutSpec) (K : CutSpec) : Except Refusal Unit :=
  if sited src K.blk then
    if A64Leaf.homeKept M K then (siteCheck M f c who fm tbl cuts bs blocks cs src K).map fun _ => ()
    else .error (.badPrologue K.pc "x28 has another value at the call")
  else if first.isSome && K.blk == 0 then .ok ()
  else checkBlock cfg M' f c tenv fm cuts blocks after setup tbl K

def firstBinds (qs ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Opnd) : List CutBinding :=
  (ps.zip as).filterMap fun x => match x.2 with
    | .val v => (List.range (min 9 qs.length)).findSome? fun k =>
      if qs[k]? = some (v, x.1.2) then some ⟨x.1.1, x.1.2, .reg (BitVec.ofNat 5 k), .canon⟩ else none
    | _ => none

def firstCall (fm : FrameMode) (tbl : Known) (cuts : List CutSpec) (blocks : Array Block) (src : Array Piece) (cut0 : CutSpec)
    (after : BitVec 64) : Option CutSpec :=
  match fm, blocks[0]? with
  | .leafFrame locals [], some B =>
    match B.term with
    | .br t =>
      match blocks[t.blk]? with
      | some C =>
        if B.insts = #[] ∧ sited src t.blk = true ∧ after = cut0.pc ∧ t.blk ≠ 0 ∧ (∀ K ∈ cuts, K.blk ≠ t.blk) ∧ factsAt tbl t.blk = [] ∧
            heldAt tbl t.blk = [] ∧ t.args.length = C.params.length then
          some { blk := t.blk, pc := after, spDelta := -((16 + locals : Nat) : Int), bindings := firstBinds B.params C.params t.args, saved := [] }
        else none
      | none => none
    | _ => none
  | _, _ => none

theorem firstCall_site {fm : FrameMode} {tbl : Known} {cuts : List CutSpec} {blocks : Array Block} {src : Array Piece} {cut0 K : CutSpec}
    {after : BitVec 64} (h : firstCall fm tbl cuts blocks src cut0 after = some K) : K.blk ≠ 0 ∧ sited src K.blk = true := by
  unfold firstCall at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  rename_i h1
  cases h
  exact ⟨h1.2.2.2.1, h1.2.1⟩

def probeOk (c : Code) : FrameMode → Bool
  | .frameless => true
  | .leafFrame locals hls => hls.isEmpty &&
    if locals ≤ 4096 then (A64Leaf.Descend.follow c c.base [A64Leaf.Descend.Asm.push, A64Leaf.Descend.Asm.link]).isSome
    else (A64Leaf.Descend.follow c c.base (A64Leaf.Descend.Asm.frame locals)).isSome

theorem probe_clean {c : Code} {fm : FrameMode} (h : probeOk c fm = true) : fm.holes = [] := by
  cases fm with
  | frameless => rfl
  | leafFrame locals hls =>
    simp only [probeOk, Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1

def checkSplit (cfg : CheckConfig) (M M' : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId)
    (bs cs : Array Block) (src : Array Piece) : Except Refusal Info :=
  match resolveCuts M' c hint tenv f, M'.body? f with
  | .error e, _ => .error e
  | .ok (fm, cuts), some blocks =>
    match checkLeafBodyOps M' blocks, cuts.head? with
    | .error e, _ => .error e
    | .ok (), none => .error (.badBlockHint 0 "missing entry cut")
    | .ok (), some cut0 =>
      if sited src cut0.blk then .error (.badBlockHint 0 "a call at the entry") else
      if !((M.head? f).all fun h => decide (h.params.length ≤ argRegs.length)) then .error (.unsupportedAbi "more than 8 params") else
      if !((bs[0]?).all fun b => (Ir.slotLays M.tab.types b).isEmpty) then .error (.badBlockHint 0 "stack slots") else
      if !probeOk c fm then .error (.badPrologue c.base "the frame is not taken page by page") else
      match checkPrologue c fm cut0 with
      | .error e => .error e
      | .ok after =>
        let tbl := knownAt cfg M' c hint tenv f blocks src fm cuts after
        let first := firstCall fm tbl cuts blocks src cut0 after
        match each (checkCut cfg M M' f c tenv who fm cuts blocks bs cs src after
            (first.isSome || (fm != .frameless && hasNonNopSetup c cut0.pc 16 after)) tbl first) (first.toList ++ cuts) with
        | .error e => .error e
        | .ok () =>
          let gs := ((first.toList ++ cuts).filterMap (siteCallee bs src)).eraseDups
          .ok ⟨gs, if gs.isEmpty then 0 else fm.totalSize, fm.totalSize⟩
  | .ok _, none => .error (.missingBody f)

def firstOk : List (Unit → Except Refusal Info) → Except Refusal Info
  | [] => .error (.unsupportedAbi "no hint")
  | [h] => h ()
  | h :: hs => match h () with
    | .ok i => .ok i
    | .error e => if e.inBlock then firstOk hs else .error e

def checkCallsA64 (cfg : CheckConfig) (M : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId) :
    Except Refusal Info :=
  match splitFn M f, M.body? f with
  | some (M1, cs, src), some bs =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M' =>
      let h0 := splitHint hint c who bs cs src
      let h1 := if (siteAts hint c who bs src).any (fun s => s.lo == hint.entryOff)
        then splitHint { hint with entryOff := earlyEntry M' c h0 tenv f } c who bs cs src else h0
      firstOk [fun _ => checkSplit cfg M M' c h1 tenv who f bs cs src,
        fun _ => checkSplit cfg M M' c (followCalls M1 c tenv f src h1) tenv who f bs cs src]
  | _, _ => .error (.badBlockHint 0 "the function cannot be cut at its calls")

theorem firstOk_ok : ∀ {hs : List (Unit → Except Refusal Info)} {i : Info}, firstOk hs = .ok i → ∃ h ∈ hs, h () = .ok i
  | [], _, h => nomatch h
  | [h], i, e => ⟨h, List.mem_singleton_self h, e⟩
  | h :: k :: hs, i, e => by
    unfold firstOk at e
    split at e
    · rename_i j hj
      cases e
      exact ⟨h, List.mem_cons_self, hj⟩
    · split at e
      · obtain ⟨x, h1, h2⟩ := firstOk_ok e
        exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩
      · cases e

structure CallGood (cfg : CheckConfig) (M M1 M' : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId)
    (info : Info) (n : Nat) (bs cs blocks : Array Block) (src : Array Piece) (fm : FrameMode) (cuts : List CutSpec) (cut0 : CutSpec)
    (after : BitVec 64) (setup : Bool) (tbl : Known) (first : Option CutSpec) : Prop where
  old : M.body? f = some bs
  split : Leaf.Split.Split M M1 f n bs cs src
  headSame : M1.head? f = M.head? f
  body1 : M1.body? f = some cs
  close : closeFn M1 f = .ok M'
  found : resolveCuts M' c hint tenv f = .ok (fm, cuts)
  body : M'.body? f = some blocks
  ops : checkLeafBodyOps M' blocks = .ok ()
  entry : cuts.head? = some cut0
  start : sited src cut0.blk = false
  prologue : checkPrologue c fm cut0 = .ok after
  ready : setup = (first.isSome || (fm != .frameless && hasNonNopSetup c cut0.pc 16 after))
  early : first = firstCall fm tbl cuts blocks src cut0 after
  probed : probeOk c fm = true
  fewer : ∀ h, M.head? f = some h → h.params.length ≤ argRegs.length
  flat : ∀ b, bs[0]? = some b → Ir.slotLays M.tab.types b = []
  ret : tbl.ret = 0#5
  each : ∀ K ∈ first.toList ++ cuts, checkCut cfg M M' f c tenv who fm cuts blocks bs cs src after setup tbl first K = .ok ()
  own : info.own = fm.totalSize
  calls : ∀ K ∈ first.toList ++ cuts, ∀ g, siteCallee bs src K = some g → g ∈ info.calls ∧ info.size = fm.totalSize

theorem calls_good {cfg : CheckConfig} {M : Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {who : FnId → Option Callee} {f : FnId}
    {info : Info} (h : checkCallsA64 cfg M c hint tenv who f = .ok info) :
    ∃ hint' M1 M' n bs cs blocks src fm cuts cut0 after setup tbl first, hint'.frameMode = hint.frameMode ∧
      CallGood cfg M M1 M' c hint' tenv who f info n bs cs blocks src fm cuts cut0 after setup tbl first := by
  unfold checkCallsA64 at h
  split at h
  case h_2 => cases h
  rename_i M1 cs src bs hsp hbs
  split at h
  · cases h
  rename_i M' hM
  obtain ⟨hint', hfr, h⟩ : ∃ hint', hint'.frameMode = hint.frameMode ∧ checkSplit cfg M M' c hint' tenv who f bs cs src = .ok info := by
    dsimp only at h
    have hfr : (if (siteAts hint c who bs src).any (fun s => s.lo == hint.entryOff)
        then splitHint { hint with entryOff := earlyEntry M' c (splitHint hint c who bs cs src) tenv f } c who bs cs src
        else splitHint hint c who bs cs src).frameMode = hint.frameMode := by
      split <;> rfl
    obtain ⟨x, h1, h2⟩ := firstOk_ok h
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact ⟨_, hfr, h2⟩
    · rcases List.mem_singleton.mp h1 with rfl
      exact ⟨_, (follow_mode M1 c tenv f src _).trans hfr, h2⟩
  unfold checkSplit at h
  split at h
  · cases h
  · rename_i fm cuts blocks hrc hbl
    split at h
    · cases h
    · cases h
    rename_i cut0 hops hhead
    split at h
    · cases h
    rename_i hst
    obtain ⟨hfew, h⟩ := unless_ok h
    obtain ⟨hflat, h⟩ := unless_ok h
    obtain ⟨hprobe, h⟩ := unless_ok h
    split at h
    · cases h
    rename_i after hpro
    dsimp only at h
    split at h
    · cases h
    rename_i heach
    cases h
    obtain ⟨n, bs', hb, hS, hh, hb1⟩ := Leaf.Split.split_of hsp
    rw [hbs] at hb; cases hb
    obtain ⟨tbl, htbl⟩ : ∃ tbl, tbl = knownAt cfg M' c hint' tenv f blocks src fm cuts after := ⟨_, rfl⟩
    have hret : tbl.ret = 0#5 := by rw [htbl]; rfl
    rw [← htbl] at heach
    rw [← htbl]
    obtain ⟨first, hfirst⟩ : ∃ first, first = firstCall fm tbl cuts blocks src cut0 after := ⟨_, rfl⟩
    rw [← hfirst] at heach
    rw [← hfirst]
    refine ⟨hint', M1, M', n, bs, cs, blocks, src, fm, cuts, cut0, after, _, tbl, first, hfr, hbs, hS, hh, hb1, hM, hrc, hbl, hops, hhead,
      by simpa using hst, hpro, rfl, hfirst, hprobe, fun h hh => of_decide_eq_true (by rw [hh] at hfew; exact hfew),
      fun b hb => List.isEmpty_iff.mp (by rw [hb] at hflat; exact hflat), hret, each_ok heach, rfl, ?_⟩
    intro K hK g hg
    have h1 : g ∈ ((first.toList ++ cuts).filterMap (siteCallee bs src)).eraseDups := List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨K, hK, hg⟩)
    refine ⟨h1, ?_⟩
    dsimp only
    rw [ite_eq_right]
    rw [List.isEmpty_iff]
    intro h2
    rw [h2] at h1
    cases h1
  · cases h

end Leaf.CallA

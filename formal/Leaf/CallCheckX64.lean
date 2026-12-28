import Leaf.CallSetSplit
import X64Leaf.Check

set_option autoImplicit false

namespace Leaf.CallX

open Ir (Module FnId Block Inst Head)
open A64Leaf (Code TrapEnv CheckConfig FnHint LocHint BlockHint checkLeafBodyOps isScalarTy)
open X64Leaf (Refusal Frame CutSpec CutBinding CutPlace resolveCuts checkBlock eachOk eachOk_ok closeFn decodeAt
  argRegs calleeSaved unless_ok)
open Leaf (Loc Abi)
open Leaf.Split (Piece calls sited splitFn)

structure Callee where
  base : BitVec 64
  size : Nat
  deriving DecidableEq, Repr

structure Info where
  calls : List FnId
  size : Nat
  own : Nat
  out : Nat := 0
  deriving DecidableEq, Repr

def areaOf (h : Head) : Nat := 8 * (h.params.length - argRegs.length)

def wideOf (h : Head) : Nat := (areaOf h + 15) / 16 * 16

def argLoc (j : Nat) : Loc X64.Reg :=
  match argRegs[j]? with
  | some r => .reg r
  | none => .mem (8 * (j - argRegs.length))

def callAbi (h : Head) : Abi X64.Reg :=
  ⟨(List.range h.params.length).map fun j => [argLoc j], if h.ret.isSome then [X64.Reg.rax] else [], areaOf h, none⟩

def checkForm (M : Module) (f : FnId) : Except Refusal Head :=
  match M.head? f, M.block? f 0 with
  | some h, some b =>
    if !(!h.variadic && !h.altstack && h.hasBody) then .error (.fn "abi" "variadic, own stack or no body")
    else if !decide (b.params.map Prod.snd = h.params) then .error (.fn "abi" "parameters of the first block")
    else if !(Ir.slotLays M.tab.types b).isEmpty then .error (.fn "abi" "stack slots")
    else if !h.params.all (isScalarTy M.tab.types) then .error (.fn "abi" "a parameter that is not scalar")
    else if !(h.ret.toList.all (isScalarTy M.tab.types)) then .error (.fn "abi" "a result that is not scalar")
    else .ok h
  | _, _ => .error (.ir (.missingFn f))

structure Form (M : Module) (f : FnId) (h : Head) (b : Block) : Prop where
  head : M.head? f = some h
  block : M.block? f 0 = some b
  variadic : h.variadic = false
  altstack : h.altstack = false
  hasBody : h.hasBody = true
  params : b.params.map Prod.snd = h.params
  slots : Ir.slotLays M.tab.types b = []
  scalar : ∀ t ∈ h.params, isScalarTy M.tab.types t = true
  scalarRet : ∀ t, h.ret = some t → isScalarTy M.tab.types t = true

theorem form_of {M : Module} {f : FnId} {h : Head} (H : checkForm M f = .ok h) : ∃ b, Form M f h b := by
  unfold checkForm at H
  split at H
  · rename_i h' b hh hb
    obtain ⟨h1, H⟩ := unless_ok H
    obtain ⟨h2, H⟩ := unless_ok H
    obtain ⟨h3, H⟩ := unless_ok H
    obtain ⟨h5, H⟩ := unless_ok H
    obtain ⟨h6, H⟩ := unless_ok H
    cases H
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact ⟨b, hh, hb, h1.1.1, h1.1.2, h1.2, of_decide_eq_true h2, List.isEmpty_iff.mp h3, List.all_eq_true.mp h5,
      fun t ht => List.all_eq_true.mp h6 t (by rw [ht]; exact List.mem_singleton_self t)⟩
  · cases H

def keptPlace (fr : Frame) : CutPlace → Bool
  | .reg r => decide (r ∈ calleeSaved)
  | .slot below _ => decide (below ≤ fr.locals)
  | .const _ => true
  | .arg off _ => decide (off + 8 ≤ fr.inn)
  | .addr _ => false

def nextBind (fr : Frame) (hd : Head) (I : Inst) (K A : CutSpec) (q : CutBinding) : Bool :=
  decide (I.res = some q.vid ∧ hd.ret = some q.ty ∧ q.place = .reg X64.Reg.rax ∧ q.mode = .canon) ||
    (decide (I.res ≠ some q.vid ∧ q ∈ A.bindings) && K.bindings.any (fun p => decide (p.vid = q.vid)) && keptPlace fr q.place)

def backPc (c : Code) (pc : BitVec 64) (w : Nat) : Option (BitVec 64) :=
  if w = 0 then some pc
  else
    match decodeAt c pc with
    | some (.alu (.bin .add .q (.reg r) (.imm v)), n) =>
      if r = X64.Reg.rsp ∧ v = BitVec.ofNat 64 w then some (pc + BitVec.ofNat 64 n) else none
    | _ => none

def nextOk (c : Code) (w : Nat) (fr : Frame) (cs : Array Block) (src : Array Piece) (hd : Head) (I : Inst)
    (K A : CutSpec) (b i : Nat) (pc : BitVec 64) (N : CutSpec) : Bool :=
  decide (src[N.blk]? = some (.part b (i + 1)) ∧ N.blk ≠ 0 ∧ backPc c pc w = some N.pc ∧ N.facts = []) && (cs[N.blk]?).isSome &&
    N.bindings.all (nextBind fr hd I K A)

def argPlace (fr : Frame) (w j : Nat) : CutPlace :=
  match argRegs[j]? with
  | some r => .reg r
  | none => .slot (fr.locals + w - 8 * (j - argRegs.length)) .q

def argOk (fr : Frame) (w : Nat) (A : CutSpec) (C : Block) (hd : Head) (j : Nat) : Bool :=
  match C.params[j]?, hd.params[j]? with
  | some p, some t => decide ((⟨p.1, t, argPlace fr w j, .canon⟩ : CutBinding) ∈ A.bindings)
  | _, _ => false

def outside (d : Callee) (x : BitVec 64) : Bool := decide (x.toNat < d.base.toNat ∨ d.base.toNat + d.size ≤ x.toNat)

def siteCheck (M : Module) (f : FnId) (c : Code) (who : FnId → Option Callee) (fr : Frame) (cuts : List CutSpec)
    (bs cs : Array Block) (src : Array Piece) (K A : CutSpec) (w : Nat) : Except Refusal FnId :=
  match src[K.blk]?, cs[K.blk]? with
  | some (.site b i), some C =>
    match bs[b]? with
    | none => .error (.block K.blk "call" "no such block")
    | some B =>
      match B.insts[i]? with
      | none => .error (.block b "call" "no such instruction")
      | some I =>
        match calls I with
        | none => .error (.block b "call" "not a call")
        | some g =>
          match M.head? g, M.block? g 0, who g with
          | some hd, some b0, some d =>
            match decodeAt c A.pc with
            | some (.flow (.call rel), n) =>
              if !(hd.hasBody && !hd.variadic) then .error (.block b "abi" s!"callee {g} is variadic or has no body")
              else if !decide (b0.params.map Prod.snd = hd.params) then .error (.block b "abi" s!"parameters of callee {g}")
              else if !decide (areaOf hd ≤ w ∧ w % 16 = 0) then .error (.block b "abi" s!"room for the stack arguments of callee {g}")
              else if !hd.params.all (isScalarTy M.tab.types) then .error (.block b "abi" s!"callee {g} has a parameter that is not scalar")
              else if !hd.ret.toList.all (isScalarTy M.tab.types) then .error (.block b "abi" s!"callee {g} has a result that is not scalar")
              else if !decide (I.args.length = hd.params.length) then .error (.block b "call" s!"another number of arguments for callee {g}")
              else if !(I.ty.isNone || decide (hd.ret = I.ty)) then .error (.block b "call" s!"another result type for callee {g}")
              else if !decide (K.blk ≠ 0 ∧ A.blk ≠ 0) then .error (.block b "call" "a call at the entry")
              else if !decide (A.pc + BitVec.ofNat 64 n + rel = d.base) then .error (.code A.pc "callee" s!"the call does not go to callee {g}")
              else if !(decide (g = f) || outside d (A.pc + BitVec.ofNat 64 n)) then .error (.code A.pc "callee" "return address in the callee")
              else if !(List.range hd.params.length).all (argOk fr w A C hd) then .error (.block b "call" s!"an argument of callee {g} is in another place")
              else if !(cuts.any (nextOk c w fr cs src hd I K A b i (A.pc + BitVec.ofNat 64 n)) ||
                  decide (i + 1 = B.insts.size ∧ B.term = .unreachable)) then
                .error (.block b "call" s!"after the call of {g} a value is not where it was")
              else .ok g
            | _ => .error (.code A.pc "call" "no call instruction")
          | _, _, _ => .error (.block b "call" s!"callee {g} is not known")
  | _, _ => .error (.block K.blk "call" "not a call site")

structure SiteGood (M : Module) (f : FnId) (c : Code) (who : FnId → Option Callee) (fr : Frame) (cuts : List CutSpec)
    (bs cs : Array Block) (src : Array Piece) (K A : CutSpec) (w : Nat) (g : FnId) (b i : Nat) (B C b0 : Block) (I : Inst) (hd : Head)
    (d : Callee) (rel : BitVec 64) (n : Nat) : Prop where
  piece : src[K.blk]? = some (.site b i)
  here : cs[K.blk]? = some C
  block : bs[b]? = some B
  inst : B.insts[i]? = some I
  call : calls I = some g
  head : M.head? g = some hd
  first : M.block? g 0 = some b0
  who : who g = some d
  code : decodeAt c A.pc = some (.flow (.call rel), n)
  hasBody : hd.hasBody = true
  variadic : hd.variadic = false
  params : b0.params.map Prod.snd = hd.params
  few : areaOf hd ≤ w ∧ w % 16 = 0
  scalar : ∀ t ∈ hd.params, isScalarTy M.tab.types t = true
  scalarRet : ∀ t, hd.ret = some t → isScalarTy M.tab.types t = true
  count : I.args.length = hd.params.length
  ty : (I.ty.isNone || decide (hd.ret = I.ty)) = true
  later : K.blk ≠ 0 ∧ A.blk ≠ 0
  target : A.pc + BitVec.ofNat 64 n + rel = d.base
  away : g ≠ f → outside d (A.pc + BitVec.ofNat 64 n) = true
  args : ∀ j, j < hd.params.length → argOk fr w A C hd j = true
  next : (∃ N ∈ cuts, nextOk c w fr cs src hd I K A b i (A.pc + BitVec.ofNat 64 n) N = true) ∨
    (i + 1 = B.insts.size ∧ B.term = .unreachable)

theorem site_good {M : Module} {f : FnId} {c : Code} {who : FnId → Option Callee} {fr : Frame} {cuts : List CutSpec}
    {bs cs : Array Block} {src : Array Piece} {K A : CutSpec} {w : Nat} {g : FnId} (h : siteCheck M f c who fr cuts bs cs src K A w = .ok g) :
    ∃ b i B C b0 I hd d rel n, SiteGood M f c who fr cuts bs cs src K A w g b i B C b0 I hd d rel n := by
  unfold siteCheck at h
  split at h
  case h_2 => cases h
  rename_i b i C hs hC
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
  rename_i rel n hdec
  obtain ⟨k1, h⟩ := unless_ok h
  obtain ⟨k2, h⟩ := unless_ok h
  obtain ⟨k3, h⟩ := unless_ok h
  obtain ⟨k4, h⟩ := unless_ok h
  obtain ⟨k5, h⟩ := unless_ok h
  obtain ⟨k6, h⟩ := unless_ok h
  obtain ⟨k7, h⟩ := unless_ok h
  obtain ⟨k8, h⟩ := unless_ok h
  obtain ⟨k9, h⟩ := unless_ok h
  obtain ⟨k10, h⟩ := unless_ok h
  obtain ⟨k11, h⟩ := unless_ok h
  obtain ⟨k12, h⟩ := unless_ok h
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at k1
  refine ⟨b, i, B, C, b0, I, hd, d, rel, n, hs, hC, hB, hI, hg, h1, h2, h3, hdec, k1.1, k1.2, of_decide_eq_true k2,
    of_decide_eq_true k3, List.all_eq_true.mp k4, fun t ht => List.all_eq_true.mp k5 t (by rw [ht]; exact List.mem_singleton_self t),
    of_decide_eq_true k6, k7, of_decide_eq_true k8, of_decide_eq_true k9, fun hn => ?_,
    fun j hj => List.all_eq_true.mp k11 j (List.mem_range.mpr hj), ?_⟩
  · rcases Bool.or_eq_true_iff.mp k10 with h | h
    · exact absurd (of_decide_eq_true h) hn
    · exact h
  · rcases Bool.or_eq_true_iff.mp k12 with h | h
    · exact .inl (List.any_eq_true.mp h)
    · exact .inr (of_decide_eq_true h)

def instsOf (c : Code) : Nat → Nat → List (Nat × Nat × X64.Instr)
  | 0, _ => []
  | fuel + 1, off =>
    if c.size ≤ off then []
    else
      match decodeAt c (c.base + BitVec.ofNat 64 off) with
      | some (i, n) => if n = 0 then [] else (off, n, i) :: instsOf c fuel (off + n)
      | none => []

def callOff (c : Code) : Nat × Nat × X64.Instr → Option (Nat × Nat × BitVec 64)
  | (off, n, .flow (.call rel)) => some (off, n, c.base + BitVec.ofNat 64 (off + n) + rel)
  | _ => none

def movesSp (op : X64.AluOp) (w : Nat) : X64.Instr → Bool
  | .alu (.bin o .q (.reg r) (.imm v)) => o == op && r == X64.Reg.rsp && v == BitVec.ofNat 64 w
  | _ => false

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
  call : Nat
  hi : Nat
  args : List Ir.Opnd

def callAt (bs : Array Block) (b i : Nat) : Option FnId := (bs[b]?.bind fun B => B.insts[i]?).bind calls

def siteAts (M : Module) (hint : FnHint) (c : Code) (who : FnId → Option Callee) (bs : Array Block) (src : Array Piece) : List SiteAt :=
  let code := instsOf c c.size 0
  let offs := code.filterMap (callOff c)
  let sites : List (Nat × Nat × Nat) := (List.range src.size).filterMap fun k => match (src[k]? : Option Piece) with
    | some (.site b i) => some (k, b, i)
    | _ => none
  sites.filterMap fun (k, b, i) =>
    (blockStart hint b).bind fun lo =>
      let hi := blockEnd hint c b lo
      let nth := (sites.filter fun s => s.2.1 == b && decide (s.2.2 < i) && callAt bs s.2.1 s.2.2 == callAt bs b i).length
      let to := ((callAt bs b i).bind who).map (·.base)
      let mine := offs.filter fun o => decide (lo ≤ o.1) && decide (o.1 < hi) && some o.2.2 == to
      let w := (((callAt bs b i).bind M.head?).map wideOf).getD 0
      let args := ((bs[b]?.bind fun B => B.insts[i]?).map (·.args)).getD []
      (mine[nth]?).map fun o =>
        if w = 0 then ⟨k, k + 1, o.1, o.1, o.1 + o.2.1, args⟩
        else
          let down := (code.filter fun x => decide (lo ≤ x.1) && decide (x.1 < o.1) && movesSp .sub w x.2.2).getLast?
          let up := code.find? fun x => x.1 == o.1 + o.2.1 && movesSp .add w x.2.2
          ⟨k, k + 1, (down.map (·.1)).getD o.1, o.1, (up.map fun x => x.1 + x.2.1).getD (o.1 + o.2.1), args⟩

def covers (off : Nat) (l : LocHint) : Bool := decide (l.lo ≤ off) && decide (off < l.hi)

def moved (off : Nat) (l : LocHint) : LocHint := { l with lo := off, hi := off + 1 }

def argLocHints (M : Module) (hint : FnHint) (off : Nat) (p : Ir.Vid) : Ir.Opnd → List LocHint
  | .val v => (hint.locs.filter fun l => l.val == v && covers off l).map fun l => { moved off l with val := p }
  | o =>
    match A64Leaf.irOpndSym M [] o with
    | some a => match a.expr with
      | .const x => [⟨p, .const x, off, off + 1, false⟩]
      | _ => []
    | none => []

def regHints (off : Nat) (ps : List (Ir.Vid × Ir.Ty)) : List LocHint :=
  (ps.zip argRegs).map fun p => ⟨p.1.1, .regX p.2.val, off, off + 1, false⟩

def splitHint (M : Module) (hint : FnHint) (ats : List SiteAt) (cs : Array Block) : FnHint :=
  let blocks := ats.flatMap fun s => [BlockHint.atPc s.blk s.lo, .atPc s.next s.hi]
  let locs := ats.flatMap fun s =>
    let C := (cs[s.blk]?).getD ⟨[], #[], .unreachable⟩
    let N := (cs[s.next]?).getD ⟨[], #[], .unreachable⟩
    let args := if s.lo = s.call then regHints s.lo C.params
      else (C.params.zip s.args).flatMap fun p => argLocHints M hint s.lo p.1.1 p.2
    let res := N.params.map fun p => (⟨p.1, .regX 0, s.hi, s.hi + 1, false⟩ : LocHint)
    let kept := (hint.locs.filter (covers s.hi)).map (moved s.lo)
    args ++ res ++ kept
  let shared := hint.blocks.filterMap fun h => match h with
    | .atPc b off => if ats.any fun s => s.hi == off then some b else none
    | _ => none
  { hint with blocks := hint.blocks ++ blocks, locs := locs ++ hint.locs, relocs := [], keep := ats.map (·.next) ++ shared }

def passHint (hint : FnHint) (locals w off call at_ : Nat) (ps : List (Ir.Vid × Ir.Ty)) : FnHint :=
  let here := hint.locs.filter (covers at_)
  let stack := (ps.drop argRegs.length).zipIdx.map fun p =>
    (⟨p.1.1, .slotFp (-((locals + w - 8 * p.2 : Nat) : Int)) 8, call, call + 1, false⟩ : LocHint)
  { hint with
    blocks := [.atPc 1 off, .atPc 2 call]
    locs := here.map (moved off) ++ regHints call ps ++ stack ++ here.map (moved call)
    frame := ⟨16 + (locals + w), locals + w, 0, []⟩
    relocs := []
    keep := [1, 2]
    facts := false }

def passBlocks (ps : List (Ir.Vid × Ir.Ty)) : Array Block :=
  let jump : Ir.Term := .br ⟨2, ps.map fun p => .val p.1⟩
  #[⟨[], #[], .unreachable⟩, ⟨ps, #[], jump⟩, ⟨ps, #[], jump⟩]

def passCheck (cfg : CheckConfig) (M' : Module) (f : FnId) (c : Code) (tenv : TrapEnv) (fr : Frame) (w : Nat)
    (hint : Nat → FnHint) (ps : List (Ir.Vid × Ir.Ty)) (K : CutSpec) : Except Refusal (List CutSpec) :=
  match M'.fn? f, decodeAt c K.pc with
  | some G, some (.alu (.bin .sub .q (.reg r) (.imm v)), n) =>
    if !decide (r = X64.Reg.rsp ∧ v = BitVec.ofNat 64 w) then .error (.code K.pc "call" "no room for the stack arguments")
    else
      match resolveCuts (Leaf.Live.withBody M' f G (passBlocks ps)) c (hint n) tenv f fr.inn with
      | .error e => .error e
      | .ok (fr2, cuts2) =>
        if !decide (fr2 = { fr with locals := fr.locals + w }) then .error (.fn "frame" "stack arguments of a call")
        else
          match checkLeafBodyOps (Leaf.Live.withBody M' f G (passBlocks ps)) (passBlocks ps), cuts2.find? (fun q => q.blk == 1) with
          | .error e, _ => .error (.ir e)
          | .ok (), none => .error (.code K.pc "call" "no cut before the stack arguments")
          | .ok (), some R =>
            if !(decide (R.pc = K.pc + BitVec.ofNat 64 n ∧ R.facts = []) &&
                R.bindings.all fun q => decide (q ∈ K.bindings ∧ q.place ≠ .reg X64.Reg.rsp)) then
              .error (.code K.pc "call" "the values before the stack arguments")
            else
              match checkBlock X64.Reg.rax cfg (Leaf.Live.withBody M' f G (passBlocks ps)) f c tenv fr2 cuts2 (passBlocks ps) R with
              | .error e => .error e
              | .ok () => .ok cuts2
  | _, _ => .error (.code K.pc "call" "no room for the stack arguments")

def siteCallee (bs : Array Block) (src : Array Piece) (K : CutSpec) : Option FnId :=
  match src[K.blk]? with
  | some (.site b i) => callAt bs b i
  | _ => none

def wideAt (M : Module) (bs : Array Block) (src : Array Piece) (K : CutSpec) : Nat :=
  (((siteCallee bs src K).bind M.head?).map wideOf).getD 0

def siteHint (hint : FnHint) (ats : List SiteAt) (fr : Frame) (w : Nat) (ps : List (Ir.Vid × Ir.Ty)) (K : CutSpec) (n : Nat) : FnHint :=
  match ats.find? fun s => s.blk == K.blk with
  | some s => passHint hint fr.locals w (s.lo + n) s.call s.lo (ps.take s.args.length)
  | none => hint

def siteOk (cfg : CheckConfig) (M M' : Module) (f : FnId) (c : Code) (hint : FnHint) (ats : List SiteAt) (tenv : TrapEnv)
    (who : FnId → Option Callee) (fr : Frame) (cuts : List CutSpec) (blocks bs cs : Array Block) (src : Array Piece) (K : CutSpec) :
    Except Refusal Unit :=
  let w := wideAt M bs src K
  if w = 0 then (siteCheck M f c who fr cuts bs cs src K K 0).map fun _ => ()
  else
    let ps := ((blocks[K.blk]?).map (·.params)).getD []
    match passCheck cfg M' f c tenv fr w (siteHint hint ats fr w ps K) ps K with
    | .error e => .error e
    | .ok cuts2 => eachOk (fun A => if A.blk = 2 then (siteCheck M f c who fr cuts bs cs src K A w).map fun _ => () else .ok ()) cuts2

def loneHint (hint : FnHint) (ats : List SiteAt) (K : CutSpec) : FnHint :=
  { hint with blocks := hint.blocks.filter fun h => match h with
      | .atPc b _ => b == K.blk || !(ats.any fun s => s.next == b)
      | _ => true }

def plainOk (cfg : CheckConfig) (M' : Module) (f : FnId) (c : Code) (hint : FnHint) (ats : List SiteAt) (tenv : TrapEnv) (fr : Frame)
    (inn : Nat) (cuts : List CutSpec) (blocks : Array Block) (K : CutSpec) : Except Refusal Unit :=
  match checkBlock X64.Reg.rax cfg M' f c tenv fr cuts blocks K with
  | .ok () => .ok ()
  | .error e =>
    match resolveCuts M' c (loneHint hint ats K) tenv f inn with
    | .error _ => .error e
    | .ok (fr2, cuts2) =>
      if decide (fr2 = fr) && decide (K ∈ cuts2) && cuts2.all fun q => decide (q ∈ cuts) then
        match checkBlock X64.Reg.rax cfg M' f c tenv fr cuts2 blocks K with
        | .ok () => .ok ()
        | .error _ => .error e
      else .error e

theorem plain_ok {cfg : CheckConfig} {M' : Module} {f : FnId} {c : Code} {hint : FnHint} {ats : List SiteAt} {tenv : TrapEnv} {fr : Frame}
    {inn : Nat} {cuts : List CutSpec} {blocks : Array Block} {K : CutSpec} (h : plainOk cfg M' f c hint ats tenv fr inn cuts blocks K = .ok ())
    (h1 : resolveCuts M' c hint tenv f inn = .ok (fr, cuts)) (hK : K ∈ cuts) : ∃ hint2 cuts2,
      resolveCuts M' c hint2 tenv f inn = .ok (fr, cuts2) ∧ K ∈ cuts2 ∧ (∀ q ∈ cuts2, q ∈ cuts) ∧
      checkBlock X64.Reg.rax cfg M' f c tenv fr cuts2 blocks K = .ok () := by
  unfold plainOk at h
  split at h
  · rename_i h2; exact ⟨hint, cuts, h1, hK, fun _ h => h, h2⟩
  split at h
  · cases h
  rename_i fr2 cuts2 h3
  split at h
  · rename_i h4
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h4
    obtain ⟨⟨rfl, h5⟩, h6⟩ := h4
    split at h
    · rename_i h7; exact ⟨_, cuts2, h3, h5, h6, h7⟩
    · cases h
  · cases h

def checkCut (cfg : CheckConfig) (M M' : Module) (f : FnId) (c : Code) (hint : FnHint) (ats : List SiteAt) (tenv : TrapEnv)
    (who : FnId → Option Callee) (fr : Frame) (inn : Nat) (cuts : List CutSpec) (blocks bs cs : Array Block) (src : Array Piece) (K : CutSpec) :
    Except Refusal Unit :=
  if sited src K.blk then siteOk cfg M M' f c hint ats tenv who fr cuts blocks bs cs src K
  else plainOk cfg M' f c hint ats tenv fr inn cuts blocks K

def outOf (M : Module) (bs : Array Block) (src : Array Piece) (cuts : List CutSpec) : Nat :=
  cuts.foldl (fun n K => max n (wideAt M bs src K)) 0

theorem outOf_le {M : Module} {bs : Array Block} {src : Array Piece} {cuts : List CutSpec} {K : CutSpec} (h : K ∈ cuts) :
    wideAt M bs src K ≤ outOf M bs src cuts := by
  have hge : ∀ (l : List CutSpec) (n : Nat), n ≤ l.foldl (fun n K => max n (wideAt M bs src K)) n := by
    intro l
    induction l with
    | nil => intro n; exact Nat.le_refl _
    | cons q l ih => intro n; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hin : ∀ (l : List CutSpec) (n : Nat), K ∈ l → wideAt M bs src K ≤ l.foldl (fun n K => max n (wideAt M bs src K)) n := by
    intro l
    induction l with
    | nil => intro n h; cases h
    | cons q l ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right _ _) (hge _ _)
      · exact ih _ h
  exact hin cuts 0 h

def checkCallsX64 (cfg : CheckConfig) (M : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId) :
    Except Refusal Info :=
  match checkForm M f with
  | .error e => .error e
  | .ok hd =>
    match splitFn M f, M.body? f with
    | some (M1, cs, src), some bs =>
      match closeFn M1 f with
      | .error e => .error e
      | .ok M' =>
        let ats := siteAts M hint c who bs src
        match resolveCuts M' c (splitHint M hint ats cs) tenv f (areaOf hd), M'.body? f with
        | .error e, _ => .error e
        | .ok (fr, cuts), some blocks =>
          if !fr.holes.isEmpty then .error (.fn "abi" "stack slots") else
          match checkLeafBodyOps M' blocks with
          | .error e => .error (.ir e)
          | .ok () =>
            match eachOk (checkCut cfg M M' f c (splitHint M hint ats cs) ats tenv who fr (areaOf hd) cuts blocks bs cs src) cuts with
            | .error e => .error e
            | .ok () =>
              let gs := (cuts.filterMap (siteCallee bs src)).eraseDups
              let out := outOf M bs src cuts
              .ok ⟨gs, if gs.isEmpty then 0 else 16 + fr.locals + out, 24 + fr.locals, out⟩
        | .ok _, none => .error (.ir (.missingBody f))
    | _, _ => .error (.fn "call" "the function cannot be cut at its calls")

structure CallGood (cfg : CheckConfig) (M M1 M' : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId)
    (info : Info) (n : Nat) (bs cs blocks : Array Block) (src : Array Piece) (fr : Frame) (cuts : List CutSpec) (hd : Head)
    (hint1 : FnHint) (ats : List SiteAt) : Prop where
  head : checkForm M f = .ok hd
  old : M.body? f = some bs
  split : Leaf.Split.Split M M1 f n bs cs src
  headSame : M1.head? f = M.head? f
  body1 : M1.body? f = some cs
  close : closeFn M1 f = .ok M'
  found : resolveCuts M' c hint1 tenv f (areaOf hd) = .ok (fr, cuts)
  clean : fr.holes = []
  body : M'.body? f = some blocks
  ops : checkLeafBodyOps M' blocks = .ok ()
  each : ∀ K ∈ cuts, checkCut cfg M M' f c hint1 ats tenv who fr (areaOf hd) cuts blocks bs cs src K = .ok ()
  own : info.own = 24 + fr.locals
  calls : ∀ K ∈ cuts, ∀ g, siteCallee bs src K = some g → g ∈ info.calls ∧ info.size = 16 + fr.locals + info.out
  out : ∀ K ∈ cuts, wideAt M bs src K ≤ info.out

theorem calls_good {cfg : CheckConfig} {M : Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {who : FnId → Option Callee} {f : FnId}
    {info : Info} (h : checkCallsX64 cfg M c hint tenv who f = .ok info) :
    ∃ M1 M' n bs cs blocks src fr cuts hd hint1 ats, CallGood cfg M M1 M' c hint tenv who f info n bs cs blocks src fr cuts hd hint1 ats := by
  unfold checkCallsX64 at h
  split at h
  · cases h
  rename_i hd hhead
  split at h
  case h_2 => cases h
  rename_i M1 cs src bs hsp hbs
  split at h
  · cases h
  rename_i M' hM
  dsimp only at h
  split at h
  · cases h
  · rename_i fr cuts blocks hrc hbl
    obtain ⟨hclean, h⟩ := unless_ok h
    split at h
    · cases h
    rename_i hops
    split at h
    · cases h
    rename_i heach
    cases h
    obtain ⟨n, bs', hb, hS, hh, hb1⟩ := Leaf.Split.split_of hsp
    rw [hbs] at hb; cases hb
    refine ⟨M1, M', n, bs, cs, blocks, src, fr, cuts, hd, _, _, hhead, hbs, hS, hh, hb1, hM, hrc, List.isEmpty_iff.mp hclean, hbl, hops, eachOk_ok heach, rfl, ?_,
      fun K hK => outOf_le hK⟩
    intro K hK g hg
    have h1 : g ∈ (cuts.filterMap (siteCallee bs src)).eraseDups := List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨K, hK, hg⟩)
    refine ⟨h1, ?_⟩
    dsimp only
    rw [ite_eq_right]
    rw [List.isEmpty_iff]
    intro h2
    rw [h2] at h1
    cases h1
  · cases h

def checkCallsBoth (cfg : CheckConfig) (M : Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (who : FnId → Option Callee) (f : FnId) :
    Except Refusal Info :=
  match checkCallsX64 cfg M c hint tenv who f with
  | .ok i => .ok i
  | .error e =>
    if e.inBlock then
      match checkCallsX64 cfg M c { hint with facts := true } tenv who f with
      | .ok i => .ok i
      | .error _ => .error e
    else .error e

theorem calls_both {cfg : CheckConfig} {M : Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {who : FnId → Option Callee} {f : FnId}
    {i : Info} (h : checkCallsBoth cfg M c hint tenv who f = .ok i) : ∃ hint', checkCallsX64 cfg M c hint' tenv who f = .ok i := by
  unfold checkCallsBoth at h
  split at h
  · rename_i h1; cases h; exact ⟨_, h1⟩
  · split at h
    · split at h
      · rename_i h1; cases h; exact ⟨_, h1⟩
      · cases h
    · cases h

end Leaf.CallX

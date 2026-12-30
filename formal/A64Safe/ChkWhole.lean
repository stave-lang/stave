import A64Safe.ChkText
import A64Safe.ChkCalm
import A64Safe.HeapRow

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run A64Run.Emit A64Run.OutPlan A64Safe.OutRow

def lowest : Nat := 1
def highest : Nat := 2 ^ 52

def hushed (l : OLifted) : OLifted := { l with blocks := hush l.blocks }

def likeT (f kind : String) (g : Got) : String :=
  let one := s!"(A64Safe.Chk.{kind}_once {f}.fits rfl)"
  let two := s!"(A64Safe.Chk.{kind}_copy {f}.same)"
  if g.ns.isEmpty then two else if g.tw.isEmpty then one else s!"({two}.trans {one})"

def checksT (f : String) (l : OLifted) (g : Got) (pre : A64Safe.Ask) (L : List Want) : String :=
  let ns := ls toString g.ns
  let once_ := if g.ns.isEmpty then s!"{f}.blocks" else s!"(A64Safe.Chk.onces {ns} {f}.blocks)"
  let all := if g.tw.isEmpty then once_ else s!"(A64Safe.Chk.clone {f}.twins {once_})"
  s!"def {f}.checks : A64Safe.Cfg :=\n  {cfgT g.cfg}\n\n" ++
  (if g.ns.isEmpty then "" else s!"theorem {f}.fits : A64Safe.Chk.fitting {ns} {f}.blocks = true := by kernel_rfl\n\n") ++
  (if g.tw.isEmpty then "" else s!"def {f}.twins : List (Nat × List Nat) := {twinT g.tw}\n\ntheorem {f}.same : A64Safe.Chk.copies {f}.twins {once_} = true := by kernel_rfl\n\n") ++
  cleanT f "checks" g l.o.u.size all pre L

def quietT (f : String) (l : OLifted) (g : Got) (pre : A64Safe.Ask) (L : List Want) (ws : List Width) : String :=
  let end_ := if g.ns.isEmpty && g.tw.isEmpty then "quiet_of" else s!"quiet_like {likeT f "like" g}"
  checksT f l g pre L ++
  s!"theorem {f}.quiet : A64Safe.Chk.Quiet {f}.fn.u.sig.ret {f}.blocks {ls wT ws} {askT pre} {ls wantT L} :=\n  A64Safe.Chk.{end_} {f}.clean rfl (by kernel_rfl)\n\n"

def silentT (f : String) (l : OLifted) (g : Got) (pre : A64Safe.Ask) (L : List Want) (ws : List Width) : String :=
  let like := if g.ns.isEmpty && g.tw.isEmpty then "A64Safe.Chk.alike_same" else likeT f "alike" g
  checksT f l g pre L ++
  s!"theorem {f}.silent : A64Safe.Chk.Silent {f}.fn.u.sig.ret {f}.blocks {ls wT ws} {askT pre} {ls wantT L} :=\n  A64Safe.Chk.silent_like {like} {f}.clean rfl (by kernel_rfl)\n\n"

def cut2 (s a : String) : Option (String × String) := match s.splitOn a with
  | [x, y] => some (x, y)
  | _ => none

def rules : List String := ["plain", "plain_g", "plain_fields", "plain_fields_g", "ask", "ask_g", "zeros", "zeros_g", "deal", "deal_g"]

def calmT (f : String) (l : OLifted) (g : Got) (pre : A64Safe.Ask) (L : List Want) (args : List OutRow.Arg) (globs : List Nat) (src : String) : Option String := do
  let (head, rest) ← cut2 src s!"def {f}.blocks : List Blk :=\n"
  let (_, rest) ← cut2 rest s!"theorem {f}.checked : "
  let (said, rest) ← cut2 rest s!"def {f}.bufs"
  let (mid, rest) ← cut2 rest s!"theorem {f}.outside "
  let (binds, rest) ← cut2 rest " (k : Nat) :\n"
  let (_, room) ← cut2 binds "(hB : A64Safe.Covers "
  let (goal, proof) ← cut2 rest "kernel_exact A64Safe.fine_"
  let rule := (proof.splitOn " ").headD ""
  if !rules.contains rule then none
  let vs := "[" ++ ", ".intercalate (args.zipIdx.map fun (a, j) => s!"{wT a.wd} a{j}") ++ "]"
  let vs := if globs.isEmpty then vs else s!"({vs} ++ {ls (fun m => s!"g{m}") (List.range globs.length)}.map Val.x)"
  let ws := args.map (·.wd) ++ globs.map fun _ => Width.x
  return head ++ s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate (l.blocks.map blkS)}]\n\n" ++ s!"theorem {f}.checked : " ++ said ++
    s!"def {f}.bufs" ++ mid.replace s!"{f}.blocks" s!"(A64Safe.Chk.hush {f}.blocks)" ++ quietT f l g pre L ws ++
    s!"theorem {f}.outside " ++ binds ++ s!"\n    (hpre : A64Safe.meets {vs} {askT pre} = true) (hlow : A64Safe.Chk.Low {lowest} {highest} {(room.splitOn " M)").headD ""}) (k : Nat) :\n" ++
    goal ++ s!"kernel_exact A64Safe.Chk.calm_{rule} {f}.quiet rfl hpre (by kernel_rfl) hlow" ++ (proof.drop rule.length).toString

def needs : String := "; no check of the compiler is reached; each pointer is not null, aligned for its type, and lies with all its bytes in the lower 2 ^ 52 addresses [assume buffers addresses]"

def silentOk (l : OLifted) (P : List Nat) : Bool := (trapsOf l.blocks).all P.contains

def freshAt (l : OLifted) : List Nat := l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with
  | .deal pc _ D _ _ => match D.back with
    | .fresh _ => if ["malloc", "calloc"].contains D.name then some pc else none
    | _ => none
  | _ => none

def hushOf (p l : String) : Except String HeapRow.Hushed := do
  let some (r, o) := HeapRow.liftedOf l | throw "not lifted"
  let brks := trapsOf o.blocks
  if brks.isEmpty then throw "no check of the compiler"
  let pre := preOf p
  let L := (wantsOf p).filter fun x => !x.a && (freshAt o).contains x.pc
  let g := studyC pre L o brks
  if !silentOk o g.P then throw "no proof that the checks of the compiler are not reached"
  return ⟨silentT r.name o g pre L (r.args.map (·.wd) ++ r.globs.map fun _ => Width.x), askT pre, ls wantT L⟩

structure Told where
  rows : List String
  lean : String
  more : String
  facts : String

def tellC (pre : A64Safe.Ask) (L : List Want) (r : Req) (l : OLifted) : Except String Told :=
  let brks := trapsOf l.blocks
  let g := studyC pre L l brks
  if !silentOk l g.P then .error s!"no proof that the check of the compiler at {", ".intercalate ((brks.filter fun pc => !g.P.contains pc).eraseDups.map fun pc => hx (4 * pc))} is not reached" else
  ((do
    let h := hushed l
    let seen ← drive h (allArgsL r h) lvls 14 160
    if seen.deep.isSome then return .error "loads a pointer from memory and accesses through it"
    if seen.bad.isSome || seen.slip.isSome then return .error "a run of the model leaves the buffers or its own frame"
    let v ← outsideRow r h seen
    if v.lean == "" then return .error ((v.row.splitOn "\t").getD 5 "no theorem")
    let acc ← accessRows r.name (askOf r []) h (allArgsL r h) r.args.length seen
    match calmT r.name l g pre L r.args r.globs v.lean with
    | none => return .error "the theorem about accesses has a shape that the checks of the compiler are not fitted into"
    | some t =>
      let other ← if v.more != "" || (v.lean.splitOn "A64Safe.Lent.ok ").length < 2 then pure v.more else do
        let (st, _, weak) ← study h (allArgsL r h) seen
        pure (if weak.isEmpty then (Paper.mk r.name st r.globs r.gmap (r.tabs.map (·.1)) r.words).src r.strangers else "")
      let more := if other == "" then "" else (calmT r.name l g pre L r.args r.globs other).getD ""
      let (e, rows) := All.tell r.name l r.args r.globs r.edges r.strays t
      return .ok ⟨acc ++ rows ++ [v.row ++ needs], t ++ e, if more == "" then "" else more ++ e, v.facts⟩ : R (Except String Told)).run 0x1234567).1

def toldC (pre : A64Safe.Ask) (L : List Want) (r0 : Req) : Except String Told := do
  let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
  if !r.odd.isEmpty then throw s!"not lifted: {oddsText r.odd}"
  match planO (askOf r []) with
  | .error e => throw s!"not lifted: {e.text}"
  | .ok l =>
    if (trapsOf l.blocks).isEmpty then throw ""
    match tellC pre (L.filter (·.a)) r l with
    | .ok t => return { t with rows := shiftRows r ++ t.rows }
    | .error e =>
      let a := { askOf r [] with cutMin := 1000000 }
      if spread a > 4000 then throw e
      match planO a with
      | .error _ => throw e
      | .ok l' =>
        if l'.blocks.length == l.blocks.length then throw e
        match tellC pre (L.filter (·.a)) r l' with
        | .ok t => return { t with rows := shiftRows r ++ t.rows }
        | .error _ => throw e

def headW : String := "import A64Safe.ChkCalm\nimport A64Safe.ChkParts\nimport A64Safe.LiveVc\nimport A64Run.KnowTable\nimport A64Safe.OutHit\nimport A64Safe.LentPart\nimport A64Safe.EndText\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def deepText : String := "loads a pointer from memory and accesses through it"

def reworded (from_ why row : String) : String :=
  if why == "" || (row.splitOn from_).length < 2 then row else "\t".intercalate ((row.splitOn "\t").take 5 ++ [why])

def ordinary (why : String) (r0 : Req) : Option Told :=
  let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
  if !r.odd.isEmpty then none else
  match planO (askOf r []) with
  | .error _ => none
  | .ok l =>
    let (v, acc) := study1 r l
    some ⟨shiftRows r ++ acc ++ [reworded deepText why v.row], v.lean, v.more, v.facts⟩

def patienceOf (limit : Option String) : Nat := min 140 (((limit.bind (·.toNat?)).getD 60) * 2 / 5)

def waited {α : Type} (secs : Nat) (f : Unit → Except String α) : IO (Except String α) := do
  let t := Task.spawn (prio := .dedicated) f
  for _ in [0:20 * secs] do
    if ← IO.hasFinished t then return t.get
    IO.sleep 50
  return .error s!"the search for the checks of the compiler had no answer in {secs} s"

def writeC (last : IO.Ref String) (out : String) (facts : Bool) (l : String) : IO (Option String) := do
  if l.startsWith "pre " then
    last.set l
    return some ""
  let p ← last.get
  last.set ""
  let patience := patienceOf (← IO.getEnv "A64_BLOCK_LIMIT")
  if HeapRow.isMine l then
    let hushed ← if p == "" then pure none else (·.toOption) <$> waited patience fun _ => hushOf p l
    HeapRow.writeMine out facts l hushed
  else
    if p == "" then return none
    match reqOf l with
    | none => return none
    | some r0 =>
      let (head, t) := match ← waited patience fun _ => toldC (preOf p) (wantsOf p) r0 with
        | .error why => (paperOf, ordinary why r0)
        | .ok t => ((headW ++ ·), some t)
      match t with
      | none => return none
      | some t =>
        if facts then IO.eprint t.facts
        for (s, e) in [(t.lean, ".lean"), (t.more, ".more")] do if s != "" then
          IO.FS.writeFile (out ++ "/" ++ r0.name ++ e) (head s)
        return some (String.join (t.rows.map (· ++ "\n")))

end A64Safe.Chk

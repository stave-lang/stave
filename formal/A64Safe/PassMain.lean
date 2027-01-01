import A64Safe.PassNames
import A64Safe.PassRing
import A64Safe.GiveFind
import A64Safe.OutFillFind

set_option autoImplicit false

open A64 A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Pass

def head : String := "import A64Safe.LiveVc\nimport A64Safe.KnowEnd\nimport A64Run.KnowTable\nimport A64Safe.LentPart\nimport A64Safe.EndText\nimport A64Safe.OutHit\nimport A64Safe.OutAll\nimport A64Safe.PassNest\nimport A64Safe.PassLoop\nimport A64Safe.GiveVc\nimport A64Safe.OutSure\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def paper (t : String) : String := (if (t.splitOn "A64Safe.Excl.").length > 1 then "import A64Safe.ExclEnd\n" else "") ++ head ++ t

structure Done where
  name : String
  deal : Option Deal
  why : String
  globs : List Nat
  depth : Nat
  text : String
  deps : List (String × String)
  assumes : List String
  caps : List (Deal × String × Nat) := []
  rows : List String := []
  sure : List Nat := []
  near : Option (Deal × Nat) := none
  tell : Thunk (List (Deal × String)) := Thunk.pure []
  given : Bool := false
  far : List String := []
  backs : List String := []
  deriving Inhabited

def Done.said (d : Done) : List String := d.sure.map (fun k => s!"{d.name}.fills{k}") ++ d.backs

def Done.closer (d : Done) : Done := match d.near with
  | some (D, k) => { d with deal := some D, sure := d.sure ++ [k], near := none }
  | none => d

def Done.at_ (d : Done) (k : Nat) : Done :=
  match d.caps[min k (d.caps.length - 1)]? with
  | some (D, t, n) => { d with deal := some D, text := t, depth := n }
  | none => d

def Done.tells (d : Done) (k : Nat) : Done :=
  let l := d.tell.get
  match l[min k (l.length - 1)]? with
  | some (D, t) => { d with deal := some D, text := t, given := true, sure := [], near := none }
  | none => d

def plain (s : String) : String := (((s.dropWhile (· == '!')).toString.splitOn "|").headD "")

def callsOf (r : Req) : List (Nat × String) := (r.callees ++ r.strangers).zipIdx.map fun (n, g) => (g, plain n)

def usesPtr (l : OLifted) : Bool := !l.o.u.outs.isEmpty || l.o.u.code.any fun c => match c with | .word w => byReg w | _ => false

def keyOf (n : String) : String := if n.startsWith "old_" then n else "old_" ++ n

def merge (l : List (String × String)) : Option (List (String × String)) :=
  l.foldl (fun acc p => acc.bind fun a => match a.find? (·.1 == p.1) with
    | some q => if q.2 == p.2 then some a else none
    | none => some (a ++ [p])) (some [])

def settledIn (name : String) (said : String) : Bool := (said.splitOn s!"theorem {name}.settled").length == 2

def pickText (wide : List String) (name : String) (p : Verdict × List String) : Verdict × List String :=
  if wide.contains name && p.1.more != "" then ({ p.1 with lean := p.1.more }, p.2) else p

def soften (writes : Bool) (row : String) : String :=
  let has (t : String) : Bool := (row.splitOn t).length > 1
  let run := "seen in a run of the model with invented answers of the callee, no theorem"
  if has "\tinput\t" && has s!" {2 ^ 64} bytes" then
    ((row.replace "\tinput\t" "\tunknown\t").replace run "no bound of the depth of the recursive callee found").replace "seen in a run of the model, no theorem" "no bound of the depth of the recursive callee found"
  else if writes && has "\tunwritten\tinput\t" then
    (row.replace "\tunwritten\tinput\t" "\tunwritten\tunknown\t").replace run "seen in a run where the callee writes nothing; its contract does not say which bytes it surely writes"
  else row

def unsure (row : String) : String :=
  (row.replace "\tinput\t" "\tunknown\t").replace "seen in a run of the model, no theorem" "seen in a run of the model with an answer that the contract of the own callee allows, no theorem"

def stripOwnAssumes (row : String) (extra : List String) : String :=
  match row.splitOn "; [assume " with
  | [pre, rest] =>
    match rest.splitOn "]" with
    | inside :: tail =>
      let kept := (inside.splitOn " ").filter fun n =>
        n != "" && !n.startsWith "contract:old_" && !n.startsWith "callee:old_"
      let all := (kept ++ extra).eraseDups
      let tag := if all.isEmpty then "" else s!"; [assume {" ".intercalate all}]"
      pre ++ tag ++ "]".intercalate tail
    | [] => row
  | _ =>
    let all := extra.eraseDups
    row ++ if all.isEmpty then "" else s!"; [assume {" ".intercalate all}]"

def witnessRow (name : String) (row : String) (extra : List String) : String :=
  match row.splitOn "\t" with
  | [f, pc, kind, _, _, why] =>
    let clean := (((why.replace "; seen in a run of the model with invented answers of the callee, no theorem" "").replace "; seen in a run of the model with an answer that the contract of the own callee allows, no theorem" "").replace "; seen in a run of the model, no theorem" "").replace "; the run needs a value that the model leaves open, so it decides nothing" ""
    let k := if ["outside", "contract", "div0", "min_div", "shift", "null"].contains kind then kind else "outside"
    "\t".intercalate [f, pc, k, "input", name ++ ".leaves", stripOwnAssumes clean extra]
  | _ => row

def searchRow (r : Req) (h : A64Safe.LinkSearch.Hit) : String :=
  "\t".intercalate [r.name, hx (h.pc - 0x10000#64).toNat, h.kind, "input", r.name ++ ".leaves", h.detail ++ searchTags r h.tags]

def step (wide : List String) (done : List Done) (r : Req) (allReqs : List Req := []) : Done × Option String × Bool :=
  let look (n : String) : Option Done := done.find? fun d => d.name == keyOf n
  let calls := callsOf r
  let ready := calls.filterMap fun (g, n) => (look n).bind fun d => d.deal.map fun D => (g, d, D)
  let r' : Req := { r with callees := [], strangers := r.callees ++ r.strangers, deals := (ready.map fun (g, _, D) => (g, D)) ++ r.deals.filter fun p => !ready.any fun q => q.1 == p.1 }
  let vague := ready.any fun (_, d, _) => d.given
  let fail (why : String) (more : Bool := false) (rows : List String := []) : Done × Option String × Bool :=
    ({ name := r.name, deal := none, why := why, globs := [], depth := 0, text := "", deps := [], assumes := [], rows := if vague then rows.map unsure else rows }, none, more)
  let page (t : String) : String := (if (t.splitOn "A64Safe.Region.").length > 1 then "import A64Safe.Veil\n" else "") ++
    (if (t.splitOn "A64Safe.Pass.gets_mixed ").length > 1 then "import A64Safe.PassMix\n" else "") ++ paper t
  if !r.odd.isEmpty then fail s!"not lifted: {oddsText r.odd}" else
  if !r.forms.isEmpty && (onlyNull r).isSome && ready.isEmpty then
    match searchLink r' allReqs true with
    | some h =>
      ({ name := r.name, deal := none, why := "a pointer that may be null", globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
    | none => fail "a pointer that may be null"
  else
  match planO (askOf r' []) with
  | .error e =>
    match searchLink r' allReqs true with
    | some h =>
      ({ name := r.name, deal := none, why := s!"not lifted: {e.text}", globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
    | none => fail s!"not lifted: {e.text}"
  | .ok l =>
    if !r.forms.isEmpty && (onlyNull r).isNone then
      match rangedSrc r l with
      | some (D, fullText, assumes) =>
        ({ name := r.name, deal := some D, why := "", globs := [], depth := l.o.u.sig.depth, text := fullText, deps := [], assumes := assumes, rows := [] }, some (page fullText), false)
      | none =>
        match searchLink r' allReqs true (some l.o.u.sig.depth) with
        | some h =>
          ({ name := r.name, deal := none, why := "a buffer whose length is an end pointer or a table of cases", globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
        | none => fail "a buffer whose length is an end pointer or a table of cases"
    else
    let (v, more) := pickText wide r.name (study1 (filledIn r') l)
    let v := if vague then { v with lean := v.lean.replace "  out_vc\n" "  give_vc\n" } else v
    if !settledIn r.name v.lean then
      let witOpt := if calls.isEmpty then none else v.hit.bind fun (c, seed) =>
        if r'.nullFnArgs.any fun j => A64Safe.OutRow.natOf (c.as.getD j default) != 0 then none
        else linkWitness r' l c seed allReqs true
      match witOpt with
      | some (wt, _, wtags) =>
        let whyTxt := ("no complete theorem: " ++ (((v.row :: more).find? fun s => (s.splitOn "unknown").length > 1).getD v.row).replace "\t" " ")
        let wrow := witnessRow r.name v.row wtags
        ({ name := r.name, deal := none, why := whyTxt, globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [wrow] }, some (paper wt), false)
      | none =>
        match searchLink r' allReqs true (some l.o.u.sig.depth) with
        | some h =>
          let whyTxt := ("no complete theorem: " ++ (((v.row :: more).find? fun s => (s.splitOn "unknown").length > 1).getD v.row).replace "\t" " ")
          ({ name := r.name, deal := none, why := whyTxt, globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
        | none =>
          fail ("no complete theorem: " ++ (((v.row :: more).find? fun s => (s.splitOn "unknown").length > 1).getD v.row).replace "\t" " ") true (if ready.isEmpty then [] else (v.row :: more).map (soften (ready.any fun (_, d, _) => (d.deal.map (·.spans.any (·.wr))).getD false)))
    else
    let held := if r.forms.isEmpty then some v.lean else nullText r' l v.lean
    if held.isNone then
      match searchLink r' allReqs true (some l.o.u.sig.depth) with
      | some h =>
        ({ name := r.name, deal := none, why := "no proof for the runs with a null pointer", globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
      | none => fail "no proof for the runs with a null pointer"
    else
    let v := { v with lean := held.getD "" }
    let missingOwn := calls.any fun (g, n) =>
      (done.any fun d => d.name == keyOf n && d.deal.isNone) ||
      (!ready.any (fun (g', _, _) => g' == g) && allReqs.any (fun q => q.name == keyOf n))
    let missHit := if missingOwn then searchLink r' allReqs true (some l.o.u.sig.depth) else none
    match missHit with
    | some h =>
      ({ name := r.name, deal := none, why := "a callee has no contract", globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow r' h] }, some (paper h.lean), false)
    | none =>
    if !ready.isEmpty && !noHands l.o.u then fail "a callee hands out or takes a block, and an own function is called as well: no rule that the block lies apart from the stack of the own function" else
    let ties : List Tie := calls.map fun (g, n) => match ready.find? fun q => q.1 == g with
      | some (_, d, _) => ⟨g, d.name, true, d.globs, d.depth, d.sure, d.far⟩
      | none => ⟨g, n, false, [], 0, [], []⟩
    let near := ready.map fun (_, d, _) => d
    match merge (near.flatMap fun d => d.deps ++ [(d.name, d.text)]) with
    | none => fail "one callee with two bounds"
    | some deps =>
    let mine := (ties.filter (!·.own)).map (fun t => if r'.deals.any fun p => p.1 == t.g then A64Safe.Aim.nameOf t.name else "callee:" ++ t.name) ++ byPointer r' l
    let others := (namesOf r' v ++ wholeNames more).filter fun n => !ready.any fun (_, d, _) => n == "contract:" ++ d.name || n == "contract:" ++ (d.name.drop 4).toString || n == "callee:" ++ d.name
    let assumes := (others ++ mine ++ near.flatMap (·.assumes)).eraseDups
    let backs := (near.flatMap Done.said).eraseDups
    let ds := l.o.u.sig.depth
    let full := if ties.isEmpty then 0 else below ties
    let own := if ready.isEmpty then "" else (ownSrc r.name l.o.u ties (usesPtr l) v.lean).getD ""
    let (deal, gets, why, sure, beside, tell) : Option Deal × String × String × List Nat × Option (Deal × Nat) × Thunk (List (Deal × String)) := match shapeOf r.name r.args r'.globs l true with
      | .error e => (none, "", e, [], none, Thunk.pure [])
      | .ok s =>
        if s.mixed && triesIn v.lean then (none, "", "an argument in a floating point register, in a function that repeats an exclusive access", [], none, Thunk.pure []) else
        if usesPtr l then (none, "", "a call through a pointer", [], none, Thunk.pure []) else
        if !ties.isEmpty && !noHands l.o.u then (none, "", "a callee hands out or takes a block", [], none, Thunk.pure []) else
        if (ownTies ties).any fun t => !t.globs.isEmpty then (none, "", "a global of a callee", [], none, Thunk.pure []) else
        match dealOf s.contract l.o.u.sig.ret with
        | none => (none, "", "the contract has no form that a caller can check", [], none, Thunk.pure [])
        | some D =>
          let D := A64Safe.Give.withKeeps l D
          let full := if r'.globs.isEmpty && !s.mixed then A64Safe.Fill.fillsOf l D else []
          let E := A64Safe.Fill.best D full
          let other := if r'.globs.isEmpty && !s.mixed then A64Safe.Fill.closeOf l E (full.map (·.at_)) else none
          let src (D' : Deal) (new all : List A64Safe.Fill.Sure) : String :=
            if new.isEmpty then "" else A64Safe.Fill.text r.name l.o.u.sig.ret l.o.u.sig.args D' new ++ A64Safe.Fill.swornText r.name l.o.u D all ties
          (some E, s.dealSrc D ties ++ s.getsSrc v.lean ties ++ src D full full ++ src E other.toList (full ++ other.toList), "", full.map (·.at_), other.map fun q => (A64Safe.Fill.best E [q], q.at_),
            Thunk.mk fun _ => if s.mixed then [] else (A64Safe.Give.tells r' s v.lean ties).map fun (D, t) => (D, v.lean ++ t))
    let text := v.lean ++ gets
    let rows := if own == "" then [] else claim r.name (toString (ds + full)) assumes more (sure := backs)
    ({ name := r.name, deal := deal, why := why, globs := r'.globs, depth := ds + full, text := text, deps := deps, assumes := assumes, rows := rows, sure := sure, near := beside, tell := tell, far := farOf l.o.u ties, backs := backs }, some (page (String.join (deps.map (·.2)) ++ text ++ own)), false)

def bounds : List Nat := [2, 9, 17, 33, 64, 65, 129, 256, 257, 1024, 65536]

def stepG (wide : List String) (done : List Done) (r : Req) (allReqs : List Req := []) : Done × Option String × Bool :=
  let first := step wide done r allReqs
  if first.2.1.isSome || !first.2.2 then first else
  let near := (callsOf r).map fun (_, n) => keyOf n
  let n := (done.filter fun d => near.contains d.name).foldl (fun n d => max n d.tell.get.length) 0
  ((List.range n).findSome? fun k =>
    let x := step wide (done.map fun d => if near.contains d.name then d.tells k else d) r allReqs
    if x.2.1.isSome then some x else none).getD first

def stepN (wide : List String) (done : List Done) (r : Req) (allReqs : List Req := []) : Done × Option String := Id.run do
  let near := (callsOf r).filterMap fun (_, n) => done.find? fun d => d.name == keyOf n
  if near.all (·.caps.isEmpty) then
    let (d, t, _) := stepG wide done r allReqs
    return (d, t)
  let most := (near.map (·.caps.length)).foldl max 1 - 1
  let (d, t, _) := stepG wide (done.map (·.at_ most)) r allReqs
  if t.isNone then return (d, t)
  for k in List.range most do
    let (d, t, more) := stepG wide (done.map (·.at_ k)) r allReqs
    if t.isSome then return (d, t)
    if !more then break
  return (d, t)

def stepK (wide : List String) (done : List Done) (r : Req) (allReqs : List Req := []) : Done × Option String :=
  let one := stepN wide done r allReqs
  if one.2.isSome || !(callsOf r).any fun (_, n) => done.any fun d => d.name == keyOf n && d.near.isSome then one else
  let two := stepN wide (done.map (·.closer)) r allReqs
  if two.2.isSome || one.1.why == two.1.why then (if two.2.isSome then two else one) else
    ({ one.1 with why := s!"{one.1.why}; and with what the callees surely write to a buffer that lies apart from their others: {two.1.why}" }, one.2)

def ringStep (wide : List String) (rs : List Req) : Except String (List Done × List String) := do
  let names := rs.map (·.name)
  let turns (r : Req) : List (Nat × Nat) := (callsOf r).filterMap fun (g, n) => if names.contains (keyOf n) then some (g, names.idxOf (keyOf n)) else none
  let others (r : Req) : Except String (List (Nat × String × Deal)) := ((callsOf r).filter fun (_, n) => !names.contains (keyOf n)).mapM fun (g, n) => match r.deals.lookup g with
    | none => .error s!"a cycle that also calls {n}"
    | some D => if D.spans.any A64Safe.Fill.counts then .error s!"a cycle that also calls {n}, which writes" else .ok (g, n, D)
  let lensOf (r : Req) : List Lens := r.args.zipIdx.filterMap fun (a, i) => if a.size > 0 then (lenOf a).map fun t => (⟨.arg i, t⟩ : Lens) else none
  let dealAt (wr : Bool) (r : Req) : Except String Deal := match dealOf (ofLens r.name (r.args.map (·.wd)) true wr (lensOf r)) r.ret with
    | some D => .ok D
    | none => .error "the contract has no form that a caller can check"
  let lift (wr : Bool) (r : Req) : Except String (Req × OLifted) := do
    let ds ← (turns r).mapM fun (g, j) => do return (g, ← dealAt wr (rs.getD j r))
    let far ← others r
    let r' : Req := { r with callees := [], strangers := r.callees ++ r.strangers, deals := ds ++ far.map fun (g, _, D) => (g, D) }
    match planO (askOf r' []) with
    | .error e => .error s!"not lifted: {e.text}"
    | .ok l => if noHands l.o.u then return (r', l) else .error "a cycle that also calls a function that hands out or takes a block"
  let first ← rs.mapM (lift true)
  let wr := first.any fun (_, l) => (movesOf l).any fun m => match m with | .store .. => true | _ => false
  let ls ← rs.mapM (lift wr)
  let ts : List Turn := (rs.zip ls).map fun (r, (_, l)) => ⟨r.name, l, turns r, litsIn l⟩
  let whole ← (rs.zip ls).mapM fun (r, (_, l)) => match shapeOf r.name r.args [] l with
    | .error e => .error e
    | .ok s => if usesPtr l then .error "a call through a pointer" else .ok ({ s with rd := true, wr := wr } : Shape)
  let argc := (rs.map (·.args.length)).foldl min 100
  let ints := (List.range argc).filter fun i => rs.all fun r => (r.args[i]?).any fun a => a.size == 0 && !a.fl
  let widest (f : Form) : Width := if rs.any fun r => ((f.uses.head?.bind (r.args[·]?)).map (·.wd)) == some .x then .x else .w
  let lits := (ts.flatMap (·.lits)).eraseDups
  let near (l : List Nat) : List Nat := (l ++ l.map (· + 1) ++ l.map (· - 1)).eraseDups
  let small := lits.filter (· < 100000)
  let consts := (near small ++ small.flatMap (fun m => small.map (m + ·)) ++ [1023, 4095, 65535]).eraseDups
  let tall := (near (lits.filter fun n => 0 < n && n < 4294967296) ++ [2 ^ 30, 2 ^ 31]).eraseDups
  let sized := ints.flatMap (fun i => consts.map (Form.upto · i) ++ consts.map (Form.from_ · i) ++ [Form.half i] ++ tall.map (Form.twice · i))
  let ranked := (sized.filterMap fun f => (f.levels (widest f)).map fun K => (K, f)).mergeSort fun a b => a.1 ≤ b.1
  let forms := ranked.map (·.2) ++ ints.map Form.arg ++ ints.flatMap fun i => (ints.filter (· != i)).map (Form.less i)
  let pick := forms.findSome? fun f => (ts.mapM fun t => fallsFor t f).map fun fs => (f, fs)
  match pick with
  | none => .error "a cycle of calls without a number that falls"
  | some (f, fs) =>
    let top := f.levels (widest f)
    let ms ← ((whole.zip ts).zip ((rs.zip ls).zip fs)).mapM fun ((s, t), (((r, (r', l)), facts))) => do
      let (v, more) := pickText wide r'.name (study1 r' l)
      let far ← others r
      if settledIn r'.name v.lean then return (⟨s, f, t, far.map (·.1), v.lean, facts, top, (namesOf r' v ++ wholeNames more ++ far.map fun p => A64Safe.Aim.nameOf p.2.1).eraseDups, more⟩ : Member)
      else .error ("no complete theorem: " ++ (((v.row :: more).find? fun s => (s.splitOn "unknown").length > 1).getD v.row).replace "\t" " ")
    let ds ← rs.mapM (dealAt wr)
    let text := String.join ((ms.zip ds).map fun (m, D) => m.said ++ m.baseSrc D ms) ++ String.join (ms.map fun m => fallSrc m.t m.f m.facts) ++
      String.join (ms.zipIdx.map fun (m, i) => m.nextSrc i ms) ++ ringSrc ms
    let key := "ring " ++ ringName ms
    let assumes := (ms.flatMap (·.names)).eraseDups.filter fun n => !names.any fun m => n == "contract:" ++ m || n == "contract:" ++ (m.drop 4).toString || n == "callee:" ++ m
    let deep := match top with
      | some K => toString (K * ringDepth ms)
      | none => s!"{f.deep}*{ringDepth ms}"
    let most := if ringDepth ms = 0 then "0" else deep
    let out := ms.zipIdx.map fun (m, i) =>
      let caps := (f.steps (widest f) bounds).filterMap fun K => (dealOf (if top == some K then m.s.contract else capped m.s.contract m.f.tm (m.f.lim K)) m.s.l.o.u.sig.ret).map fun D => (D, m.capSrc i ms K, K * ringDepth ms)
      ({ name := m.s.name, deal := (caps.head?).map (·.1), why := "", globs := [], depth := 0, text := "", deps := [(key, text)], assumes := assumes, caps := caps, rows := claim m.s.name deep assumes m.more most } : Done).at_ 0
    return (out, (out.zip (ms.zipIdx)).map fun (d, (m, i)) => paper (text ++ (d.at_ 1).text ++ m.ownSrc i ms))

def group (rs : List Req) : List (List Req) := Id.run do
  let names := rs.map (·.name)
  let next (n : String) : List String := match rs.find? (·.name == n) with
    | some r => ((callsOf r).map fun (_, m) => keyOf m).filter names.contains
    | none => []
  let reach (n : String) : List String := Id.run do
    let mut seen := next n
    for _ in List.range rs.length do
      let more := (seen.flatMap next).filter (!seen.contains ·) |>.eraseDups
      if more.isEmpty then break
      seen := seen ++ more
    return seen.eraseDups
  let table := rs.map fun r => (r, reach r.name)
  let mut left := table
  let mut out : List (List Req) := []
  for _ in List.range rs.length do
    match left.find? fun (r, to) => to.all fun n => !(left.any fun q => q.1.name == n) || ((table.find? fun q => q.1.name == n).any fun q => q.2.contains r.name) with
    | none => break
    | some (r, to) =>
      let mine := left.filter fun q => q.1.name == r.name || (to.contains q.1.name && q.2.contains r.name)
      out := out ++ [mine.map (·.1)]
      left := left.filter fun q => !mine.any fun p => p.1.name == q.1.name
  return out

def main (argv : List String) : IO UInt32 := do
  let out := argv.headD "."
  let text ← (← IO.getStdin).readToEnd
  let lines := ((text.splitOn "\n").map fun l => l.trimAscii.toString).filter fun l => l.startsWith "fn "
  let mut done : List Done := []
  let mut rows : List String := []
  let say (d : Done) (kind : String) : IO Unit := IO.println s!"{d.name}\t{kind}\t{if d.deal.isSome then "callee" else "-"}\t{" ".intercalate d.assumes}\t{d.why}"
  let allReqs := lines.filterMap formed
  for rs in group allReqs do
    match rs with
    | [] => pure ()
    | r :: t =>
      if t.isEmpty && !(callsOf r).any fun (_, n) => keyOf n == r.name then
        let (d, text) := stepK (argv.drop 1) done r allReqs
        done := done ++ [d]
        rows := rows ++ d.rows
        if let some x := text then IO.FS.writeFile (out ++ "/" ++ r.name ++ ".lean") x
        say d (if text.isNone then "open" else if d.deal.isNone then "witness" else if d.deps.isEmpty then "alone" else "own")
      else match ringStep (argv.drop 1) rs with
        | .error e =>
          for q in rs do
            let q' : Req := { q with callees := [], strangers := q.callees ++ q.strangers }
            match if q.odd.isEmpty then searchLink q' allReqs true else none with
            | some h =>
              let d : Done := { name := q.name, deal := none, why := e, globs := [], depth := 0, text := "", deps := [], assumes := [], rows := [searchRow q' h] }
              done := done ++ [d]
              rows := rows ++ d.rows
              IO.FS.writeFile (out ++ "/" ++ q.name ++ ".lean") (paper h.lean)
              say d "witness"
            | none =>
              let d : Done := { name := q.name, deal := none, why := e, globs := [], depth := 0, text := "", deps := [], assumes := [] }
              done := done ++ [d]
              say d "loop"
        | .ok (ds, texts) =>
          done := done ++ ds
          rows := rows ++ ds.flatMap (·.rows)
          for (d, x) in ds.zip texts do
            IO.FS.writeFile (out ++ "/" ++ d.name ++ ".lean") x
            say d "ring"
  IO.FS.writeFile (out ++ "/pass.tsv") (String.join (rows.map (· ++ "\n")))
  return 0

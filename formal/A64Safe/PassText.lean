import A64Safe.OutRow
import A64Safe.OutAllFind
import A64Safe.PassMix
import A64Safe.OutSure
import A64Safe.RegionRow

set_option autoImplicit false

namespace A64Safe.Pass

open A64 A64Run A64Run.Emit A64Run.OutPlan A64Safe.OutRow

def lenOf (a : OutRow.Arg) : Option Need.Tm :=
  match a.cnt with
  | .none => none
  | .lit n => some (.lit (a.size * n))
  | .arg j => some (if a.size == 1 then .arg j else .mul (.lit a.size) (.arg j))

def tmSrc : Need.Tm → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .add a b => s!"(.add {tmSrc a} {tmSrc b})"
  | .sub a b => s!"(.sub {tmSrc a} {tmSrc b})"
  | .mul a b => s!"(.mul {tmSrc a} {tmSrc b})"
  | .ite o x y a b => s!"(.ite {match o with | .eq => ".eq" | .le => ".le"} {tmSrc x} {tmSrc y} {tmSrc a} {tmSrc b})"
  | _ => "(.lit 0)"

def cdSrc : Need.Cd → String
  | .tt => ".tt"
  | .rel o x y => s!"(.rel {match o with | .eq => ".eq" | .le => ".le"} {tmSrc x} {tmSrc y})"
  | .mod x k d => s!"(.mod {tmSrc x} {k} {d})"
  | .not d => s!"(.not {cdSrc d})"
  | .and a b => s!"(.and {cdSrc a} {cdSrc b})"
  | .or a b => s!"(.or {cdSrc a} {cdSrc b})"

def casesTm (z k : Nat) : List (Nat × Nat × Nat) → Need.Tm
  | [] => .lit 0
  | [(_, _, n)] => .lit (z * n)
  | (_, hi, n) :: t => .ite .le (.arg k) (.lit hi) (.lit (z * n)) (casesTm z k t)

def gpAt (args : List OutRow.Arg) (i : Nat) : Nat := ((args.take i).filter (!·.fl)).length

def toGp (args : List OutRow.Arg) : Need.Tm → Need.Tm
  | .arg i => .arg (gpAt args i)
  | .mul a b => .mul (toGp args a) (toGp args b)
  | t => t

def condOf (args : List OutRow.Arg) (forms : List (Nat × ArgForm)) : Need.Cd :=
  forms.foldl (fun acc (j, fm) => match fm with
    | .upto k =>
      let gi := gpAt args j
      let gk := gpAt args k
      let c := Need.Cd.and (.rel .le (.arg gi) (.arg gk)) (.rel .le (.sub (.arg gk) (.arg gi)) (.lit (2 ^ 63 - 1)))
      match acc with | .tt => c | _ => .and acc c
    | _ => acc) .tt

def rangedLens (args : List OutRow.Arg) (forms : List (Nat × ArgForm)) : List Lens :=
  args.zipIdx.filterMap fun (a, i) =>
    if a.size == 0 then none
    else match forms.lookup i with
      | some (.cases k l) => some ⟨.arg (gpAt args i), casesTm a.size (gpAt args k) l⟩
      | some (.upto k) => some ⟨.arg (gpAt args i), .sub (.arg (gpAt args k)) (.arg (gpAt args i))⟩
      | _ => (lenOf a).map fun t => ⟨.arg (gpAt args i), toGp args t⟩

def baseSrc : Need.Base → String
  | .arg i => s!".arg {i}"
  | .glob k => s!".glob {k}"
  | .at _ _ => ".arg 0"

def movesOf (l : OLifted) : List Move := l.blocks.flatMap (·.moves)

def pulls : Prog → Bool
  | .ret _ | .jump _ _ => false
  | .bind _ _ k | .callT _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => pulls k
  | .ite _ a b => pulls a || pulls b
  | .callP _ g _ k => g ≥ outBase || pulls k

def loads (l : OLifted) : Bool :=
  ((movesOf l).any fun m => match m with | .load .. => true | .deal _ _ D _ _ => D.spans.any (!·.wr) | _ => false) || l.blocks.any fun b => pulls b.body

def stores (l : OLifted) : Bool := (movesOf l).any fun m => !noStore m

structure Shape where
  name : String
  args : List OutRow.Arg
  globs : List Nat
  rd : Bool
  wr : Bool
  l : OLifted

def shapeOf (name : String) (args : List OutRow.Arg) (globs : List Nat) (l : OLifted) (mixed : Bool := false) : Except String Shape :=
  let u := l.o.u
  if u.sig.fret then .error "a result in a floating point register" else
  if !mixed && args.any (·.fl) then .error "an argument in a floating point register" else
  if args.any (·.text) then .error "a text without a length" else
  if args.any fun a => !a.fields.isEmpty then .error "a pointer that stands in a struct" else
  if args.any fun a => a.size > 0 && match a.cnt with | .lit _ => false | .arg j => !(args[j]?).any (fun b => !b.fl && b.size == 0) | .none => true then .error "a pointer without a length" else
  if (args.filter (!·.fl)).length > 8 || (args.filter (·.fl)).length > 8 then .error "more than eight arguments" else
  if args.zipIdx.any fun (a, i) => let k := u.sig.locs.getD i i; if a.fl then k < 64 else k != gpAt args i then .error "an argument that is not in its own register" else
  if !(movesOf l).all Move.back then .error "a callee that never returns" else
  if !(movesOf l).all noAsk then .error "unknown code or a callee that may change anything" else
  let wr := stores l
  .ok ⟨name, args, globs, loads l || !wr, wr, l⟩

def Shape.lens (s : Shape) : List Lens :=
  (s.args.zipIdx.filterMap fun (a, i) => if a.size > 0 then (lenOf a).map fun t => ⟨.arg (gpAt s.args i), toGp s.args t⟩ else none) ++ s.globs.zipIdx.map fun (n, m) => ⟨.glob m, .lit n⟩

def Shape.mixed (s : Shape) : Bool := s.args.any (·.fl)

def Shape.words (s : Shape) : List Width := ((s.l.o.u.sig.args.zip s.args).filter (!·.2.fl)).map (·.1)

def Shape.contract (s : Shape) : Need.Contract := ofLens s.name s.words s.rd s.wr s.lens

structure Tie where
  g : Nat
  name : String
  own : Bool
  globs : List Nat := []
  depth : Nat := 0
  sure : List Nat := []
  far : List String := []

def ownTies (ts : List Tie) : List Tie := ts.filter (·.own)

def below (ts : List Tie) : Nat := (ownTies ts).foldl (fun n t => max n t.depth) 0

def gsBind (pre : String) (n : Nat) : String := if n == 0 then "" else s!" ({" ".intercalate ((List.range n).map fun m => s!"{pre}{m}")} : BitVec 64)"

def gsApp (pre : String) (n : Nat) : String := String.join ((List.range n).map fun m => s!" {pre}{m}")

def farSrc (l : List String) : String := ls String.quote l

def farOf (u : A64Run.Fn) (ts : List Tie) : List String :=
  (ts.flatMap fun t => if t.own then t.far else let D := u.dealOf t.g; if D.spans.any A64Safe.Fill.counts then [D.name] else []).eraseDups

def triesSrc (ts : List Tie) : String :=
  let l := ((ownTies ts).map fun t => s!"{t.name}.tries").eraseDups
  if l.isEmpty then "false" else " || ".intercalate l

def triesIn (said : String) : Bool := (said.splitOn "(hx : ExclEnds s)").length > 1

def tieSrc (hx : String) (t : Tie) : String :=
  let s := s!"(A64Safe.Pass.own_obeys ({t.name}.gets img (callee {t.g}){gsApp s!"q{t.g}_" t.globs.length} k{t.g}) {t.name}.made hp hM (by decide) (by decide) ({t.name}.aligned k{t.g}) (A64Safe.Pass.keeps_all (by kernel_rfl)) hT {hx} " ++
    (if t.globs.isEmpty then "(A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl)))" else s!"(A64Safe.Pass.some_globs (B := {ls (fun (n, m) => s!"(q{t.g}_{m}, {n})") t.globs.zipIdx}) (by kernel_rfl) c{t.g}) (A64Safe.Pass.quiet_of (by kernel_rfl)))")
  match t.sure.getLast? with
  | some k => s!"({t.name}.sworn{k} k{t.g} {s})"
  | none => s

def vouchSrc (u : A64Run.Fn) (t : Tie) : String :=
  if t.own then match t.sure.getLast? with
    | some k => s!"(({t.name}.vouched{k} k{t.g}).mono (by kernel_rfl))"
    | none => ".quiet (by kernel_rfl)"
  else if (u.dealOf t.g).spans.any A64Safe.Fill.counts then ".told (by kernel_rfl)" else ".quiet (by kernel_rfl)"

def obeySrc (hx f : String) (t : Tie) (st : String) : String :=
  if t.own then tieSrc hx t ++ (if t.sure.isEmpty then "" else ".obeys")
  else if st == "" then s!"k{t.g}" else s!"(k{t.g} {st} M : Obeys img (callee {t.g}) {f}.fn.room {st} (shelf noBlocks {f}.fn {st} M []) ({f}.fn.u.dealOf {t.g}))"

def swornSrc (hx : String) (u : A64Run.Fn) (t : Tie) : String :=
  if t.own && !t.sure.isEmpty then s!"{tieSrc hx t}.mono (by kernel_rfl)" else s!"⟨{if t.own then tieSrc hx t else s!"k{t.g}"}, {vouchSrc u t}⟩"

def Shape.dealSrc (s : Shape) (D : Deal) (ts : List Tie) : String :=
  let f := s.name
  let u := s.l.o.u
  let ng := s.globs.length
  let gs := ls (fun m => s!"g{m}") (List.range ng)
  let lens := s.lens.map fun l => s!"⟨{baseSrc l.base}, {tmSrc l.len}⟩"
  let ties := String.join (ts.map fun t => if t.own then s!"{t.name}.linked img (callee {t.g}) ∧ " else s!"(∀ t M, Obeys img (callee {t.g}) {f}.fn.room t (shelf noBlocks {f}.fn t M []) ({f}.fn.u.dealOf {t.g})) ∧ ")
  let condS := if s.contract.cond == .tt then "" else " " ++ cdSrc s.contract.cond
  s!"def {f}.contract : A64Safe.Need.Contract := A64Safe.Pass.ofLens \"{f}\" {ls wS s.words} {s.rd} {s.wr} [{", ".intercalate lens}]{condS}\n\n" ++
  s!"def {f}.deal : A64Run.Deal := {D.record}\n\n" ++
  s!"theorem {f}.made : A64Safe.Pass.Made {f}.contract {wS u.sig.ret} {f}.deal := (A64Safe.Pass.made_of (D := \{ {f}.deal with keeps := [] }) (by kernel_rfl)).keeping {ls toString D.keeps}\n\n" ++
  s!"def {f}.linked (img : Mem) (entry : BitVec 64){gsBind "g" ng} : Prop :=\n  ∃ callee data : Nat → BitVec 64, entry.toNat % 4 = 0 ∧ Placed img entry {f}.fn.u.code callee data ∧ A64Run.Holds img {f}.fn.u.data data ∧\n    GMapOk {f}.fn {gs} data ∧ {ties}True\n\n" ++
  s!"theorem {f}.aligned \{img : Mem} \{entry : BitVec 64}{(gsBind "g" ng).replace "(" "{" |>.replace ")" "}"} : {f}.linked img entry{gsApp "g" ng} → entry.toNat % 4 = 0 := fun ⟨_, _, h, _⟩ => h\n\n"

def isHapTok (tok : List Char) : Bool :=
  match tok with
  | 'h' :: 'a' :: 'p' :: rest =>
    let d1 := rest.takeWhile Char.isDigit
    match rest.drop d1.length with
    | '_' :: more =>
      let d2 := more.takeWhile Char.isDigit
      !d1.isEmpty && !d2.isEmpty && d2.length == more.length
    | _ => false
  | _ => false

def usesHap (s : String) : Bool := Id.run do
  let mut cur : List Char := []
  for c in s.toList do
    if c.isAlphanum || c == '_' then
      cur := c :: cur
    else if !cur.isEmpty then
      if isHapTok cur.reverse then return true
      cur := []
  return !cur.isEmpty && isHapTok cur.reverse

def vcBodyOf (f : String) (said : String) (k : String) : Option (String × String × String) := do
  let (_, rest) ← match said.splitOn s!"theorem {f}.vc{k} " with | [_, r] => some ("", r) | _ => none
  let (hdr, body0) ← match rest.splitOn " := by\n" with | h :: t => some (h, " := by\n".intercalate t) | _ => none
  let body := (body0.splitOn "\n\n").headD ""
  if usesHap body then none
  let (binds, goal) ← match hdr.splitOn " :\n  " with | [b, g] => some (b, g) | _ => none
  let hTy ← match binds.splitOn " (h : " with
    | [_, hRest] => if hRest.endsWith ")" then some (hRest.dropEnd 1).toString else none
    | _ => none
  return (hTy, goal, body)

def staysFreeOf (f : String) (said : String) : Option String := do
  let (_, rest) ← match said.splitOn s!"theorem {f}.stays " with | [_, r] => some ("", r) | _ => none
  let (hdr, body0) ← match rest.splitOn " := by\n" with | h :: t => some (h, " := by\n".intercalate t) | _ => none
  if (hdr.splitOn " (hap").length == 1 then none
  let body := (body0.splitOn "\n\n").headD ""
  let parts := body.splitOn "\n  · "
  if parts.length < 2 then none
  let arms := parts.drop 1
  let mut out := "(by\n    intro h as hi\n    unfold " ++ f ++ ".inv at hi\n    split at hi\n"
  for arm in arms.dropLast do
    let lines := arm.splitOn "\n"
    let first := (lines.headD "").trimAscii.toString
    let rename := if first.startsWith "rename_i " then first else ""
    let callLine := if rename == "" then first else ((lines.getD 1 "").trimAscii.toString)
    let k ← match callLine.splitOn s!"kernel_exact {f}.vc" with
      | [_, r] => some ((r.splitOn " ").headD "")
      | _ => none
    let (hTy, goal, vcBody) ← vcBodyOf f said k
    let ind := "\n".intercalate ((vcBody.splitOn "\n").map fun l => "        " ++ l.trimAsciiStart.toString)
    out := out ++ "    · " ++ (if rename == "" then "" else rename ++ "\n      ") ++
      s!"exact (show {goal} from by\n        have h : {hTy} := hi\n{ind})\n"
  return out ++ "    · exact hi.elim)"

def Shape.getsSrc (s : Shape) (said : String) (ts : List Tie) (thmName : String := "settled") : String := Id.run do
  let f := s.name
  let u := s.l.o.u
  let xs := s.args.zipIdx.filter fun (a, _) => a.size > 0
  let ng := s.globs.length
  let bufs := (xs.map fun (a, j) => s!"(a{j}, {lenTx a})") ++ s.globs.zipIdx.map fun (n, m) => s!"(g{m}, {n})"
  let gs := ls (fun m => s!"g{m}") (List.range ng)
  let as := String.join (s.args.zipIdx.map fun (_, j) => s!" a{j}")
  let gas := gsApp "g" ng
  let rooms := (xs.map fun (_, j) => s!"hb{j}") ++ (List.range ng).map fun m => s!"hbg{m}"
  let argRooms := (List.range xs.length).map fun i => s!"hb{i}"
  let rooms := argRooms ++ rooms.drop xs.length
  let bufT := s!"[{", ".intercalate bufs}]"
  let mem (k : Nat) : String := String.join (List.replicate k "(List.mem_cons_of_mem _ ") ++ "List.mem_cons_self" ++ String.join (List.replicate k ")")
  let deep := if ts.isEmpty then s!"{u.sig.depth}" else s!"({u.sig.depth} + {below ts})"
  let own := triesIn said
  let many := (said.splitOn s!"∃ ans, Heard {f}.fn.u base s ans ∧ A64Safe.Safe").length > 1
  let mut out := s!"def {f}.tries : Bool := {if own then "true" else triesSrc ts}\n\ntheorem {f}.gets (img : Mem) (entry : BitVec 64){gsBind "g" ng} (hk : {f}.linked img entry{gas}) :\n    A64Safe.Pass.Gets img entry {deep} {f}.contract {wS u.sig.ret} {ls toString u.sig.keep} {gs} {f}.tries := by\n"
  out := out ++ s!"  obtain ⟨callee, data, _, hl, hd, hgmap, {String.join (ts.map fun t => s!"k{t.g}, ")}_⟩ := hk\n"
  out := out ++ s!"  intro t as0 ps zs M hT hx hp hw0 ha hM hH\n"
  for (a, j) in s.args.zipIdx do
    let k := gpAt s.args j
    out := out ++ if a.fl then s!"  obtain ⟨a{j}, hf{j}⟩ : ∃ v : BitVec 64, ArgAt t {u.sig.locs.getD j j} (.x v) := ⟨_, rfl⟩\n"
      else s!"  obtain ⟨a{j}, as{k + 1}, rfl, hw{k + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{k}\n"
  out := out ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{s.words.length}\n"
  out := out ++ s!"  have hB : A64Safe.Covers {bufT} M := by kernel_exact A64Safe.Pass.lens_covers hH rfl rfl\n"
  out := out ++ s!"  have hr : ∀ b, b ∈ ({bufT} : A64Safe.Bufs) → b.1.toNat + b.2 < 2 ^ 64 := by kernel_exact A64Safe.Pass.lens_room hH rfl rfl\n"
  let tops := (xs.map fun (a, j) => s!"a{j}.toNat + {lenTx a} < 2 ^ 64") ++ s.globs.zipIdx.map fun (n, m) => s!"g{m}.toNat + {n} < 2 ^ 64"
  for (h, k) in rooms.zipIdx do out := out ++ s!"  have {h} : {tops.getD k "True"} := hr _ {mem k}\n"
  let hg := if ng == 0 then "" else " hgmap"
  let at_ := if s.mixed then s!"(A64Safe.Pass.args_mix ha ⟨{String.join (s.args.zipIdx.map fun (a, j) => if a.fl then s!".inr hf{j}, " else ".inl rfl, ")}trivial⟩)" else "(A64Safe.Pass.args_at rfl ha)"
  let us := ls id (s.args.zipIdx.map fun (a, j) => s!"{wS a.wd} a{j}")
  let nh := s.args.length + ng
  let init := String.join (List.replicate nh "⟨rfl, ") ++ "True.intro" ++ String.join (List.replicate nh "⟩")
  let rs := String.join (rooms.map (" " ++ ·))
  let inv := if (said.splitOn s!"theorem {f}.starts ").length > 1 then s!"({f}.starts{as}{gas}{rs})" else s!"(show {f}.inv{as}{gas} 0 _ from {init})"
  let staysArg := (staysFreeOf f said).getD s!"({f}.stays{as}{gas}{rs})"
  if ts.isEmpty && !many then
    let keep := if s.wr then s!"(I := {f}.inv{as}{gas}) (.inr ⟨rfl, by kernel_rfl, {staysArg}, {inv}⟩)" else "(I := fun _ _ => True) (.inl (by kernel_rfl))"
    let told := ((((said.splitOn s!"theorem {f}.{thmName} ").getD 1 "").splitOn " := by\n").headD "").splitOn s!"∃ ans, Heard {f}.fn.u base s ans ∧ "
    let hs := if told.length == 2 then "obtain ⟨_, _, hs⟩" else "have hs"
    out := out ++ s!"  {hs} := {f}.{thmName} img entry callee data hl hd t hp{as}{gas} {at_}{rs}{hg} M hM hB\n"
    out := out ++ s!"  kernel_exact A64Safe.Pass.gets_lens (bs' := {f}.blocks) hH rfl rfl hp hM hs.1 (by kernel_rfl) (by kernel_rfl) rfl {keep}\n\n#print axioms {f}.gets\n\n"
  else
    let hi := ((said.splitOn "  have hi : ").getD 1 "").splitOn "\n" |>.headD ""
    let keep := if s.wr then "(.inr ⟨rfl, by kernel_rfl⟩)" else "(.inl (by kernel_rfl))"
    out := out ++ if ts.isEmpty then s!"  have hs : Strange img entry callee {f}.fn M t := A64Safe.no_calls (by kernel_rfl)\n" else s!"  have hs : Strange img entry callee {f}.fn M t := A64Safe.Pass.strange_of (l := {ls (fun t => toString t.g) ts}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (ts.map fun x => obeySrc "(hx.less (by kernel_rfl))" f x "t" ++ ", ")}trivial⟩\n"
    out := out ++ s!"  have hi : {hi}\n"
    let ck := if ng == 0 then s!"(ocheck_ok {f}.checked).2.2" else s!"{f}.checked"
    let fit := if ts.isEmpty then "hp hM" else "(A64Safe.Pass.pre_less hp (by decide)) (A64Safe.Pass.lends_less hM (by decide))"
    out := out ++ s!"  kernel_exact {if own then "A64Safe.Excl.gets_tried" else if s.mixed then s!"A64Safe.Pass.gets_mixed (us := {us})" else "A64Safe.Pass.gets_nest"} (I := {f}.inv{as}{gas}) {if own then "(hx rfl) " else ""}hH rfl rfl {fit} {f}.certified (by kernel_rfl) rfl hi {ck} (by kernel_rfl)\n    hl hd hgmap rfl {at_} hs rfl {staysArg} {inv} {keep} (by kernel_rfl)\n\n#print axioms {f}.gets\n\n"
  return out

def casesProof (k : Nat) (pad : String := "    ") (idx : Nat := 0) : List (Nat × Nat × Nat) → String
  | [] => s!"{pad}omega\n"
  | [(lo, hi, _)] =>
    s!"{pad}simp [show {lo} ≤ a{k}.toNat by omega, show a{k}.toNat ≤ {hi} by omega]\n"
  | (lo, hi, _) :: t =>
    s!"{pad}by_cases h{idx} : a{k}.toNat ≤ {hi}\n" ++
    s!"{pad}· simp [h{idx}, show {lo} ≤ a{k}.toNat by omega]\n" ++
    s!"{pad}· simp [h{idx}]\n" ++
    casesProof k (pad ++ "  ") (idx + 1) t

def rangedSrc (r : Req) (l : OLifted) : Option (Deal × String × List String) := do
  let u := l.o.u
  let hasPtrCall := !u.outs.isEmpty || u.code.any fun c => match c with | .word w => byReg w | _ => false
  if stores l || hasPtrCall || u.sig.fret then failure
  if !r.globs.isEmpty || !r.tabs.isEmpty || !r.words.isEmpty || !r.callees.isEmpty || !r.strangers.isEmpty then failure
  if r.args.length > 8 || r.args.any (fun a => a.fl || a.text || !a.fields.isEmpty || a.live) then failure
  if r.args.zipIdx.any (fun (_, i) => u.sig.locs.getD i i != i) then failure
  let nCases := (r.forms.filter fun p => match p.2 with | .cases .. => true | _ => false).length
  if nCases > 1 || r.forms.isEmpty then failure
  let okForms := r.forms.all fun (i, fm) => match fm with
    | .cases k _ => (r.args[i]?.map (·.size)).getD 0 > 0 && (r.args[k]?.map (fun a => a.size == 0 && a.wd == .w && !a.fl)).getD false
    | .upto k => (r.args[i]?.map (·.size)).getD 0 == 1 && (r.args[k]?.map (fun a => a.size == 0 && a.wd == .x && !a.fl)).getD false
    | .null _ => false
  if !okForms then failure
  let okPtrs := r.args.zipIdx.all fun (a, i) =>
    if a.size == 0 then true
    else if (r.forms.lookup i).isSome then true
    else match a.cnt with
      | .lit _ => true
      | .arg j => (r.args[j]?.map (fun b => b.size == 0 && !b.fl)).getD false
      | .none => false
  if !okPtrs then failure
  let (rows, regFull) := RegionRow.regions r.line
  let f := r.name
  if !rows.any (fun s => (s.splitOn s!"\twhole\topen\t{f}.settled\t").length == 2) || regFull == "" then failure
  let body := match regFull.splitOn "open A64 A64Run\n\n" with
    | _ :: rest => "open A64 A64Run\n\n".intercalate rest
    | [] => regFull
  let ws := u.sig.args
  let lens := rangedLens r.args r.forms
  let cond := condOf r.args r.forms
  let c : Need.Contract := ofLens f ws true false lens cond
  let D ← dealOf c u.sig.ret
  let lensTx := lens.map fun ln => s!"⟨{baseSrc ln.base}, {tmSrc ln.len}⟩"
  let condTx := if cond == .tt then "" else " " ++ cdSrc cond
  let hasUpto := r.forms.any fun p => match p.2 with | .upto _ => true | _ => false
  let ptrs := r.args.zipIdx.filter fun (a, _) => a.size > 0
  let as := String.join (r.args.zipIdx.map fun (_, j) => s!" a{j}")
  let mem (k : Nat) : String := String.join (List.replicate k "(List.mem_cons_of_mem _ ") ++ "List.mem_cons_self" ++ String.join (List.replicate k ")")
  let mut out := body ++
    s!"def {f}.contract : A64Safe.Need.Contract := A64Safe.Pass.ofLens \"{f}\" {ls wS ws} true false [{", ".intercalate lensTx}]{condTx}\n\n" ++
    s!"def {f}.deal : A64Run.Deal := {D.record}\n\n" ++
    s!"theorem {f}.made : A64Safe.Pass.Made {f}.contract {wS u.sig.ret} {f}.deal := (A64Safe.Pass.made_of (D := \{ {f}.deal with keeps := [] }) (by kernel_rfl)).keeping {ls toString D.keeps}\n\n" ++
    s!"def {f}.linked (img : Mem) (entry : BitVec 64) : Prop :=\n  ∃ callee data : Nat → BitVec 64, entry.toNat % 4 = 0 ∧ Placed img entry {f}.fn.u.code callee data ∧ A64Run.Holds img {f}.fn.u.data data ∧\n    GMapOk {f}.fn [] data ∧ True\n\n" ++
    s!"theorem {f}.aligned \{img : Mem} \{entry : BitVec 64} : {f}.linked img entry → entry.toNat % 4 = 0 := fun ⟨_, _, h, _⟩ => h\n\n" ++
    s!"def {f}.tries : Bool := false\n\ntheorem {f}.gets (img : Mem) (entry : BitVec 64) (hk : {f}.linked img entry) :\n    A64Safe.Pass.Gets img entry {u.sig.depth} {f}.contract {wS u.sig.ret} {ls toString u.sig.keep} [] {f}.tries := by\n" ++
    s!"  obtain ⟨callee, data, _, hl, hd, _, _⟩ := hk\n" ++
    s!"  intro t as0 ps zs M _ _ hp hw0 ha hM hH\n"
  for (a, j) in r.args.zipIdx do
    out := out ++ s!"  obtain ⟨a{j}, as{j + 1}, rfl, hw{j + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{j}\n"
  out := out ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{ws.length}\n"
  let us := ls id (r.args.zipIdx.map fun (a, j) => s!"{wS a.wd} a{j}")
  out := out ++ s!"  have hB : A64Safe.Covers (A64Safe.Pass.bufsOf {us} [] [{", ".intercalate lensTx}]) M := by kernel_exact A64Safe.Pass.lens_covers hH rfl rfl\n"
  out := out ++ s!"  have hr : ∀ b, b ∈ A64Safe.Pass.bufsOf {us} [] [{", ".intercalate lensTx}] → b.1.toNat + b.2 < 2 ^ 64 := by kernel_exact A64Safe.Pass.lens_room hH rfl rfl\n"
  if hasUpto then
    out := out ++ s!"  have hcond := A64Safe.Pass.cond_plain hH rfl\n"
    out := out ++ s!"  dsimp [A64Safe.Pass.plainC, A64Safe.Need.Cd.P, A64Safe.Need.Tm.val, A64Safe.Need.nthV, A64Safe.Need.natV, A64Safe.Need.wordV] at hcond\n"
  out := out ++ s!"  dsimp [A64Safe.Pass.bufsOf, List.map, A64Safe.Pass.Lens.at_] at hB hr\n"
  let mut rooms := ""
  for (a, j) in ptrs do
    match r.forms.lookup j with
    | some (.cases k l) =>
      let tm := tmSrc (casesTm a.size (gpAt r.args k) l)
      out := out ++ s!"  have hc{j} : A64Safe.Need.Tm.val (A64Safe.Pass.plainC {us} []) {tm} = {f}.bytes{j} a{k} := by\n    dsimp [A64Safe.Pass.plainC, A64Safe.Need.Tm.val, A64Safe.Need.nthV, A64Safe.Need.natV, A64Safe.Need.wordV, A64Safe.Need.Rel1.P]\n    unfold {f}.bytes{j}\n    have := a{k}.isLt\n{casesProof k "    " 0 l}"
      out := out ++ s!"  rw [hc{j}] at hB hr\n"
    | _ => pure ()
  out := out ++ s!"  dsimp [A64Safe.Pass.plainC, A64Safe.Need.Tm.val, A64Safe.Need.nthV, A64Safe.Need.natV, A64Safe.Need.wordV, A64Safe.Need.Rel1.P] at hB hr\n"
  for (a, j) in ptrs do
    match r.forms.lookup j with
    | some (.upto k) =>
      out := out ++ s!"  have hu{j} : a{j}.toNat ≤ a{k}.toNat := by omega\n"
      out := out ++ s!"  have hv{j} : a{k}.toNat - a{j}.toNat < 2 ^ 63 := by omega\n"
      rooms := rooms ++ s!" hu{j} hv{j}"
    | some (.cases k _) =>
      let idx := (ptrs.map (·.2)).idxOf j
      out := out ++ s!"  have hb{j} : a{j}.toNat + {f}.bytes{j} a{k} < 2 ^ 64 := hr _ {mem idx}\n"
      rooms := rooms ++ s!" hb{j}"
    | _ =>
      let idx := (ptrs.map (·.2)).idxOf j
      let lenS := match a.cnt with | .lit n => toString (a.size * n) | .arg k => s!"{a.size} * a{k}.toNat" | .none => "0"
      out := out ++ s!"  have hb{j} : a{j}.toNat + {lenS} < 2 ^ 64 := by have := hr _ {mem idx}; omega\n"
      rooms := rooms ++ s!" hb{j}"
  let hasOneMul := ptrs.any fun (a, i) => (r.forms.lookup i).isNone && a.size == 1 && match a.cnt with | .arg _ => true | _ => false
  let covArg := if hasOneMul then "(by simpa only [Nat.one_mul] using hB)" else "hB"
  let hsBind := if !dry l.blocks then "obtain ⟨_, _, hs⟩" else "have hs"
  out := out ++ s!"  {hsBind} := {f}.settled img entry callee data hl hd t hp{as} (A64Safe.Pass.args_at rfl ha){rooms} M hM {covArg}\n"
  out := out ++ s!"  kernel_exact A64Safe.Pass.gets_lens (bs' := {f}.blocks) hH rfl rfl hp hM hs (by kernel_rfl) (by kernel_rfl) rfl (I := fun _ _ => True) (.inl (by kernel_rfl))\n\n#print axioms {f}.gets\n\n"
  return (D, out, if hasUpto then ["len:ptrdiff"] else [])

def ownSrc (f : String) (u : A64Run.Fn) (ts : List Tie) (byPtr : Bool) (said : String) : Option String :=
  let depth := u.sig.depth
  let far := farSrc (farOf u ts)
  match said.splitOn s!"theorem {f}.settled " with
  | [_, rest] => match rest.splitOn " :\n    " with
    | binds :: more =>
      let ty := ((" :\n    ".intercalate more).splitOn " := by\n").headD ""
      let deep := s!"({depth} + {below ts})"
      let mark := s!" (hs : Strange img base callee {f}.fn M s)"
      if (binds.splitOn mark).length != 2 || (binds.splitOn s!"(hp : Pre img base {depth} s)").length != 2 || (binds.splitOn s!"(hM : Lends img {depth} s M)").length != 2 then none else
      let links := String.join (ts.map fun t => if t.own then
        s!"{gsBind s!"q{t.g}_" t.globs.length} (k{t.g} : {t.name}.linked img (callee {t.g}){gsApp s!"q{t.g}_" t.globs.length})" ++
          (if t.globs.isEmpty then "" else s!" (c{t.g} : A64Safe.Covers {ls (fun (n, m) => s!"(q{t.g}_{m}, {n})") t.globs.zipIdx} M)")
        else s!" (k{t.g} : Obeys img (callee {t.g}) {f}.fn.room s (shelf noBlocks {f}.fn s M []) ({f}.fn.u.dealOf {t.g}))")
      let ptr := if byPtr then s!" (kp : ∀ (pc : Nat) w i rn, {f}.fn.u.code[pc]? = some (.word w) → decode w = some i → outReg {f}.fn.u pc i = some rn →\n      Returns1 img (pcOf base pc) {f}.fn.room s (shelf noBlocks {f}.fn s M []) ({f}.fn.u.dealOf (regBase + pc)))" else ""
      let names := (All.namesOf binds).replace " hp" " (A64Safe.Pass.pre_less hp (by decide))" |>.replace " hM" " (A64Safe.Pass.lends_less hM (by decide))"
      let binds' := ((binds.replace mark (links ++ ptr)).replace s!"(hp : Pre img base {depth} s)" s!"(hT : A64Safe.Pass.Bare s){if triesIn binds then "" else s!" (hy : A64Safe.Pass.Tries ({triesSrc ts}) s)"} (hp : Pre img base {deep} s)").replace s!"(hM : Lends img {depth} s M)" s!"(hM : Lends img {deep} s M)"
      let gs := ls (fun t => toString t.g) ts
      let each := s!"⟨{String.join (ts.map fun x => swornSrc (if triesIn binds then "(fun _ => hx)" else "(hy.less (by kernel_rfl))") u x ++ ", ")}trivial⟩"
      let st := if byPtr then s!"A64Safe.Pass.strange_on (l := {gs}) (by kernel_rfl) (by kernel_rfl) (A64Safe.Fill.all_obey hw) kp" else s!"A64Safe.Pass.strange_of (l := {gs}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (A64Safe.Fill.all_obey hw)"
      some <| s!"theorem {f}.own {binds'} :\n    ({ty}) ∧ A64Safe.Fill.Backed img {far} callee {f}.fn.u := by\n" ++
        s!"  have hw : A64Safe.Pass.Each (fun g => A64Safe.Fill.Sworn img {far} (callee g) {f}.fn.room s (shelf noBlocks {f}.fn s M []) ({f}.fn.u.dealOf g)) {gs} :=\n    {each}\n" ++
        s!"  have hs : Strange img base callee {f}.fn M s := {st}\n  exact ⟨{f}.settled{names}, A64Safe.Fill.backed (by kernel_rfl) hw⟩\n\n#print axioms {f}.own\n\n"
    | _ => none
  | _ => none

def special (s : String) : Bool := s.startsWith "B:" || s.startsWith "c" || s.startsWith "e"

def formOf (s : String) : Option (String × Option OutRow.Arg × Option ArgForm) :=
  if s.startsWith "B:" then
    match s.splitOn ":" with
    | [_, m, c, names, null] => do
      let m ← m.toNat?
      let c ← c.toNat?
      let (z, cnt) ← if names == "-" then (if m == 0 then some (1, Count.lit c) else none) else
        if c == 0 && m != 0 then names.toNat?.map fun k => (m, Count.arg k) else none
      match null with
        | "0" => some ("x", some { wd := .x, size := z, cnt := cnt }, none)
        | "1" | "2" => some ("x", some { wd := .x, size := z }, some (.null cnt))
        | _ => none
    | _ => none
  else if special s then match RegionRow.spanOf s with
    | some (z, .upto k) => some ("x", some { wd := .x, size := z }, some (.upto k))
    | some (z, .cases k l) => some ("x", some { wd := .x, size := z }, some (.cases k l))
    | _ => none
  else some (s, none, none)

def formed (l : String) : Option Req :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "fn" :: name :: ret :: argc :: rest =>
    let n := (argc.toNat?).getD 0
    if !(rest.take n).any special then OutRow.reqOf l else
    if rest.any fun s => s.startsWith "~" || ["!malloc", "!calloc", "!free"].contains s then none else do
      let ts ← (rest.take n).mapM formOf
      let r ← OutRow.reqOf (" ".intercalate ("fn" :: name :: ret :: argc :: ts.map (·.1) ++ rest.drop n))
      let forms := ts.zipIdx.filterMap fun ((_, _, f), i) => f.map (i, ·)
      if forms.isEmpty then none else
        some { r with args := r.args.zipIdx.map (fun (a, i) => ((ts[i]?).bind (·.2.1)).getD a), forms := forms, line := l }
  | _ => none

def onlyNull (r : Req) : Option (Nat × Count) := match r.forms with
  | [(j, .null c)] => some (j, c)
  | _ => none

def filledIn (r : Req) : Req := match onlyNull r with
  | some (j, c) => { r with args := r.args.zipIdx.map (fun (a, i) => if i == j then { a with cnt := c } else a), forms := [] }
  | none => r

def cutOnce (s a : String) : Option (String × String) := match s.splitOn a with
  | [x, y] => some (x, y)
  | _ => none

def regOf (a : OutRow.Arg) (i : Nat) : Option RegionRow.Reg := match a.cnt with
  | .none => none
  | .lit n => some ⟨i, a.size, .lit n⟩
  | .arg k => some ⟨i, a.size, .times k⟩

def matchWholeAsk (f givenStr useStr mineStr : String) : Option (String × String × String) :=
  let forms : List (String × String × String) :=
    [("All", "", ""), ("All", "_or", ""), ("Ends", "", s!" ({f}.ended{givenStr})"), ("Ends", "_or", s!" ({f}.ended{givenStr})")]
  forms.find? fun (kind, orS, tail) =>
    useStr == s!"A64Safe.{kind}.whole_ask{orS} {f}.certified (by kernel_rfl) rfl hi " &&
    mineStr == s!"{f}.outside{givenStr} k){tail}"

def matchWholePlain (f givenStr useStr mineStr : String) : Option (String × String × String) :=
  let forms : List (String × String × String) :=
    [("All", "", ""), ("All", "_or", ""), ("Ends", "", s!" ({f}.ended{givenStr})"), ("Ends", "_or", s!" ({f}.ended{givenStr})")]
  forms.find? fun (kind, orS, tail) =>
    useStr == s!"A64Safe.{kind}.whole_plain{orS} {f}.certified (by kernel_rfl) rfl hi " &&
    mineStr == s!"{f}.outside{givenStr} k){tail}"

def nullText (r : Req) (l : OLifted) (lean : String) : Option String := do
  let (j, c) ← onlyNull r
  let f := r.name
  let u := l.o.u
  let full := (filledIn r).args
  if !r.globs.isEmpty || !r.tabs.isEmpty || !r.words.isEmpty || full.any (fun a => a.text || !a.fields.isEmpty || a.live) then none else
  let ptrs := full.zipIdx.filter fun (a, _) => a.size > 0
  let at_ := (ptrs.map (·.2)).idxOf j
  let others := ptrs.filter fun (_, i) => i != j
  let regs ← others.mapM fun (a, i) => regOf a i
  let len := lenTx { (full.getD j default) with cnt := c }
  let some_ := s!"(if a{j} = 0#64 then 0 else {len})"
  let (first, rest) ← cutOnce lean s!"theorem {f}.settled "
  let (said, _) ← cutOnce rest s!"\n\n#print axioms {f}.settled"
  let (top, body) ← cutOnce said " := by\n"
  let (binds, ty) ← cutOnce top " :\n    "
  let as := String.join (full.zipIdx.map fun (_, i) => s!" a{i}")
  let rooms := String.join ((List.range ptrs.length).map fun i => s!" hb{i}")
  let givenAsk := s!" img base callee data hl hd s hp{as} ha{rooms} M hM hB hs"
  let givenPlain := s!" img base callee data hl hd s hp{as} ha{rooms} M hM hB"
  let (hi, how) ← cutOnce body "\n  exact "
  let (use, mine) ← cutOnce how "(fun k => "
  let (kind, orS, endedTail, isAsk) ←
    if All.namesOf binds == givenAsk then
      (matchWholeAsk f givenAsk use mine).map fun (k, o, t) => (k, o, t, true)
    else if All.namesOf binds == givenPlain then
      (matchWholePlain f givenPlain use mine).map fun (k, o, t) => (k, o, t, false)
    else none
  if !isAsk && l.o.free then none else
  let (b0, b1) ← cutOnce binds s!"(hb{at_} : a{j}.toNat + {len} < 2 ^ 64)"
  let (b1, b2) ← cutOnce b1 s!"(a{j}, {len})"
  let x : RegionRow.Words := ⟨f, ⟨{ r with args := full.map fun a => { a with size := 0, cnt := .none } }, regs, []⟩, l, u.sig.args⟩
  let q0 ← (RegionRow.piecesOf x.w x.ws).head?
  let q : RegionRow.Piece := { q0 with pick := some (j, 0, 0, 0), rs := q0.rs.zipIdx.map fun (g, i) => if i == j then (0, 0) else g }
  let (z, p, c) ← RegionRow.seek l x.ws l.blocks false q
  let q := { q with z := z }
  let hs := if isAsk then s!" (hs : Strange img base callee {f}.fn M s)" else ""
  let hsArg := if isAsk then " hs" else ""
  let vacRet := if isAsk then s!"∃ ans, Heard {f}.fn.u base s ans ∧ A64Safe.Fine {f}.fn {f}.blocks s {x.vals} M k ans" else s!"A64Safe.Fine {f}.fn {f}.blocks s {x.vals} M k []"
  let fineProof := if isAsk then
    s!"  kernel_exact A64Safe.fine_ask {f}.checked (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (A64Safe.Region.stays_of (args := {x.vals}) {f}.lends0 {x.evens z} rfl {x.lens}) (A64Safe.Region.starts {f}.lends0 rfl {RegionRow.Words.meets}) hB hs k\n\n"
  else
    s!"  kernel_exact A64Safe.fine_plain {f}.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (A64Safe.Region.stays_of (args := {x.vals}) {f}.lends0 {x.evens z} rfl {x.lens}) (A64Safe.Region.starts {f}.lends0 rfl {RegionRow.Words.meets}) hB k\n\n"
  let given := if isAsk then givenAsk else givenPlain
  let left := ls (fun (a, i) => s!"(a{i}, {lenTx a})") others
  let app := String.join (others.map fun _ => " (by omega)")
  some <| first ++ s!"theorem {f}.filled {said}\n\n#print axioms {f}.filled\n\n" ++ x.certS 0 q s!"{f}.blocks" p c ++
    s!"theorem {f}.vacant{x.openB}{x.pickB q}{x.roomB none}{x.shutB none}{hs} (k : Nat) :\n    {vacRet} := by\n{x.entry q}" ++
    fineProof ++
    s!"theorem {f}.settled {b0}(hb{at_} : a{j}.toNat + {some_} < 2 ^ 64){b1}(a{j}, {some_}){b2} :\n    {ty} := by\n" ++
    s!"  by_cases hz : a{j} = 0#64\n  · have hc : 0 ≤ a{j}.toNat ∧ a{j}.toNat ≤ 0 := by rw [hz]; decide\n  {hi}\n" ++
    s!"    have hv : A64Safe.Covers ({left} : A64Safe.Bufs) M := fun b hb => hB b (List.mem_of_mem_eraseIdx (i := {at_}) hb)\n" ++
    s!"    exact A64Safe.{kind}.whole_{if isAsk then "ask" else "plain"}{orS} {f}.certified (by kernel_rfl) rfl hi (fun k => {f}.vacant img base callee data hl hd s hp{as} ha hc{app} M hM (by simpa only [Nat.one_mul] using hv){hsArg} k){endedTail}\n" ++
    s!"  · rw [if_neg hz] at hb{at_} hB\n    exact {f}.filled{given}\n\n#print axioms {f}.settled\n\n"


end A64Safe.Pass

import A64Safe.OutRow
import A64Safe.OutAllFind
import A64Safe.PassNest
import A64Safe.OutSure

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
  | .mul a b => s!"(.mul {tmSrc a} {tmSrc b})"
  | _ => "(.lit 0)"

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

def shapeOf (name : String) (args : List OutRow.Arg) (globs : List Nat) (l : OLifted) : Except String Shape :=
  let u := l.o.u
  if u.sig.fret then .error "a result in a floating point register" else
  if args.any (·.fl) then .error "an argument in a floating point register" else
  if args.any (·.text) then .error "a text without a length" else
  if args.any fun a => !a.fields.isEmpty then .error "a pointer that stands in a struct" else
  if args.any fun a => a.size > 0 && (lenOf a).isNone then .error "a pointer without a length" else
  if args.length > 8 then .error "more than eight arguments" else
  if (List.range args.length).any fun i => u.sig.locs.getD i i != i then .error "an argument that is not in its own register" else
  if !(movesOf l).all Move.back then .error "a callee that never returns" else
  if !(movesOf l).all noAsk then .error "unknown code or a callee that may change anything" else
  let wr := stores l
  .ok ⟨name, args, globs, loads l || !wr, wr, l⟩

def Shape.lens (s : Shape) : List Lens :=
  (s.args.zipIdx.filterMap fun (a, i) => if a.size > 0 then (lenOf a).map fun t => ⟨.arg i, t⟩ else none) ++ s.globs.zipIdx.map fun (n, m) => ⟨.glob m, .lit n⟩

def Shape.contract (s : Shape) : Need.Contract := ofLens s.name s.l.o.u.sig.args s.rd s.wr s.lens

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
    (if t.globs.isEmpty then "(A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl)))" else s!"(A64Safe.Pass.some_globs rfl c{t.g}) (A64Safe.Pass.quiet_of (by kernel_rfl)))")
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
  s!"def {f}.contract : A64Safe.Need.Contract := A64Safe.Pass.ofLens \"{f}\" {ls wS u.sig.args} {s.rd} {s.wr} [{", ".intercalate lens}]\n\n" ++
  s!"def {f}.deal : A64Run.Deal := {D.record}\n\n" ++
  s!"theorem {f}.made : A64Safe.Pass.Made {f}.contract {wS u.sig.ret} {f}.deal := (A64Safe.Pass.made_of (D := \{ {f}.deal with keeps := [] }) (by kernel_rfl)).keeping {ls toString D.keeps}\n\n" ++
  s!"def {f}.linked (img : Mem) (entry : BitVec 64){gsBind "g" ng} : Prop :=\n  ∃ callee data : Nat → BitVec 64, entry.toNat % 4 = 0 ∧ Placed img entry {f}.fn.u.code callee data ∧ A64Run.Holds img {f}.fn.u.data data ∧\n    GMapOk {f}.fn {gs} data ∧ {ties}True\n\n" ++
  s!"theorem {f}.aligned \{img : Mem} \{entry : BitVec 64}{(gsBind "g" ng).replace "(" "{" |>.replace ")" "}"} : {f}.linked img entry{gsApp "g" ng} → entry.toNat % 4 = 0 := fun ⟨_, _, h, _⟩ => h\n\n"

def Shape.getsSrc (s : Shape) (said : String) (ts : List Tie) : String := Id.run do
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
    out := out ++ s!"  obtain ⟨a{j}, as{j + 1}, rfl, hw{j + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{j}\n"
  out := out ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{s.args.length}\n"
  out := out ++ s!"  have hB : A64Safe.Covers {bufT} M := by kernel_exact A64Safe.Pass.lens_covers hH rfl rfl\n"
  out := out ++ s!"  have hr : ∀ b, b ∈ ({bufT} : A64Safe.Bufs) → b.1.toNat + b.2 < 2 ^ 64 := by kernel_exact A64Safe.Pass.lens_room hH rfl rfl\n"
  let tops := (xs.map fun (a, j) => s!"a{j}.toNat + {lenTx a} < 2 ^ 64") ++ s.globs.zipIdx.map fun (n, m) => s!"g{m}.toNat + {n} < 2 ^ 64"
  for (h, k) in rooms.zipIdx do out := out ++ s!"  have {h} : {tops.getD k "True"} := hr _ {mem k}\n"
  let hg := if ng == 0 then "" else " hgmap"
  let nh := s.args.length + ng
  let init := String.join (List.replicate nh "⟨rfl, ") ++ "True.intro" ++ String.join (List.replicate nh "⟩")
  let rs := String.join (rooms.map (" " ++ ·))
  let inv := if (said.splitOn s!"theorem {f}.starts ").length > 1 then s!"({f}.starts{as}{gas}{rs})" else s!"(show {f}.inv{as}{gas} 0 _ from {init})"
  if ts.isEmpty && !many then
    let keep := if s.wr then s!"(I := {f}.inv{as}{gas}) (.inr ⟨rfl, by kernel_rfl, {f}.stays{as}{gas}{rs}, {inv}⟩)" else "(I := fun _ _ => True) (.inl (by kernel_rfl))"
    let told := ((((said.splitOn s!"theorem {f}.settled ").getD 1 "").splitOn " := by\n").headD "").splitOn s!"∃ ans, Heard {f}.fn.u base s ans ∧ "
    let hs := if told.length == 2 then "obtain ⟨_, _, hs⟩" else "have hs"
    out := out ++ s!"  {hs} := {f}.settled img entry callee data hl hd t hp{as}{gas} (A64Safe.Pass.args_at rfl ha){rs}{hg} M hM hB\n"
    out := out ++ s!"  kernel_exact A64Safe.Pass.gets_lens (bs' := {f}.blocks) hH rfl rfl hp hM hs.1 (by kernel_rfl) (by kernel_rfl) rfl {keep}\n\n#print axioms {f}.gets\n\n"
  else
    let hi := ((said.splitOn "  have hi : ").getD 1 "").splitOn "\n" |>.headD ""
    let keep := if s.wr then "(.inr ⟨rfl, by kernel_rfl⟩)" else "(.inl (by kernel_rfl))"
    out := out ++ if ts.isEmpty then s!"  have hs : Strange img entry callee {f}.fn M t := A64Safe.no_calls (by kernel_rfl)\n" else s!"  have hs : Strange img entry callee {f}.fn M t := A64Safe.Pass.strange_of (l := {ls (fun t => toString t.g) ts}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (ts.map fun x => obeySrc "(hx.less (by kernel_rfl))" f x "t" ++ ", ")}trivial⟩\n"
    out := out ++ s!"  have hi : {hi}\n"
    let ck := if ng == 0 then s!"(ocheck_ok {f}.checked).2.2" else s!"{f}.checked"
    let fit := if ts.isEmpty then "hp hM" else "(A64Safe.Pass.pre_less hp (by decide)) (A64Safe.Pass.lends_less hM (by decide))"
    out := out ++ s!"  kernel_exact {if own then "A64Safe.Excl.gets_tried" else "A64Safe.Pass.gets_nest"} (I := {f}.inv{as}{gas}) {if own then "(hx rfl) " else ""}hH rfl rfl {fit} {f}.certified (by kernel_rfl) rfl hi {ck} (by kernel_rfl)\n    hl hd hgmap rfl (A64Safe.Pass.args_at rfl ha) hs rfl ({f}.stays{as}{gas}{rs}) {inv} {keep} (by kernel_rfl)\n\n#print axioms {f}.gets\n\n"
  return out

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

end A64Safe.Pass

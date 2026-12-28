import IrCode.Extract
import IrCode.Text
set_option autoImplicit false

namespace Ir.Extract

def list {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ", ".intercalate (xs.map f) ++ "]"
def array {α : Type} (f : α → String) (xs : Array α) : String := "#" ++ list f xs.toList
def option {α : Type} (f : α → String) : Option α → String | none => "none" | some x => s!"some {f x}"
def paren (s : String) : String := if s.any (· == ' ') then s!"({s})" else s
def int (z : Int) : String := if z < 0 then s!"({z})" else toString z

def IntW.said : IntW → String | .w8 => ".w8" | .w16 => ".w16" | .w32 => ".w32" | .w64 => ".w64" | .size => ".size"
def FltW.said : FltW → String | .f16 => ".f16" | .bf16 => ".bf16" | .f32 => ".f32" | .f64 => ".f64"

def GArg.said : GArg → String | .ty t => s!".ty {t}" | .num n => s!".num {int n}"

def Key.said : Key → String
  | .int s w => s!".int {s} {IntW.said w}"
  | .float w => s!".float {FltW.said w}"
  | .bool => ".bool"
  | .char => ".char"
  | .str => ".str"
  | .ref w t => s!".ref {w} {t}"
  | .ptr w t => s!".ptr {w} {t}"
  | .array t n => s!".array {t} {n}"
  | .slice t a => s!".slice {t} {paren (option toString a)}"
  | .tuple ts => s!".tuple {list toString ts}"
  | .adt d as => s!".adt {d} {list GArg.said as}"
  | .fn ps r ns => s!".fn {list toString ps} {r} {list toString ns}"
  | .vec t n => s!".vec {t} {n}"
  | .mask w n => s!".mask {w} {n}"

def Shape.said : Shape → String
  | .struct ts => s!"(.struct {list toString ts})"
  | .enum vs => s!"(.enum {list (list toString) vs})"

def Lay.said (l : Lay) : String := s!"⟨{l.size}, {l.align}, {list (list toString) l.offs}⟩"

def Opnd.said : Opnd → Except String String
  | .val v => .ok s!".val {v}"
  | .int z t => .ok s!".int {int z} {paren (option toString t)}"
  | .str s => .ok s!".str {s}"
  | .fn f => .ok s!".fn {f}"
  | .ty t => .ok s!".ty {t}"
  | .float w n => .ok s!".float {FltW.said w} {n}"

def Op.said (o : Op) : Except String String :=
  let short := fun (x : String) => match x.splitOn "." with | [] => x | xs => xs.getLastD ""
  match o with
  | .arith o => .ok s!".arith .{short (reprStr o)}"
  | .total o => .ok s!".total .{short (reprStr o)}"
  | .cast c => .ok s!".cast .{short (reprStr c)}"
  | .flt o => .ok s!".flt .{short (reprStr o)}"
  | .lane .vecSplat => .ok ".lane .vecSplat"
  | .lane .vecBitcast => .ok ".lane .vecBitcast"
  | .lane .vecExtract => .ok ".lane .vecExtract"
  | .panic k => .ok s!".panic .{short (reprStr k)}"
  | .enumMake v => .ok s!".enumMake {v}"
  | .enumGet v f => .ok s!".enumGet {v} {f}"
  | .addrField i => .ok s!".addrField {i}"
  | .addrEnumField v f => .ok s!".addrEnumField {v} {f}"
  | .fnMake f => .ok s!".fnMake {f}"
  | .call f => .ok s!".call {f}"
  | .staticAddr i => .ok s!".staticAddr {i}"
  | .select | .make | .get | .set | .enumTag | .slot | .load | .store | .addrElem | .sliceMake | .sliceLen | .slicePtr
  | .checkBounds | .threadBlock | .copyBytes | .fillBytes => .ok s!".{short (reprStr o)}"
  | o => .error s!"the operation {reprStr o}"

def Inst.said (i : Inst) : Except String String := do
  return s!"⟨{option toString i.res}, {← Op.said i.op}, {option toString i.ty}, [{", ".intercalate (← i.args.mapM Opnd.said)}], {list (option toString) i.tys}, {option toString i.site}⟩"

def Target.said (t : Target) : Except String String := return s!"⟨{t.blk}, [{", ".intercalate (← t.args.mapM Opnd.said)}]⟩"

def Term.said : Term → Except String String
  | .br t => return s!".br {← Target.said t}"
  | .cbr c t f => return s!".cbr ({← Opnd.said c}) {← Target.said t} {← Target.said f}"
  | .switch c cs d => do
    let cs ← cs.mapM fun (z, t) => return s!"({int z}, {← Target.said t})"
    return s!".switch ({← Opnd.said c}) [{", ".intercalate cs}] {← Target.said d}"
  | .ret none => return ".ret none"
  | .ret (some o) => return s!".ret (some ({← Opnd.said o}))"
  | .unreachable => return ".unreachable"

def Block.said (b : Block) : Except String String := do
  let ps := list (fun (p : Vid × Ty) => s!"({p.1}, {p.2})") b.params
  let is ← b.insts.toList.mapM Inst.said
  let is := if is.isEmpty then "#[]" else "#[\n      " ++ ",\n      ".intercalate is ++ "]"
  return s!"    ⟨{ps}, {is}, {← Term.said b.term}⟩"

def bits : IntW → String | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64" | .size => "size"

def GArg.short (T : Types) : GArg → Except String String
  | .num n => return toString n
  | .ty t => match T.key t with
    | .int s w => return (if s then "i" else "u") ++ bits w
    | _ => throw "a type argument that is not an integer"

def leanKeywords : List String :=
  ["abbrev", "axiom", "by", "class", "def", "deriving", "do", "else", "end", "example", "exists",
   "export", "extends", "for", "fun", "have", "if", "import", "in", "inductive", "instance", "let",
   "match", "mutual", "namespace", "noncomputable", "open", "opaque", "partial", "private",
   "protected", "rec", "return", "section", "set_option", "structure", "syntax", "then", "theorem",
   "try", "unsafe", "variable", "where", "with"]

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

def identSeg (s : String) : String :=
  match s.toList with
  | [] => "«»"
  | c :: cs =>
    if isIdentStart c && cs.all isIdentCont && s ∉ leanKeywords then s
    else s!"«{s}»"

def identPath (s : String) : String :=
  ".".intercalate ((s.splitOn ".").map identSeg)

def CTerm.said : CTerm → String
  | .zero => ".zero"
  | .result => ".result"
  | .lenResult => ".lenResult"
  | .par i => s!".par {i}"
  | .lenPar i => s!".lenPar {i}"

def Claim.said (c : Claim) : String :=
  s!"⟨{c.post}, {c.checked}, {CTerm.said c.a}, {CTerm.said c.b}, {int c.w}⟩"

def Head.said (h : Head) : String :=
  let name := s!"⟨{list toString h.name.id}, {h.name.unchecked}⟩"
  s!"⟨{name}, {h.path.quote}, {list GArg.said h.gargs}, {list toString h.params}, {paren (option toString h.ret)}, {list toString h.needs}, {paren (option String.quote h.symbol)}, {paren (option String.quote h.library)}, {h.variadic}, {h.known}, {h.altstack}, {h.unbuilt}, {paren (option toString h.site)}, {h.hasBody}⟩"

def shortWith (stripPrefix : String) (T : Types) (h : Head) : Except String String := do
  let path :=
    if !stripPrefix.isEmpty && h.path.startsWith stripPrefix then
      (h.path.drop stripPrefix.length).toString
    else
      h.path
  return "_".intercalate (path :: (← h.gargs.mapM (GArg.short T)))

def short (T : Types) (h : Head) : Except String String :=
  shortWith Options.wcheck.stripPrefix T h

def Fn.saidWith (opts : Options) (T : Types) (f : FnId) (x : Fn) : Except String String := do
  let h := x.head
  let bs ← (x.body.getD #[]).toList.mapM Block.said
  let sname ← shortWith opts.stripPrefix T h
  let fullName := if opts.emitFullHead then identPath sname else sname
  if opts.emitFullHead then
    let claims := list Claim.said x.claims
    return s!"def {opts.modName}.{fullName} : Fn :=\n  ⟨{Head.said h}, {claims}, some #[\n{",\n".intercalate bs}]⟩\n"
  else
    let plain : Head := (Code.made f h.path h.gargs h.params h.ret h.known (h.site.getD 0) #[]).head
    unless plain = h ∧ x.claims.isEmpty do throw s!"{h.path} has a head with something special"
    let start := if h.gargs.isEmpty then s!"fn {f} {h.path.quote}" else s!"made {f} {h.path.quote} {list GArg.said h.gargs}"
    return s!"def {opts.modName}.{fullName} : Fn :=\n  {start} {list toString h.params} {paren (option toString h.ret)} {h.known} {h.site.getD 0} #[\n{",\n".intercalate bs}]\n"

def Fn.said (T : Types) (f : FnId) (x : Fn) : Except String String :=
  Fn.saidWith Options.wcheck T f x

def Site.said (s : Site) : Except String String := do
  let file := String.ofList (s.file.map fun c => Char.ofNat c.toNat)
  unless ascii file = s.file do throw "a file name that is not ASCII"
  return s!"site {file.quote} {s.line} {s.col} {s.path.quote}"

def Str.said (s : List UInt8) : Except String String := do
  let t := String.ofList (s.map fun c => Char.ofNat c.toNat)
  unless s.all (fun c => 32 ≤ c && c < 127) && ascii t = s do throw "a string that is not ASCII"
  return s!"ascii {t.quote}"

def rows (what : String) (xs : List String) : String :=
  if xs.isEmpty then s!"  {what} := #[]\n" else s!"  {what} := #[\n    {",\n    ".intercalate xs}]\n"

def Level.said : Level → String
  | .lowered => ".lowered"
  | .checked => ".checked"
  | .opt => ".opt"

def writeWith (opts : Options) (M : Module) : Except String String := do
  let T := M.tab
  unless M.level ∈ opts.allowLevels do throw "another text than the one after the removal of checks (--dump=ir)"
  unless T.main.isNone && T.init.isNone && T.cell.isNone && T.statics.isEmpty do
    throw "a module with a main function, a cell or a static"
  let fs ← M.fns.toList.zipIdx.mapM fun (x, f) => match x with
    | some x => do
      let s ← shortWith opts.stripPrefix T.types x.head
      let s := if opts.emitFullHead then identPath s else s
      return (s, ← Fn.saidWith opts T.types f x)
    | none => throw "a function is missing"
  unless (fs.map (·.1)).eraseDups.length = fs.length do throw "two functions of one name"
  let decls := T.decls.map fun (d, e, p) => s!"({d}, {e}, {p.quote})"
  let declsField :=
    if opts.emitFullHead && decls.isEmpty then "  decls := []\n"
    else s!"  decls := [\n    {",\n    ".intercalate decls}]\n"
  let name := opts.modName
  let openLine := if opts.emitFullHead then "open Ir Ir.Code\n\n" else ""
  return s!"import IrCode.Text\nset_option autoImplicit false\n\nnamespace {opts.namespace_}\n\n"
    ++ openLine
    ++ s!"def {name}.types : Types where\n"
    ++ rows "keys" (T.types.keys.toList.map Key.said)
    ++ rows "shapes" (T.types.shapes.toList.map (option Shape.said))
    ++ rows "lays" (T.types.lays.toList.map Lay.said)
    ++ s!"\ndef {name}.tables : Tables where\n"
    ++ s!"  target := {T.target.quote}\n  release := {T.release}\n  types := {name}.types\n"
    ++ declsField
    ++ rows "strs" (← T.strs.toList.mapM Str.said)
    ++ rows "sites" (← T.sites.toList.mapM Site.said)
    ++ "  statics := #[]\n  main := none\n  init := none\n  cell := none\n\n"
    ++ "\n".intercalate (fs.map (·.2))
    ++ s!"\ndef {name} : Module := ⟨{name}.tables, {Level.said M.level}, #[\n    "
    ++ ",\n    ".intercalate (fs.map fun x => s!"some {name}.{x.1}") ++ "]⟩\n\n"
    ++ "\n".intercalate (fs.zipIdx.map fun (x, f) => s!"abbrev {name}.at.{x.1} : FnId := {f}")
    ++ s!"\n\nend {opts.namespace_}\n"

def write (M : Module) (name : String := "wcheck") : Except String String :=
  writeWith { Options.wcheck with modName := name } M

def firstOther (a b : List String) (k : Nat := 1) : Option (Nat × String × String) :=
  match a, b with
  | [], [] => none
  | x :: a, y :: b => if x == y then firstOther a b (k + 1) else some (k, x, y)
  | x :: _, [] => some (k, x, "the end")
  | [], y :: _ => some (k, "the end", y)

end Ir.Extract

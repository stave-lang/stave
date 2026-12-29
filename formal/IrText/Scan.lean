import Std.Data.TreeSet
import IrText.Ops
set_option autoImplicit false

namespace Ir.Read

inductive R (α : Type) | ok (a : α) (i : Nat) | no (i : Nat) (unsupported : Bool) (msg : String)

def P (α : Type) : Type := ByteArray → Nat → R α

@[inline] def P.pure {α : Type} (a : α) : P α := fun _ i => .ok a i
@[inline] def P.bind {α β : Type} (p : P α) (f : α → P β) : P β := fun b i =>
  match p b i with
  | .ok a j => f a b j
  | .no j u m => .no j u m

instance : Monad P where
  pure := P.pure
  bind := P.bind

@[inline] def fail {α : Type} (m : String) : P α := fun _ i => .no i false m
@[inline] def refuse {α : Type} (m : String) : P α := fun _ i => .no i true m

@[inline] def at' (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
@[inline] def peek : P UInt8 := fun b i => .ok (at' b i) i
@[inline] def next : P UInt8 := fun b i => .ok (at' b (i + 1)) i
@[inline] def skip (n : Nat) : P Unit := fun _ i => .ok () (i + n)
@[inline] def here : P Nat := fun _ i => .ok i i
@[inline] def fuel : P Nat := fun b i => .ok (b.size + 1 - i) i

def same (b : ByteArray) (i : Nat) (w : ByteArray) (k : Nat) : Bool :=
  if h : k < w.size then at' b (i + k) == w[k] && same b i w (k + 1) else true
termination_by w.size - k

@[inline] def opt (w : String) : P Bool := fun b i =>
  let w := w.toUTF8
  if same b i w 0 then .ok true (i + w.size) else .ok false i

@[inline] def given {α : Type} (w : String) (p : P α) : P (Option α) := do
  if ← opt w then return some (← p) else return none

@[inline] def lit (w : String) : P Unit := fun b i =>
  let u := w.toUTF8
  if same b i u 0 then .ok () (i + u.size) else .no i false s!"expected {w.quote}"

@[inline] def eol : P Unit := fun b i => if at' b i == 10 then .ok () (i + 1) else .no i false "expected the end of the line"

@[specialize] def many {α : Type} (p : P (Option α)) : Nat → Array α → P (Array α)
  | 0, _ => fail "too long"
  | n + 1, acc => do
    match ← p with
    | some a => many p n (acc.push a)
    | none => return acc

@[inline] def star {α : Type} (p : P (Option α)) : P (Array α) := do many p (← fuel) #[]

@[specialize] def sep {α : Type} (p : P α) : Nat → P (List α)
  | 0 => fail "too long"
  | n + 1 => do
    let a ← p
    if ← opt ", " then return a :: (← sep p n) else return [a]

@[inline] def between {α : Type} (p : P α) : P (List α) := do
  if (← peek) == 41 then skip 1; return []
  let as ← sep p (← fuel)
  lit ")"
  return as

@[specialize] def rows {α : Type} (w : String) (p : P α) : Nat → Array α → P (Array α)
  | 0, _ => fail "too long"
  | n + 1, acc => do
    if ← opt w then
      let k ← fun b i => digits b i 0
      if k != acc.size then fail s!"number {k} where {acc.size} is next"
      let a ← p
      rows w p n (acc.push a)
    else return acc
where
  digits (b : ByteArray) (i acc : Nat) : R Nat :=
    if h : i < b.size then
      let c := b[i]
      if 48 ≤ c && c ≤ 57 then
        if acc < 2 ^ 128 then digits b (i + 1) (acc * 10 + (c.toNat - 48)) else .no i false "a number of more than 128 bits"
      else .ok acc i
    else .ok acc i
  termination_by b.size - i

@[inline] def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

@[inline] def nat : P Nat := fun b i =>
  if isDigit (at' b i) then rows.digits b i 0 else .no i false "expected a number"

@[inline] def int : P Int := do
  if (← peek) == 45 then skip 1; return -(Int.ofNat (← nat)) else return Int.ofNat (← nat)

def nibble (c : UInt8) : Option Nat :=
  if isDigit c then some (c.toNat - 48) else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87) else none

def hex (b : ByteArray) (i n acc : Nat) : R (Nat × Nat) :=
  if h : i < b.size then
    match nibble b[i] with
    | some d => if n < 32 then hex b (i + 1) (n + 1) (acc * 16 + d) else .no i false "a number of more than 128 bits"
    | none => .ok (n, acc) i
  else .ok (n, acc) i
termination_by b.size - i

def hexBytes (b : ByteArray) (i : Nat) (acc : Array UInt8) : R (List UInt8) :=
  if h : i < b.size then
    match nibble b[i], nibble (at' b (i + 1)) with
    | some d, some e => hexBytes b (i + 2) (acc.push (UInt8.ofNat (d * 16 + e)))
    | none, _ => .ok acc.toList i
    | some _, none => .no i false "half a byte"
  else .ok acc.toList i
termination_by b.size - i

def quoted (b : ByteArray) (i : Nat) (acc : Array UInt8) : R (Array UInt8) :=
  if h : i < b.size then
    let c := b[i]
    if c == 34 then .ok acc (i + 1)
    else if c == 92 then
      let d := at' b (i + 1)
      if d == 110 then quoted b (i + 2) (acc.push 10)
      else if d == 116 then quoted b (i + 2) (acc.push 9)
      else if d == 92 || d == 34 then quoted b (i + 2) (acc.push d)
      else if d == 120 then
        match nibble (at' b (i + 2)), nibble (at' b (i + 3)) with
        | some e, some f => quoted b (i + 4) (acc.push (UInt8.ofNat (e * 16 + f)))
        | _, _ => .no i false "a wrong escape"
      else .no i false "a wrong escape"
    else if 32 ≤ c && c ≤ 126 then quoted b (i + 1) (acc.push c)
    else .no i false "a byte that no string holds"
  else .no i false "a string without an end"
termination_by b.size - i

@[inline] def isWord (c : UInt8) : Bool :=
  97 ≤ c && c ≤ 122 || 65 ≤ c && c ≤ 90 || isDigit c || c == 95 || c == 46

def wordEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then if isWord b[i] then wordEnd b (i + 1) else i else i
termination_by b.size - i

def raw : P ByteArray := fun b i =>
  let j := wordEnd b i
  if i < j then .ok (b.extract i j) j else .no i false "expected a word"

def bytes' : P (List UInt8) := do lit "\""; return (← fun b i => quoted b i #[]).toList

def utf8 (bs : ByteArray) : P String :=
  match String.fromUTF8? bs with
  | some s => pure s
  | none => fail "a name that is not UTF-8"

def text : P String := do lit "\""; utf8 ⟨← fun b i => quoted b i #[]⟩
def word : P String := do utf8 (← raw)
def path : P String := do if (← peek) == 34 then text else word

def names : Nat → List Nat → P FnName
  | 0, _ => fail "too long"
  | n + 1, acc => do
    if (← peek) == 46 then
      if (← next) == 117 then skip 2; return ⟨acc.reverse, true⟩
      skip 1
      names n ((← nat) :: acc)
    else return ⟨acc.reverse, false⟩

def name : P FnName := do lit "@"; names 100 [← nat]

def tyNum : P Ty := do lit "t"; nat

def features : List String :=
  ["sse42", "avx", "avx2", "fma", "bmi2", "f16c", "avx512f", "avx512bw", "avx512vl", "avx512dq", "avx512cd",
   "avx512vbmi", "avx512vbmi2", "avx512vpopcntdq", "avx512bitalg", "avx512fp16", "avx512bf16", "neon", "fp16",
   "dotprod", "bf16", "sve", "sve2", "cuda", "simd128", "pclmul", "pmull"]

def feature : P Nat := do
  let w ← word
  match features.idxOf? w with
  | some k => return k
  | none => fail s!"no feature {w}"

@[inline] def tail (w : String) {α : Type} (p : P α) : P (List α) := do return (← star (given w p)).toList

def garg : P GArg := do if (← peek) == 116 then return .ty (← tyNum) else return .num (← int)

def key : P Key := do
  if ← opt "int " then
    let s := (← peek) == 115
    skip 2
    if ← opt "size" then return .int s .size
    match ← nat with
    | 8 => return .int s .w8
    | 16 => return .int s .w16
    | 32 => return .int s .w32
    | 64 => return .int s .w64
    | _ => fail "no int has this width"
  else if ← opt "float " then
    if ← opt "b16" then return .float .bf16
    match ← nat with
    | 16 => return .float .f16
    | 32 => return .float .f32
    | 64 => return .float .f64
    | _ => fail "no float has this width"
  else if ← opt "bool" then return .bool
  else if ← opt "char" then return .char
  else if ← opt "str" then return .str
  else if ← opt "ref mut " then return .ref true (← tyNum)
  else if ← opt "ref " then return .ref false (← tyNum)
  else if ← opt "ptr mut " then return .ptr true (← tyNum)
  else if ← opt "ptr const " then return .ptr false (← tyNum)
  else if ← opt "array " then
    let t ← tyNum
    lit " "
    return .array t (← nat)
  else if ← opt "slice " then
    let t ← tyNum
    if ← opt " align " then return .slice t (some (← nat)) else return .slice t none
  else if ← opt "tuple" then return .tuple (← tail " " tyNum)
  else if ← opt "adt d" then
    let d ← nat
    return .adt d (← tail " " garg)
  else if ← opt "fntype" then
    let ps ← tail " t" nat
    lit " -> "
    let r ← tyNum
    return .fn ps r (← tail " " feature)
  else if ← opt "vec " then
    let t ← tyNum
    lit " "
    return .vec t (← nat)
  else if ← opt "mask " then
    let w ← nat
    lit " "
    return .mask w (← nat)
  else fail "no type has this form"

def shape : P Shape := do
  if ← opt " struct" then return .struct (← tail " t" nat)
  lit " enum"
  return .enum (← tail " |" (tail " t" nat))

structure Part where
  head : Head
  claims : List Claim
  start : Nat

structure Top where
  target : String
  release : Bool
  level : Level
  decls : Array (Nat × Bool × String)
  keys : Array Key
  shapes : Array (Ty × Shape)
  strs : Array (List UInt8)
  sites : Array Site
  statics : Array Static
  main : Option FnName
  cell : Option Nat
  fns : Array Part

def static (n : Nat) : P Static := do
  lit " "
  let t ← tyNum
  lit " "
  let p ← path
  eol
  let data ← star do
    unless ← opt "data " do return none
    if (← nat) != n then fail "bytes of another static"
    lit " "
    let o ← nat
    lit " x"
    let bs ← fun b i => hexBytes b i #[]
    eol
    return some (o, bs)
  let refs ← star do
    unless ← opt "ref " do return none
    if (← nat) != n then fail "an address in another static"
    lit " "
    let o ← nat
    let to ← if ← opt " s" then
        if ← opt "tatic " then Sum.inr <$> nat else Sum.inl <$> nat
      else fail "expected a string or a static"
    lit " "
    let a ← nat
    eol
    return some ⟨o, to, a⟩
  return ⟨t, p, data.toList, refs.toList⟩

def statics : Nat → Array Static → P (Array Static)
  | 0, _ => fail "too long"
  | n + 1, acc => do
    if ← opt "static " then
      if (← nat) != acc.size then fail s!"another static where {acc.size} is next"
      let s ← static acc.size
      statics n (acc.push s)
    else return acc

def site : P Site := do
  lit " "
  let f ← bytes'
  lit " "
  let l ← nat
  lit " "
  let c ← nat
  lit " "
  let p ← path
  eol
  return ⟨f, l, c, p⟩

def head : P Head := do
  let id ← name
  lit " "
  let p ← path
  let gs ← if ← opt "<" then do
      let a ← garg
      let as ← tail "," garg
      lit ">"
      pure (a :: as)
    else pure []
  lit "("
  let ps ← between tyNum
  let r ← given " -> " tyNum
  let needs ← given " needs(" (between feature)
  let sym ← given " symbol " text
  let lib ← if sym.isSome then given " library " text else pure none
  let variadic ← opt " variadic"
  let known ← opt " known"
  let alt ← opt " altstack"
  let unbuilt ← opt " unbuilt"
  let s ← given " site " nat
  let body ← opt " {"
  eol
  return ⟨id, p, gs, ps, r, needs.getD [], sym, lib, variadic, known, alt, unbuilt, s, body⟩

def bodyEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if b[i] == 10 && at' b (i + 1) == 125 && at' b (i + 2) == 10 then i + 3 else bodyEnd b (i + 1)
  else i
termination_by b.size - i

def cterm : P CTerm := do
  if ← opt "zero" then return .zero
  else if ← opt "result" then return .result
  else if ← opt "lenresult" then return .lenResult
  else if ← opt "p " then return .par (← nat)
  else if ← opt "lenp " then return .lenPar (← nat)
  else fail "no claim has this term"

def claim (id : FnName) : P (Option Claim) := do
  unless ← opt "claim " do return none
  if (← name) != id then fail "a claim about another function"
  let post ← opt " post "
  unless post do lit " pre "
  let checked ← if post then pure false else opt "checked "
  let a ← cterm
  lit " <= "
  let b ← cterm
  lit " "
  let w ← int
  eol
  return some ⟨post, checked, a, b, w⟩

def part : P (Option Part) := do
  unless ← opt "fn " do return none
  let h ← head
  let s ← here
  if h.hasBody then fun b i => .ok () (bodyEnd b i)
  let cs ← star (claim h.name)
  return some ⟨h, cs.toList, s⟩

def ascending (ns : Array Nat) : Bool := (List.range (ns.size - 1)).all fun i => decide (ns.getD i 0 < ns.getD (i + 1) 0)

def owners (keys : Array Key) : Array Ty :=
  (Array.range keys.size).filter fun t => match keys[t]? with | some (.adt _ _) => true | _ => false

def namedDecls (keys : Array Key) (cell : Option Nat) : Array Nat :=
  let ds := keys.foldl (fun (s : Std.TreeSet Nat) k => match k with | .adt d _ => s.insert d | _ => s) ∅
  (cell.elim ds ds.insert).toArray

def odd (a b : Array Nat) : Nat :=
  let i := ((List.range (max a.size b.size)).find? fun i => a[i]? != b[i]?).getD 0
  match a[i]?, b[i]? with
  | some x, some y => min x y
  | some x, none | none, some x => x
  | none, none => 0

def isTarget (t : String) : Bool :=
  t.startsWith "x86_64-linux" || t.startsWith "aarch64-linux" || t == "aarch64-none" || t == "wasm32" || t == "wasm32+simd128" ||
  t == "gpu-sm86" || t == "aarch64-macos"

def top : P Top := do
  lit "stave.ir 4 "
  let target ← text
  unless isTarget target do refuse s!"target {target}"
  lit " "
  let release ← opt "release "
  unless release do lit "debug "
  let level ← if ← opt "lowered" then pure Level.lowered else if ← opt "checked" then pure Level.checked
    else do lit "opt"; pure Level.opt
  eol
  let decls ← star (do
    unless ← opt "decl d" do return none
    let d ← nat
    let e ← opt " enum "
    unless e do lit " struct "
    let p ← path
    eol
    return some (d, e, p))
  unless ascending (decls.map (·.1)) do fail "declarations out of order"
  let keys ← rows "type t" (do lit " "; let k ← key; eol; return k) (← fuel) #[]
  let shapes ← star (do
    unless ← opt "shape t" do return none
    let t ← nat
    let s ← shape
    eol
    return some (t, s))
  unless ascending (shapes.map (·.1)) do fail "shapes out of order"
  unless shapes.map (·.1) == owners keys do
    fail s!"type t{odd (shapes.map (·.1)) (owners keys)} has a shape and is no struct or enum, or is one and has none"
  let strs ← rows "str s" (do lit " "; let s ← bytes'; eol; return s) (← fuel) #[]
  let sites ← rows "site " site (← fuel) #[]
  let ss ← statics (← fuel) #[]
  let main ← given "main " (do let n ← name; eol; return n)
  let cell ← given "cell d" (do let n ← nat; eol; return n)
  unless decls.map (·.1) == namedDecls keys cell do
    fail s!"d{odd (decls.map (·.1)) (namedDecls keys cell)} is declared and not named, or named and not declared"
  let fns ← star part
  unless (← here) == (← fun b i => .ok b.size i) do fail "a line that has no place here"
  return ⟨target, release, level, decls, keys, shapes, strs, sites, ss, main, cell, fns⟩

end Ir.Read

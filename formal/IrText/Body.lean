import Std.Data.HashMap
import IrText.Scan
set_option autoImplicit false

namespace Ir.Read

deriving instance Hashable for FnName

inductive Token | op (f : Form) | br | cbr | switch | ret | unreachable

def hash (b : ByteArray) (i j : Nat) (h : UInt64) : UInt64 :=
  if i < j then hash b (i + 1) j ((h ^^^ (at' b i).toUInt64) * 1099511628211) else h
termination_by j - i

def hashAll (b : ByteArray) (i j : Nat) : UInt64 := hash b i j 14695981039346656037

def vocabulary : List (String × Token) :=
  Form.words.map (fun f => (f.word, .op f)) ++
  [("br", .br), ("cbr", .cbr), ("switch", .switch), ("ret", .ret), ("unreachable", .unreachable)]

abbrev Words := Std.HashMap UInt64 (ByteArray × Token)

def Words.make : Words :=
  vocabulary.foldl (fun m x => let u := x.1.toUTF8; m.insert (hashAll u 0 u.size) (u, x.2)) ∅

structure Ctx where
  words : Words
  tys : Array (Option Ty)
  strs : Array Nat
  fns : Std.HashMap FnName FnId
  sites : Nat
  statics : Nat

def noWord : P Token := do
  let w ← word
  if refused.any (fun r => "intrinsic." ++ r == w) then refuse w else fail s!"no operation {w}"

@[inline] def Ctx.word (c : Ctx) : P Token := fun b i =>
  let j := wordEnd b i
  match c.words[hashAll b i j]? with
  | some (u, w) => if u.size == j - i && same b i u 0 then .ok w j else noWord b i
  | none => noWord b i

@[inline] def Ctx.ty (c : Ctx) : P (Option Ty) := fun b i =>
  match nat b i with
  | .ok n j => match c.tys.getD n none with
    | some t => .ok (some t) j
    | none => .no i false s!"no type t{n}"
  | .no j u m => .no j u m

def Ctx.fn (c : Ctx) : P FnId := do
  let n ← name
  match c.fns[n]? with
  | some f => return f
  | none => fail s!"a function @{".".intercalate (n.id.map toString)}{if n.unchecked then ".u" else ""} that this text does not have"

def float (bf : Bool) : P Opnd := do
  lit "0x"
  let (n, x) ← fun b i => hex b i 0 0
  match n with
  | 4 => return .float (if bf then .bf16 else .f16) x
  | 8 => if bf then fail "a bf16 has 4 digits" else return .float .f32 x
  | 16 => if bf then fail "a bf16 has 4 digits" else return .float .f64 x
  | _ => fail "a float has 4, 8 or 16 digits"

def Ctx.opnd (c : Ctx) : P Opnd := do
  let k ← peek
  if k == 37 then skip 1; return .val (← nat)
  else if isDigit k then if (← next) == 120 then float false else return .int (← nat) none
  else if k == 45 then return .int (← int) none
  else if k == 64 then return .fn (← c.fn)
  else if k == 115 then
    skip 1
    let s ← nat
    match c.strs[s]? with
    | some s => return .str s
    | none => fail s!"no string s{s}"
  else if k == 116 then
    skip 1
    match ← c.ty with
    | some t => return .ty t
    | none => fail "no such type"
  else if k == 98 then lit "bf16 "; float true
  else fail "expected an operand"

def Ctx.args (c : Ctx) : Nat → P (List Opnd)
  | 0 => fail "too long"
  | n + 1 => do
    if (← peek) == 32 && (← next) != 33 then
      skip 1
      let a ← c.opnd
      return a :: (← c.args n)
    else return []

def Ctx.target (c : Ctx) : P Target := do
  lit "b"
  let k ← nat
  lit "("
  return ⟨k, ← between c.opnd⟩

def Ctx.site (c : Ctx) : P (Option Nat) := do
  if ← opt " !" then
    let n ← nat
    if n < c.sites then return some n else fail s!"no site {n}"
  else return none

def Ctx.cases (c : Ctx) : Nat → P (List (Int × Target) × Target)
  | 0 => fail "too long"
  | n + 1 => do
    if ← opt " _:" then return ([], ← c.target)
    lit " "
    let z ← int
    lit ":"
    let t ← c.target
    let (cs, d) ← c.cases n
    return ((z, t) :: cs, d)

def Ctx.term (c : Ctx) : Token → P Term
  | .br => do lit " "; return .br (← c.target)
  | .cbr => do
    lit " "
    let a ← c.opnd
    lit " "
    let t ← c.target
    lit " "
    return .cbr a t (← c.target)
  | .switch => do
    lit " "
    let a ← c.opnd
    let (cs, d) ← c.cases (← fuel)
    return .switch a cs d
  | .ret => do return .ret (← given " " c.opnd)
  | .unreachable => return .unreachable
  | .op _ => fail "expected the end of a block"

structure Draft where
  vals : Array (Option Ty)
  insts : Array Inst
  term : Term

def Ctx.build (c : Ctx) (f : Form) (res : Bool) (as : List Opnd) : P (Op × List Opnd) := do
  match f.build res as with
  | some (.staticAddr i, as) => if i < c.statics then return (.staticAddr i, as) else fail s!"no static {i}"
  | some x => return x
  | none => fail s!"operands that {f.word} does not take"

def Ctx.insts (c : Ctx) : Nat → Array (Option Ty) → Array Inst → P Draft
  | 0, _, _ => fail "too long"
  | n + 1, vs, is => do
    lit "  "
    if (← peek) == 37 then
      skip 1
      let r ← nat
      if r != vs.size then fail s!"value %{r} where %{vs.size} is next"
      lit " = "
      match ← c.word with
      | .op f =>
        lit " t"
        let t ← c.ty
        let as ← c.args (← fuel)
        let s ← c.site
        eol
        let (op, as) ← c.build f true as
        c.insts n (vs.push t) (is.push ⟨some r, op, t, as, [], s⟩)
      | _ => fail "the end of a block has no value"
    else
      match ← c.word with
      | .op f =>
        lit " ()"
        let as ← c.args (← fuel)
        let s ← c.site
        eol
        let (op, as) ← c.build f false as
        c.insts n vs (is.push ⟨none, op, none, as, [], s⟩)
      | w =>
        let t ← c.term w
        eol
        return ⟨vs, is, t⟩

def Ctx.params (c : Ctx) : Nat → Array (Option Ty) → Array (Vid × Ty) → P (Array (Option Ty) × Array (Vid × Ty))
  | 0, _, _ => fail "too long"
  | n + 1, vs, ps => do
    lit "%"
    let v ← nat
    if v != vs.size then fail s!"value %{v} where %{vs.size} is next"
    lit ": t"
    match ← c.ty with
    | some t =>
      if ← opt ", " then c.params n (vs.push (some t)) (ps.push (v, t)) else return (vs.push (some t), ps.push (v, t))
    | none => fail "no such type"

def Ctx.blocks (c : Ctx) : Nat → Array (Option Ty) → Array Block → P (Array (Option Ty) × Array Block)
  | 0, _, _ => fail "too long"
  | n + 1, vs, bs => do
    if ← opt "}\n" then return (vs, bs)
    lit "b"
    let k ← nat
    if k != bs.size then fail s!"block b{k} where b{bs.size} is next"
    lit "("
    let (vs, ps) ← if (← peek) == 41 then pure (vs, #[]) else c.params (← fuel) vs #[]
    lit "):\n"
    let d ← c.insts (← fuel) vs #[]
    c.blocks n d.vals (bs.push ⟨ps.toList, d.insts, d.term⟩)

end Ir.Read

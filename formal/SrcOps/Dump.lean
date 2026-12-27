import Std.Data.HashMap
import Std.Data.HashSet
import SrcOps.Table
set_option autoImplicit false

namespace Ir.Src

structure Tok where
  off : Nat
  kind : String
deriving Inhabited

structure Node where
  kind : String
  tok : Nat
  size : Nat
deriving Inhabited

inductive SKey | int (s : Bool) (w : IntW) | param (n : Nat) | float | vec | ref (t : Nat) | row (slice : Bool) | text | other (text : String)
deriving DecidableEq, Repr, Inhabited

structure Item where
  file : Nat
  whole : Bool
deriving Inhabited

structure Dump where
  toks : Array (Array Tok)
  items : Array Item
  nodes : Array (Array Node)
  keys : Array SKey
  types : Std.HashMap (Nat × Nat) Nat
  modules : List (Nat × List String)
  consts : Std.HashSet (Nat × Nat)

def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)
def num (s : String) : Nat := s.toNat?.getD 0

def push {α : Type} [Inhabited α] (a : Array (Array α)) (k : Nat) (x : α) : Array (Array α) :=
  let a := if k < a.size then a else a ++ Array.replicate (k + 1 - a.size) #[]
  a.modify k (·.push x)

def readToks (s : String) : Array (Array Tok) :=
  (lines s).foldl (fun a l => match l.splitOn " " with
    | f :: o :: k => push a (num f) ⟨num o, " ".intercalate k⟩
    | _ => a) #[]

def readItems (s : String) : Array Item :=
  ((lines s).map fun l => match l.splitOn " " with
    | [_, f, _, _, st] => ⟨num f, st == "ok"⟩
    | _ => ⟨0, false⟩).toArray

def readNodes (s : String) : Array (Array Node) :=
  (lines s).foldl (fun a l => match l.splitOn " " with
    | [i, _, k, t, n] => push a (num i) ⟨k, num t, num n⟩
    | _ => a) #[]

def width : String → Option IntW
  | "8" => some .w8 | "16" => some .w16 | "32" => some .w32 | "64" => some .w64 | "size" => some .size | _ => none

def readKey (s : String) : SKey :=
  match s.splitOn " " with
  | ["int", s, w] => match width w with | some w => .int (s == "s") w | none => .other "int"
  | ["param", n] => .param (num n)
  | "float" :: _ => .float
  | "vec" :: _ => .vec
  | ["ref", t] | ["ref", "mut", t] => .ref (num (t.drop 1).toString)
  | "slice" :: _ => .row true
  | "str" :: _ => .text
  | "array" :: _ => .row false
  | k :: _ => .other k
  | [] => .other ""

def readTypes (s : String) : Array SKey × Std.HashMap (Nat × Nat) Nat :=
  (lines s).foldl (fun x l =>
    if l.startsWith "t" then (x.1.push (readKey (" ".intercalate ((l.splitOn " ").drop 1))), x.2)
    else match l.splitOn " " with
      | [i, n, t] => if t.startsWith "t" then (x.1, x.2.insert (num i, num n) (num (t.drop 1).toString)) else x
      | _ => x) (#[], ∅)

def readStrings (s : String) : Array String :=
  ((lines s).map fun l => (((" ".intercalate ((l.splitOn " ").drop 2)).drop 1).dropEnd 1).toString).toArray

def readModules (strs : Array String) (s : String) : List (Nat × List String) :=
  (lines s).filterMap fun l =>
    if !l.startsWith "d" then none else match l.splitOn " " with
    | _ :: "module" :: _ => match l.splitOn " file " with
      | [_, r] => match r.splitOn " path[" with
        | [f, p] => some (num f, (((p.dropEnd 1).toString.splitOn " ").map fun k => strs.getD (num k) "?"))
        | _ => none
      | _ => none
    | _ => none

def readConsts (sigs names : String) : Std.HashSet (Nat × Nat) :=
  let ds : Std.HashSet String := (lines sigs).foldl (fun s l => match l.splitOn " " with
    | d :: "const" :: _ => s.insert (d.drop 1).toString
    | _ => s) ∅
  (lines names).foldl (fun s l => match l.splitOn " " with
    | [i, n, "->", "decl", d] => if ds.contains d then s.insert (num i, num n) else s.erase (num i, num n)
    | _ => s) ∅

structure Lines where
  starts : Array Nat

def Lines.of (b : ByteArray) : Lines :=
  ⟨(b.size.fold (fun i h a => if b[i] == 10 then a.push (i + 1) else a) #[0])⟩

def Lines.find (l : Lines) (o : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi => if hi ≤ lo + 1 then lo else
    let mid := (lo + hi) / 2
    if l.starts.getD mid 0 ≤ o then l.find o n mid hi else l.find o n lo mid

def Lines.at (l : Lines) (o : Nat) : Nat × Nat :=
  let k := l.find o 64 0 l.starts.size
  (k + 1, o - l.starts.getD k 0 + 1)

def children (ns : Array Node) (n : Nat) : List Nat :=
  let size := (ns.getD n default).size
  go (n - size) (size + 1) n []
where
  go (lo : Nat) : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | f + 1, j, acc => if j ≤ lo then acc else
      let c := j - 1
      go lo f (c - (ns.getD c default).size) (c :: acc)

def opensAt : String → Bool | "(" | "[" | "{" | ".{" => true | _ => false
def closesAt : String → Bool | ")" | "]" | "}" => true | _ => false

def closing (T : Array Tok) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | f + 1, i, d =>
    let k := (T.getD i default).kind
    if opensAt k then closing T f (i + 1) (d + 1)
    else if closesAt k then if d ≤ 1 then i + 1 else closing T f (i + 1) (d - 1)
    else closing T f (i + 1) d

def angle (T : Array Tok) : Nat → Nat → Int → Nat
  | 0, i, _ => i
  | f + 1, i, d =>
    let k := (T.getD i default).kind
    let d := if k == "<" then d + 1 else if k == ">" then d - 1 else if k == ">>" then d - 2 else d
    if d ≤ 0 then i + 1 else angle T f (i + 1) d

inductive Raw' | arith (o : Arith) (type : Option Nat) | index (literal : Bool) | range (sure may : Nat) | lanes | walk
  | method (os : List Arith) (sure : Bool) (type : Option Nat)
deriving Repr, Inhabited

structure Src where
  toks : Array Tok
  name : Nat → String
  keys : Array SKey
  type : Nat → Option Nat
  named : Nat → Bool

def Src.sized (S : Src) (n : Nat) : Bool := (S.type n).bind (S.keys[·]?) == some (.int false .size)

def Src.rowRef (S : Src) (n : Nat) : Bool :=
  match (S.type n).bind (S.keys[·]?) with
  | some (.ref t) => match S.keys[t]? with | some (.row _) => true | _ => false
  | _ => false

def Src.slice (S : Src) (t : Option Nat) : Bool :=
  match t.bind (S.keys[·]?) with
  | some (.ref t) => S.keys[t]? == some (.row true) || S.keys[t]? == some .text
  | some (.row b) => b
  | _ => false

structure Need where
  raw : Raw'
  tok : Nat
  node : Nat
deriving Inhabited

def binary : String → Option Arith
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div | "%" => some .rem
  | "<<" => some .shl | ">>" => some .shr | _ => none

def assigning (s : String) : Option Arith := if s.endsWith "=" then binary (s.dropEnd 1).toString else none

def literal (ns : Array Node) (T : Array Tok) (n : Nat) : Bool :=
  let x := ns.getD n default
  x.kind == "Primary" && x.size == 0 && (T.getD x.tok default).kind == "IntLit"

def Src.array (S : Src) (t : Option Nat) : Bool :=
  match t.bind (S.keys[·]?) with
  | some (.ref t) => S.keys[t]? == some (.row false)
  | some (.row b) => !b
  | _ => false

def constant' (S : Src) (ns : Array Node) (n : Nat) : Bool :=
  let x := ns.getD n default
  literal ns S.toks n || (x.kind == "Primary" && x.size == 0 && S.named n) ||
    (x.kind == "Postfix" && match children ns n with
      | [p] => (S.named p || S.array (S.type p)) && (ns.getD p default).kind == "Primary" &&
        let i := x.tok
        let k := ((List.range 12).find? fun d => (S.toks.getD (i + 2 * d + 1) default).kind != "." ).getD 12
        let e := i + 2 * k + 1
        ((S.toks.getD e default).kind != "(" && S.named p) || (S.name (e - 1) == "len" && (S.toks.getD (e + 1) default).kind == ")")
      | _ => false)

def rangeTests (S : Src) (ns : Array Node) (slice : Bool) (c : Nat) : Raw' :=
  match children ns c with
  | [a, b] =>
    let lit := constant' S ns
    if (ns.getD b default).kind == "RangeOpen" then if lit a && !slice then .range 0 1 else .range 1 0
    else if lit a && lit b then if slice then .range 1 1 else .range 0 2
    else if lit b then .range 1 1
    else .range 2 0
  | _ => .range 0 2

def laneName : String → Bool
  | "load" | "store" | "load_aligned" | "store_aligned" | "store_stream" => true
  | _ => false

def laneCall (S : Src) (ns : Array Node) (cs : List Nat) (i : Nat) : Bool :=
  (S.toks.getD (i + 1) default).kind == "(" && laneName (S.name i) &&
    match cs.find? fun c => (ns.getD c default).tok == i + 2 with
    | none => false
    | some c =>
      match (ns.getD c default).kind, children ns c with
      | "Args", [a, i] => S.rowRef a && S.sized i
      | _, _ => false

def methodOps : String → List Arith × Bool
  | "abs" => ([.neg], true)
  | "div_ceil" => ([.div, .rem], true)
  | "mul_hi" => ([.shr], false)
  | "align_to" => ([.rem], false)
  | "add" => ([.add], true) | "sub" => ([.sub], true) | "mul" => ([.mul], true) | "div" => ([.div], true)
  | "rem" => ([.rem], true) | "neg" => ([.neg], true) | "shl" => ([.shl], true) | "shr" => ([.shr], true)
  | _ => ([], false)

def steps (S : Src) (ns : Array Node) (T : Array Tok) (n : Nat) (cs : List Nat) : Nat → Option Nat → Nat → List Need → List Need
  | 0, _, _, acc => acc
  | f + 1, self, i, acc =>
    let k := (T.getD i default).kind
    if k == "." then
      let j := i + 2
      let acc := if laneCall S ns cs (i + 1) then ⟨.lanes, i + 1, n⟩ :: acc else acc
      let k := if (T.getD j default).kind == "::" then angle T T.size (j + 1) 0 else j
      let acc := if (T.getD k default).kind != "(" then acc else match methodOps (S.name (i + 1)) with
        | ([], _) => acc
        | (os, sure) => ⟨.method os sure self, i + 1, n⟩ :: acc
      steps S ns T n cs f none (if (T.getD j default).kind == "::" then angle T T.size (j + 1) 0 else j) acc
    else if k == "[" then
      let acc := match cs.find? fun c => (ns.getD c default).tok == i + 1 with
        | none => acc
        | some c =>
          let x := ns.getD c default
          if x.kind == "RangeExpr" then ⟨rangeTests S ns (S.slice self) c, i, n⟩ :: acc
          else if x.kind == "ArrOrIdx" then acc else ⟨.index (literal ns T c), i, n⟩ :: acc
      steps S ns T n cs f none (closing T T.size i 0) acc
    else if k == "(" || k == ".{" then steps S ns T n cs f none (closing T T.size i 0) acc
    else if k == "?" then steps S ns T n cs f none (i + 1) acc
    else acc

def needsAt (S : Src) (ns : Array Node) (n : Nat) : List Need :=
  let T := S.toks
  let type := S.type
  let x := ns.getD n default
  match x.kind with
  | "Add" | "Mul" | "Shift" => ((children ns n).drop 1).filterMap fun c =>
      let p := (ns.getD c default).tok - 1
      (binary (T.getD p default).kind).map fun o => ⟨.arith o (type n), p, n⟩
  | "ExprStmt" =>
    let cs := children ns n
    cs.filterMap fun c =>
      let y := ns.getD c default
      if y.kind == "AssignOp" then
        (assigning (T.getD y.tok default).kind).map fun o => ⟨.arith o (cs.head?.bind type), y.tok, n⟩
      else none
  | "ForStmt" => ((children ns n).filter fun c =>
      !["Pattern", "Type", "Block", "TailClause"].contains (ns.getD c default).kind).map fun c => ⟨.walk, (ns.getD c default).tok, n⟩
  | "Unary" =>
    if (T.getD x.tok default).kind != "-" then [] else match children ns n with
    | [c] =>
      let y := ns.getD c default
      let k := (T.getD y.tok default).kind
      if y.size == 0 && (k == "IntLit" || k == "FloatLit") then [] else [⟨.arith .neg (type n), x.tok, n⟩]
    | _ => []
  | "Postfix" => match children ns n with
    | [] => []
    | p :: cs =>
      let i := (ns.getD p default).tok
      let k := (T.getD i default).kind
      if k == "fn" then [] else
      let j := if k == "(" || k == "[" then closing T T.size i 0
        else if (T.getD (i + 1) default).kind == "::" then angle T T.size (i + 2) 0 else i + 1
      steps S ns T n cs T.size (type p) j []
  | _ => []

structure Decl where
  item : Nat
  node : Nat
  first : Nat
  name : Nat
deriving Inhabited

def nameTok (T : Array Tok) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if (T.getD i default).kind == "fn" then i + 1 else nameTok T f (i + 1)

def Dump.decls (D : Dump) : Array Decl :=
  D.items.zipIdx.foldl (fun acc (it, i) =>
    if !it.whole then acc else
    let T := D.toks.getD it.file #[]
    (D.nodes.getD i #[]).zipIdx.foldl (fun acc (x, n) =>
      if x.kind == "FnDecl" then acc.push ⟨i, n, n - x.size, nameTok T 60 x.tok⟩ else acc) acc) #[]

structure Body where
  tok : Nat
  lo : Nat
  hi : Nat
deriving DecidableEq, Inhabited

def bodies (ns : Array Node) (T : Array Tok) (lo hi : Nat) : List Body :=
  let l : List Body := (List.range (hi - lo)).filterMap fun d =>
    let n := lo + d
    let x := ns.getD n default
    let k := (T.getD x.tok default).kind
    if (x.kind == "Primary" && k == "fn") || (x.kind == "Stmt" && k == "spawn") then some ⟨x.tok, n - x.size, n⟩ else none
  l.mergeSort fun a b => a.tok ≤ b.tok

def fixedParts (ns : Array Node) (T : Array Tok) (lo hi : Nat) : List Body :=
  (List.range (hi - lo)).filterMap fun d =>
    let n := lo + d
    let x := ns.getD n default
    if ["Type", "TypeBase", "GenericArgs"].contains x.kind then some ⟨x.tok, n - x.size, n⟩
    else if x.kind == "Primary" && (T.getD x.tok default).kind == "[" then match children ns n with
      | [_, c] =>
        let y := ns.getD c default
        if (T.getD (y.tok - 1) default).kind == ";" then some ⟨y.tok, c - y.size, c⟩ else none
      | _ => none
    else none

def Dump.needs (D : Dump) (name : Nat → String) (d : Decl) (closure : Option Nat) : List Need :=
  let ns := D.nodes.getD d.item #[]
  let T := D.toks.getD (D.items.getD d.item default).file #[]
  let cl := bodies ns T d.first d.node
  let own : Option Body := match closure with
    | none => some ⟨0, d.first, d.node⟩
    | some k => cl[k]?
  match own with
  | none => []
  | some ⟨_, lo, hi⟩ =>
    let inner := cl.filter fun c => lo ≤ c.lo && c.hi ≤ hi && (closure.isNone || c.hi != hi)
    let inner := inner ++ fixedParts ns T lo hi
    (List.range (hi + 1 - lo)).flatMap fun e =>
      let n := lo + e
      if inner.any fun c => c.lo ≤ n && n ≤ c.hi then [] else needsAt ⟨T, name, D.keys, fun n => D.types[(d.item, n)]?, fun n => D.consts.contains (d.item, n)⟩ ns n

def Dump.arm (D : Dump) (d : Decl) (n : Nat) : Option (Nat × Nat) :=
  let ns := D.nodes.getD d.item #[]
  let T := D.toks.getD (D.items.getD d.item default).file #[]
  ((List.range (d.node - n)).map (n + 1 + ·)).findSome? fun m =>
    let x := ns.getD m default
    if x.kind == "Block" && m - x.size ≤ n then some (x.tok, closing T T.size x.tok 0) else none

structure Made where
  hard : List Row := []
  soft : List Row := []
  unchecked : Nat := 0
  unknown : List String := []

def resolve (T : Types) (keys : Array SKey) (gargs : List GArg) (t : Option Nat) : Option (Option (Bool × IntW)) :=
  match t.bind (keys[·]?) with
  | none => none
  | some (.int s w) => some (some (s, w))
  | some (.param n) => match gargs[n]? with
    | some (.ty u) => match T.key u with
      | .int s w => some (some (s, w))
      | _ => some none
    | _ => none
  | some _ => some none

def everyInt : List (Bool × IntW) :=
  [true, false].flatMap fun s => [IntW.w8, .w16, .w32, .w64, .size].map fun w => (s, w)

def Need.made (T : Types) (keys : Array SKey) (gargs : List GArg) (p : Place) (x : Need) : Made :=
  match x.raw with
  | .index _ => { hard := [⟨.index, p⟩] }
  | .lanes => { hard := [⟨.index, p⟩] }
  | .walk => { soft := [⟨.index, p⟩] }
  | .range sure may =>
    { hard := .replicate sure ⟨.range, p⟩
      soft := .replicate may ⟨.range, p⟩ ++ [⟨.arith .add false .size, p⟩, ⟨.arith .sub false .size, p⟩] }
  | .arith o t => match resolve T keys gargs t with
    | none => { unknown := ["type"] }
    | some none => { unchecked := 1 }
    | some (some (s, w)) => { hard := [⟨.arith o s w, p⟩] }
  | .method os sure t => match resolve T keys gargs t with
    | none => { soft := os.flatMap fun o => everyInt.map fun x => ⟨.arith o x.1 x.2, p⟩ }
    | some none => { soft := os.map fun o => ⟨.arith o false .size, p⟩ }
    | some (some (s, w)) =>
      let rs : List Row := os.map fun o => ⟨.arith o s w, p⟩
      if sure then { hard := rs } else { soft := rs }

end Ir.Src

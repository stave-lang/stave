import IrText.Texts
set_option autoImplicit false

namespace Ir.Read

def Token.kind : Token → String
  | .op (.fixed (.flt _) _ _) | .op (.fixed (.lane _) _ _) | .op .permute => "parameter"
  | .op (.fixed (.vecMem _) _ _) => "vector-memory"
  | .op (.fixed (.sys _) _ _) => "outside"
  | .op _ => "exact"
  | _ => "end"

def known : List (String × String) :=
  vocabulary.map (fun x => (x.1, x.2.kind)) ++ refused.map fun r => ("intrinsic." ++ r, "refused")

def quotedWords (s : String) : List String :=
  ((s.splitOn "\"").zipIdx.filter fun x => x.2 % 2 == 1).map (·.1) |>.filter fun w =>
    wordAll w.toUTF8 && w != "_"

def rule (grammar : String) (name : String) : List String :=
  match (grammar.splitOn "\n").dropWhile fun l => (l.splitOn " ").head? != some name || (l.splitOn " = ").length < 2 with
  | [] => []
  | l :: ls =>
    let more := ls.takeWhile fun l => l.startsWith " "
    quotedWords (String.join (l :: more))

def grammarOps (g : String) : List String :=
  (["ValueOp", "EffectOp", "Op0", "Op1", "Op2", "Op3", "VecOp0", "VecOp1", "VecOp2", "VecOp3", "EffOp0", "EffOp2", "VecStore3",
    "TermLine"].flatMap (rule g)).eraseDups

def tableOps (t : String) : List String :=
  (t.splitOn "\n").filterMap fun l => if l.startsWith "name = " then (quotedWords l).head?.map ("intrinsic." ++ ·) else none

def sourceOps (s : String) : List String :=
  ((s.splitOn "\n").filter fun l => (l.splitOn "return \"wasm_").length > 1).flatMap fun l => (quotedWords l).map ("intrinsic." ++ ·)

def letters (s : String) : String := String.ofList ((s.toList.filter Char.isAlphanum).map Char.toLower)

def Form.spelt (w : String) : Form → Bool
  | .fixed (.prefetch _) _ _ => w.startsWith "mem.prefetch_"
  | .fixed (.cast .exact) _ _ => w == "cast"
  | .fixed o _ _ =>
    let c := letters ((((toString (repr o)).splitOn ".").getLast?).getD "")
    ["", "vec", "cast", "panic", "mem", "intrinsic"].any fun a => ["", "table", "addr"].any fun b => a ++ c ++ b == letters w
  | _ => true

def namesFaults (grammar table source : String) : List String :=
  let want := grammarOps grammar ++ tableOps table ++ sourceOps source
  let have' := known.map (·.1)
  (want.filter fun w => (have'.filter (· == w)).length != 1).map (s!"{·} is not in exactly one class") ++
  (vocabulary.filter fun x => let u := x.1.toUTF8; (Words.make[hashAll u 0 u.size]?.map (·.1)) != some u).map
    (fun x => s!"{x.1} is not found by its hash") ++
  (vocabulary.filter fun x => match x.2 with | .op f => !f.spelt x.1 | _ => false).map
    (fun x => s!"{x.1} is read as an operation of another name") ++
  (have'.filter (!want.contains ·)).map (s!"{·} is in no contract") ++
  ((rule grammar "Feature").filter (!features.contains ·)).map (s!"feature {·} is unknown") ++
  (features.filter fun f => f != "simd128" && !(rule grammar "Feature").contains f).map (s!"feature {·} is in no contract")

def layoutLine (T : Types) (t : Ty) : String :=
  let l := T.lay t
  let off := fun (x : Nat × Ty) => s!" {x.1}:t{x.2}"
  let all := fun (os : List Nat) (ts : List Ty) => String.join ((os.zip ts).map off)
  if l.align == 0 then s!"t{t} err" else
  let head := fun w => s!"t{t} {w} {l.size} {l.align}"
  match T.key t with
  | .ref _ u | .ptr _ u => head (if T.wide u then "fat" else "scalar")
  | .fn _ _ _ => head "fat"
  | .array u n => head "array" ++ s!" t{u} {(T.lay u).size} {n}"
  | .vec _ _ | .mask _ _ => head "bytes"
  | .tuple ts => head "fields" ++ all (l.offs.headD []) ts
  | .adt _ _ => match T.shape t with
    | .struct ts => head "fields" ++ all (l.offs.headD []) ts
    | .enum vs => head "enum" ++ String.join ((l.offs.zip vs).map fun x => " |" ++ all x.1 x.2)
  | _ => head "scalar"

structure Tally where
  named : Nat := 0
  placed : Nat := 0
  guessed : Nat := 0
  differ : List String := []
  free : Std.HashMap String Nat := ∅

def sameShape (T : Types) (a b : Ty) : Bool :=
  a == b || match T.key a, T.key b with
    | .fn ps r _, .fn qs s _ => ps == qs && r == s
    | _, _ => false

def Tally.one (T : Types) (w : String) (n : Tally) (x : Option Ty × (Opnd × Option Ty)) : Tally :=
  match x with
  | (some p, (.val _, some t)) =>
    if sameShape T p t then { n with named := n.named + 1 } else { n with differ := s!"{w}: t{t} where t{p} stands" :: n.differ }
  | (none, (.val _, _)) => { n with free := n.free.alter w fun k => some (k.getD 0 + 1) }
  | (some _, (.int _ _, some _)) => { n with placed := n.placed + 1 }
  | (none, (.int _ _, some _)) => { n with guessed := n.guessed + 1 }
  | (_, (.fn _, none)) => { n with free := n.free.alter (w ++ " of a function") fun k => some (k.getD 0 + 1) }
  | _ => n

def Block.vals (b : Block) (vs : Array (Option Ty)) : Array (Option Ty) :=
  b.insts.foldl (fun vs i => if i.res.isSome then vs.push i.ty else vs) (b.params.foldl (fun vs p => vs.push (some p.2)) vs)

def tally (B : Base) (M : Module) : Tally :=
  let T := M.tab.types
  let params := M.fns.map fun f => match f with | some f => f.head.params.map some | none => []
  M.fns.foldl (fun n f => match f with
    | some ⟨h, _, some bs⟩ =>
      let L : Look := ⟨T, B, params, bs.foldl (fun vs b => Block.vals b vs) #[]⟩
      let target := fun (n : Tally) (t : Target) =>
        let ps := (bs[t.blk]?.map fun b => b.params.map fun p => some p.2).getD []
        (ps.zip (t.args.map fun a => (a, L.def? a))).foldl (Tally.one T "br") n
      bs.foldl (fun n b =>
        let n := b.insts.foldl (fun n i =>
          let ps := L.places i.op i.ty i.args
          let xs := i.args.zip i.tys
          ((ps ++ List.replicate (xs.length - ps.length) none).zip xs).foldl (Tally.one T i.op.word) n) n
        match b.term with
        | .br t => target n t
        | .cbr c t f => target (target (Tally.one T "cbr" n (B.bool, (c, L.def? c))) t) f
        | .switch c cs d => target (cs.foldl (fun n x => target n x.2) (Tally.one T "switch" n (none, (c, L.def? c)))) d
        | .ret (some a) => Tally.one T "ret" n (h.ret, (a, L.def? a))
        | _ => n) n
    | _ => n) {}

structure Planted where
  refused : Nat := 0
  other : Nat := 0
  spare : Nat := 0
  missed : List String := []

def Types.same (A B : Types) : Bool := A.keys == B.keys && A.shapes == B.shapes && A.lays == B.lays

def Module.same (A B : Module) : Bool :=
  let S := A.tab
  let T := B.tab
  S.target == T.target && S.release == T.release && Types.same S.types T.types && S.decls == T.decls && S.strs == T.strs &&
  S.sites == T.sites && S.statics == T.statics && S.main == T.main && S.init == T.init && S.cell == T.cell &&
  A.level == B.level && A.fns == B.fns

def Planted.add (whole : ByteArray) (what : String) (n : Planted) (b : ByteArray) : Planted :=
  match numbered [whole, b] with
  | .ok [M, N] =>
    if !Module.same M.2 N.2 then { n with other := n.other + 1 }
    else if N.1.strs != M.1.strs then { n with spare := n.spare + 1 }
    else { n with missed := what :: n.missed }
  | _ => { n with refused := n.refused + 1 }

def cut (b : ByteArray) (i j : Nat) (w : ByteArray) : ByteArray := b.extract 0 i ++ w ++ b.extract j b.size

def splits (b : ByteArray) (c : UInt8) : List (Nat × Nat) :=
  let (xs, s) := (List.range b.size).foldl (fun (x : Array (Nat × Nat) × Nat) i =>
    if at' b i == c then (x.1.push (x.2, i + 1), i + 1) else x) (#[], 0)
  (if s < b.size then xs.push (s, b.size) else xs).toList

def turn (c : UInt8) : UInt8 :=
  if c == 57 then 48 else if c == 122 then 97 else if c == 90 then 65 else if c == 32 then 33 else c + 1

def every {α : Type} (step : Nat) (xs : List α) : List α := (xs.zipIdx.filter fun x => x.2 % step == 0).map (·.1)

def plant (b : ByteArray) (step : Nat) : Planted :=
  let n := (List.range (b.size / step)).foldl (fun n k =>
    let i := k * step
    let n := n.add b s!"byte {i} turned" (cut b i (i + 1) ⟨#[turn (at' b i)]⟩)
    n.add b s!"byte {i} dropped" (cut b i (i + 1) ∅)) {}
  let n := (every step (splits b 32)).foldl (fun n x => n.add b s!"word at {x.1} dropped" (cut b x.1 x.2 ∅)) n
  let ls := every step (splits b 10)
  let n := ls.foldl (fun n x => n.add b s!"line at {x.1} dropped" (cut b x.1 x.2 ∅)) n
  let n := ls.foldl (fun n x => n.add b s!"line at {x.1} twice" (cut b x.1 x.1 (b.extract x.1 x.2))) n
  (every step ((splits b 10).zip (splits b 10).tail)).foldl (fun n x =>
    if b.extract x.1.1 x.1.2 == b.extract x.2.1 x.2.2 then n
    else n.add b s!"line at {x.1.1} after the next" (cut b x.1.1 x.2.2 (b.extract x.2.1 x.2.2 ++ b.extract x.1.1 x.1.2))) n

end Ir.Read

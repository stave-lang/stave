import IrRun.Home
set_option autoImplicit false

namespace Ir

def codeBase : Nat := 0x400000
def dataBase : Nat := 0x10000000
def stackTop : Nat := 0x7ffe00000000
def heapBase : Nat := 0x7f0000000000

def codeAt (n : Nat) (a : Word) : Option FnId :=
  let k := a.toNat - codeBase
  if codeBase ≤ a.toNat && k % 16 == 0 && k / 16 < n then some (k / 16) else none

def aligned (n a : Nat) : Nat := (n + a - 1) / a * a

def spread (cur : Nat) (ls : List (Nat × Nat)) : Array Word × Nat :=
  ls.foldl (fun p l => let a := aligned p.2 (max 16 l.2); (p.1.push (BitVec.ofNat 64 a), a + max 1 l.1 + 1)) (#[], cur)

structure Names where
  ix : Std.TreeMap (List Nat) Nat
  all : Array (List UInt8)

def Names.add (n : Names) (s : List UInt8) : Names × Nat :=
  let k := s.map UInt8.toNat
  match n.ix[k]? with
  | some i => (n, i)
  | none => (⟨n.ix.insert k n.all.size, n.all.push s⟩, n.all.size)

def words (ws : List Nat) : List UInt8 := ws.flatMap (bytes 8)

def initialStack (sp : Nat) (args env : List (List UInt8)) : List UInt8 :=
  let strs := (args ++ env).map (· ++ [0]) ++ [List.replicate 16 7]
  let head := 8 * (1 + args.length + 1 + env.length + 1 + 6)
  let at_ := strs.foldl (fun p s => (p.1.push p.2, p.2 + s.length)) ((#[] : Array Nat), sp + head) |>.1
  words ([args.length] ++ (at_.toList.take args.length) ++ [0] ++ ((at_.toList.drop args.length).take env.length) ++ [0] ++
    [6, 4096, 25, at_.toList.getLastD 0, 0, 0]) ++ strs.flatten

structure Params where
  pure : Types → Op → List Key → List Val → Raw
  trap : Types → Op → List Key → List Val → Option TrapKind
  other : Val → Nat → Nat → Raw

def Setting.make (B : Tables) (fns : Nat) (P : Params) (args env : List (List UInt8)) : Setting × Nat :=
  let (names, file, fn) := B.sites.foldl (fun (n, file, fn) s =>
    let (n, i) := n.add s.file
    let (n, j) := n.add s.fn
    (n, file.push i, fn.push j)) ((⟨∅, #[]⟩ : Names), (#[] : Array Nat), (#[] : Array Nat))
  let (st, c) := spread dataBase (B.statics.toList.map fun s => ((B.types.lay s.ty).size, (B.types.lay s.ty).align))
  let (nm, c) := spread c (names.all.toList.map fun s => (s.length, 1))
  let (tb, c) := spread c [(8 + 32 * B.sites.size, 8), (24, 8)]
  let (sr, c) := spread c (B.strs.toList.map fun s => (s.length, 1))
  let (ex, _) := spread c [(8, 8), (0, 16)]
  let sp := (ex.getD 1 0).toNat
  let F : Fixed := {
    fnAddr := fun f => BitVec.ofNat 64 (codeBase + 16 * f)
    fnAt := codeAt fns
    strAddr := fun i => sr.getD i 0
    staticAddr := fun i => st.getD i 0
    table := fun
      | .site => tb.getD 0 0
      | .stack => tb.getD 1 0
      | .pc => ex.getD 0 0
      | .gpu => 0
      | .mainAddr => 0x300000
      | .signalHandler => 0x300010
      | .threadStart => 0x300020
    pure := P.pure B.types
    trap := P.trap B.types
    other := P.other }
  (⟨F, nm.zip names.all, file, fn,
    [⟨ex.getD 0 0, .text, List.replicate 8 0⟩, ⟨ex.getD 1 0, .heap, initialStack sp args env⟩]⟩, sp)

end Ir

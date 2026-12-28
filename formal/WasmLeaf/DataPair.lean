import WasmLeaf.Data

set_option autoImplicit false

namespace WasmLeaf.Pair

open Ir (FnId Opnd)

def opndFns : Opnd → List FnId | .fn f => [f] | _ => []
def opndStrs : Opnd → List Nat | .str s => [s] | _ => []

def targetOpnds (t : Ir.Target) : List Opnd := t.args

def termOpnds : Ir.Term → List Opnd
  | .br t => targetOpnds t
  | .cbr c t f => c :: targetOpnds t ++ targetOpnds f
  | .switch c cs d => c :: cs.flatMap (fun p => targetOpnds p.2) ++ targetOpnds d
  | .ret (some o) => [o]
  | .ret none | .unreachable => []

def blockOpnds (b : Ir.Block) : List Opnd := b.insts.toList.flatMap (·.args) ++ termOpnds b.term

def opFns (init : Option FnId) : Ir.Op → List FnId
  | .fnMake f | .call f => [f]
  | .cpuInit => init.toList
  | _ => []

def fnsOf (M : Ir.Module) (f : FnId) : List FnId :=
  ((M.body? f).getD #[]).toList.flatMap fun b =>
    b.insts.toList.flatMap (fun i => opFns M.tab.init i.op) ++ (blockOpnds b).flatMap opndFns

def strsOf (M : Ir.Module) (f : FnId) : List Nat :=
  ((M.body? f).getD #[]).toList.flatMap fun b => (blockOpnds b).flatMap opndStrs

def staticsOf (M : Ir.Module) (f : FnId) : List Nat :=
  ((M.body? f).getD #[]).toList.flatMap fun b => b.insts.toList.filterMap fun i =>
    match i.op with | .staticAddr k => some k | _ => none

def closure (size : Nat) (next : Nat → List Nat) (roots : List Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate size false
  let mut work := roots
  for _ in [0:size + 1] do
    let mut more : List Nat := []
    for x in work do
      if seen.getD x true then continue
      seen := seen.setIfInBounds x true
      more := next x ++ more
    if more.isEmpty then break
    work := more
  return seen

def handlerPath : String := "runtime.panic.trap"

def named (M : Ir.Module) (p : String) : Option FnId :=
  (List.range M.fns.size).find? fun f => (M.head? f).any fun h => h.path == p && h.hasBody

def reached (M : Ir.Module) : Array Bool :=
  let out := (List.range M.fns.size).filter fun f => (M.head? f).any fun h => h.symbol.isSome && h.hasBody
  closure M.fns.size (fnsOf M) (M.tab.main.toList ++ (named M handlerPath).toList ++ out)

inductive Role | body (f : FnId) | export (path : String) | thunk (path : String) | helper (name : String) | lost (why : String)
deriving Repr

structure Pairs where
  roles : Array Role
  fn : Array (Option Nat)

def textOf (n : List UInt8) : String := (String.fromUTF8? ⟨n.toArray⟩).getD "?"

def less : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && less as bs)

def pair (M : Ir.Module) (N : Wasm.Module) : Pairs := Id.run do
  let live := reached M
  let names := N.names.getD []
  let mut byPath : Std.TreeMap String (Array FnId) := ∅
  for f in [0:M.fns.size] do
    if let some h := M.head? f then
      if h.hasBody then byPath := byPath.insert h.path ((byPath.getD h.path #[]).push f)
  let mut byName : Std.TreeMap String (Array Nat) := ∅
  for n in names do
    byName := byName.insert (textOf n.name) ((byName.getD (textOf n.name) #[]).push n.index)
  let first := N.imports.size
  let mut roles := Array.replicate (first + N.code.size) (Role.lost "no name")
  let mut fn : Array (Option Nat) := Array.replicate M.fns.size none
  for (p, ws) in byName do
    match byPath[p]? with
    | none =>
      let r := match p.splitOn "#" with
        | [q, "export"] => Role.export q
        | [q, "thunk"] => Role.thunk q
        | _ => if p == "_start" || p.startsWith "__stave_" then Role.helper p else Role.lost s!"no function {p} in the IR"
      for w in ws do roles := roles.setIfInBounds w r
    | some all =>
      let fs := if all.size == ws.size then all else all.filter (live.getD · false)
      let fs := fs.qsort fun a b =>
        let x := ((M.head? a).map (·.name.id)).getD []
        let y := ((M.head? b).map (·.name.id)).getD []
        less x y || (x == y && a < b)
      if fs.size == ws.size then
        for (w, f) in ws.zip fs do
          roles := roles.setIfInBounds w (.body f)
          fn := fn.setIfInBounds f (some w)
      else
        for w in ws do roles := roles.setIfInBounds w (.lost s!"{ws.size} functions {p} in the wasm, {fs.size} reachable in the IR")
  return ⟨roles, fn⟩

def up (n a : Nat) : Nat := if a ≤ 1 then n else (n + a - 1) / a * a

structure Laid where
  strs : Array (Option Nat)
  statics : Array (Option Nat)
  site : Nat
  stop : Nat

def lay (M : Ir.Module) (base : Nat) (fs : List FnId) : Laid := Id.run do
  let T := M.tab
  let live := closure T.statics.size (fun i => ((T.statics[i]?).map fun s =>
    s.refs.filterMap fun r => match r.target with | .inr k => some k | .inl _ => none).getD []) (fs.flatMap (staticsOf M))
  let mut str := Array.replicate T.strs.size false
  for f in fs do
    for s in strsOf M f do str := str.setIfInBounds s true
  for i in [0:T.statics.size] do
    if live.getD i false then
      for r in ((T.statics[i]?).map (·.refs)).getD [] do
        if let .inl s := r.target then str := str.setIfInBounds s true
  let mut c := 0
  let mut strs : Array (Option Nat) := #[]
  for i in [0:T.strs.size] do
    if str.getD i false then
      strs := strs.push (some (base + c))
      c := c + max 1 (T.strs.getD i []).length
    else strs := strs.push none
  c := up c 8
  let site := base + c
  c := c + 8
  let mut statics : Array (Option Nat) := #[]
  for i in [0:T.statics.size] do
    match live.getD i false, T.statics[i]? with
    | true, some s =>
      let l := T.types.lay s.ty
      c := up c (min 65536 (max 1 l.align))
      statics := statics.push (some (base + c))
      c := c + max 1 l.size
    | _, _ => statics := statics.push none
  return ⟨strs, statics, site, base + c⟩

def prologue (c : Array Wasm.Instr) : Option Nat :=
  match (c.extract 0 9).toList with
  | [.globalGet 0, .i32Const a, .intRel .i32 .ltU, .globalGet 0, .i32Const b, .intBin .i32 .sub, .localTee _, .i32Const _,
      .intRel .i32 .ltU] => if a = b then some a.toNat else none
  | _ => none

def directFns (M : Ir.Module) (f : FnId) : List FnId :=
  ((M.body? f).getD #[]).toList.flatMap fun b => b.insts.toList.flatMap fun i =>
    match i.op, i.args with
    | .call g, _ => [g]
    | .callInd, .fn g :: _ => [g]
    | _, _ => []

def panics (M : Ir.Module) : Array Bool := closure M.fns.size (directFns M) (named M handlerPath).toList

def lowFloor : Nat := 0x1000

def highFloor : Nat := 0x1400

def areaMost (T : Ir.Types) (t : Ir.Ty) : Nat :=
  match shape T t with
  | .area | .pair => (T.lay t).size + (T.lay t).align + 8
  | _ => 0

def frameMost (M : Ir.Module) (f : FnId) : Nat :=
  let T := M.tab.types
  ((M.body? f).getD #[]).foldl (fun n b =>
    b.insts.foldl (fun n i => n + match i.op with
      | .slot => (T.lay (T.pointee (i.ty.getD 0))).size + 2 * (T.lay (T.pointee (i.ty.getD 0))).align + 1
      | _ => 2 * (i.ty.map (areaMost T)).getD 0) (n + 2 * (b.params.map fun p => areaMost T p.2).sum)) 160

def heapOps (M : Ir.Module) (f : FnId) : Nat :=
  ((M.body? f).getD #[]).foldl (fun n b => b.insts.foldl (fun n i => if i.op = .sys .wasmHeapBase then n + 1 else n) n) 0

def asksIn (M : Ir.Module) (heap : Nat) (r : Role) (b : Wasm.Body) : List (Nat × Ir.Ask) :=
  let at_ (p : Wasm.Instr → Bool) : List Nat := (List.range b.code.size).filter fun pc => (b.code[pc]?).any p
  let size := (at_ (· == .memorySize)).map (·, Ir.Ask.sys .wasmMemorySize)
  let grow := (at_ (· == .memoryGrow)).map (·, Ir.Ask.sys .wasmMemoryGrow)
  let base := match r with
    | .body f =>
      let ps := at_ (· == .i64Const (BitVec.ofNat 64 heap))
      if ps.length = heapOps M f then ps.map (·, Ir.Ask.sys .wasmHeapBase) else []
    | _ => []
  size ++ grow ++ base

abbrev Sites := Nat → Nat → Option (Ir.TrapKind × Option Nat)

def Sites.clean (s : Sites) : Sites := fun w pc => match s w pc with
  | some (.stackOverflow, none) => none
  | x => x

theorem Sites.clean_named (s : Sites) (w pc : Nat) : s.clean w pc ≠ some (.stackOverflow, none) := by
  unfold Sites.clean
  split
  · nofun
  · rename_i h; exact h

def calls? (N : Wasm.Module) (w : Nat) (b : Wasm.Body) : Option (List Nat) :=
  match N.sig? w with
  | some t => match b.code.toList.reverse with
    | .end_ :: .call f :: rest =>
      if rest.reverse = (List.range (t.params.length - 1)).map .localGet then some [f] else none
    | _ => none
  | none => none

def reachesFn (N : Wasm.Module) (fn : Array (Option Nat)) (f : FnId) (w : Nat) : Bool :=
  match fn.getD f none with
  | none => false
  | some v => v == w || ((N.body? w).bind (calls? N w)) == some [v]

def slotsOf (N : Wasm.Module) (fn : Array (Option Nat)) (roles : Array Role) (M : Ir.Module) : Array (Option Nat) := Id.run do
  let mut out : Array (Option Nat) := Array.replicate M.fns.size none
  let mut twice : List FnId := []
  for k in [1:N.tableSize] do
    if let some w := N.slot k then
      let f? := match roles.getD w (.lost "") with
        | .body f => some f
        | .thunk _ => (List.range M.fns.size).find? fun f => reachesFn N fn f w
        | _ => none
      if let some f := f? then
        if (out.getD f none).isSome then twice := f :: twice
        out := out.setIfInBounds f (some k)
  for f in twice do out := out.setIfInBounds f none
  return out

structure Found where
  prog : Prog
  pairs : Pairs
  laid : Laid

def find (M : Ir.Module) (N : Wasm.Module) (sites : Sites) (pick : Wasm.State → Wasm.Value)
    (limit : Nat) : Found :=
  let p := pair M N
  let hi := match N.globals with
    | g :: _ => match g.init with | .i32Const v => v.toNat | _ => 0
    | [] => 0
  let base := match N.data with | d :: _ => d.offset.toNat | [] => hi
  let l := lay M base ((List.range M.fns.size).filter fun f => (p.fn.getD f none).isSome)
  let slots := slotsOf N p.fn p.roles M
  let first := N.imports.size
  let low := panics M
  let needs := (List.range N.code.size).toArray.map fun k =>
    let n := (prologue (N.code.getD k ⟨[], #[]⟩).code).getD 0
    match p.roles.getD (first + k) (.lost "") with
    | .body f => if p.fn.getD f none = some (first + k) ∧ n ≤ frameMost M f then n else 0
    | _ => 0
  let asks := (List.range N.code.size).toArray.map fun k =>
    asksIn M (up l.stop 65536) (p.roles.getD (first + k) (.lost "")) (N.code.getD k ⟨[], #[]⟩)
  { prog := {
      mod := N
      fn := fun f => p.fn.getD f none
      lo := lowFloor
      hi := hi
      floor := fun w => match p.roles.getD w (.lost "") with
        | .body f => if low.getD f false then lowFloor else highFloor
        | _ => highFloor
      need := fun w => if w < first then 0 else needs.getD (w - first) 0
      handler := (named M handlerPath).bind fun f => p.fn.getD f none
      siteAt := sites.clean
      asks := fun w pc => if w < first then none else (asks.getD (w - first) []).lookup pc
      strs := fun i => l.strs.getD i none
      statics := fun i => l.statics.getD i none
      slots := fun f => slots.getD f none
      tables := fun t => match t with | .site => some l.site | _ => none
      pick := pick
      limit := limit }
    pairs := p
    laid := l }

theorem find_ok {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {pick : Wasm.State → Wasm.Value} {limit : Nat}
    (hs : stackOk (find M N sites pick limit).prog = true)
    (hp : ∀ a k, Wasm.step N a = .ask .number k → (k (pick a)).isSome = true) : (find M N sites pick limit).prog.Ok := by
  simp only [stackOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩ := hs
  refine ⟨h1, Nat.lt_of_lt_of_eq (by decide : 0 < lowFloor) rfl, fun w => ?_, h3, Sites.clean_named sites, hp⟩
  unfold find
  dsimp only
  split
  · split <;> decide
  · decide

theorem find_room (M : Ir.Module) (N : Wasm.Module) (sites : Sites) (pick : Wasm.State → Wasm.Value) (limit w : Nat) :
    (find M N sites pick limit).prog.floor w ≤ highFloor ∧ ((find M N sites pick limit).prog.need w = 0 ∨
      ∃ f, (find M N sites pick limit).prog.fn f = some w ∧ (find M N sites pick limit).prog.need w ≤ frameMost M f) := by
  unfold find
  dsimp only
  refine ⟨?_, ?_⟩
  · split
    · split <;> decide
    · decide
  · by_cases hw : w < N.imports.size
    · rw [ite_eq_left hw]; exact .inl rfl
    rw [ite_eq_right hw, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases hk : (List.range N.code.size).toArray[w - N.imports.size]? with
    | none => exact .inl rfl
    | some k =>
      have hk : N.imports.size + k = w := by
        rw [List.getElem?_toArray] at hk
        obtain ⟨_, hk⟩ := List.getElem?_eq_some_iff.mp hk
        rw [List.getElem_range] at hk
        omega
      simp only [Option.map_some, Option.getD_some, hk]
      split
      · rename_i f _
        split
        · rename_i h; exact .inr ⟨f, h.1, h.2⟩
        · exact .inl rfl
      · exact .inl rfl

inductive DataFault
  | outside | small | large | order | piece (kind : String) (at_ : Nat) | ref (static : Nat)
deriving Repr

def firstBad (g : Wasm.Memory) (ps : List Ir.Piece) : Option Ir.Piece := ps.find? fun p => !holds g p

def dataFault (P : Prog) (T : Ir.Tables) : Option DataFault :=
  let g := P.mod.memory0
  let ps := pieces P T
  if !P.mod.dataInside then some .outside
  else if g.size < P.hi then some .small
  else if 2 ^ 32 < g.size then some .large
  else match firstBad g ps with
    | some p => some (.piece (toString (repr p.kind)) p.base.toNat)
    | none => match T.statics.toList.zipIdx.find? fun s => !((P.statics s.2).isNone || knows P s.1) with
      | some s => some (.ref s.2)
      | none => if Ir.ordered P.hi ps then none else some .order

end WasmLeaf.Pair

import A64Safe.UbText
import A64Safe.UbDrop

set_option autoImplicit false

namespace A64Safe.Ub.Row

open A64 A64Run A64Safe.Ub A64Safe.Ub.Find A64Safe.Ub.Task A64Safe.Ub.Text

def limitStack : Nat := 1048576

def gpOf (r : Req) (k : Nat) : Option Nat :=
  let l := (r.args.take k).filter fun a => match a with | .d | .s => false | _ => true
  match r.args[k]? with
  | some .d | some .s | none => none
  | _ => if l.length < 8 then some l.length else none

def ptrArgs (r : Req) : List (Nat × Nat) :=
  r.args.zipIdx.filterMap fun (a, k) => match a with | .p _ al _ _ => (gpOf r k).map (·, al) | _ => none

def Req.goneAt (r : Req) : List Nat :=
  (r.code.zipIdx.filter fun (s, _) => match s with | .call k => ((r.callees[k]?).map (·.gone)).getD false | _ => false).map (·.2)

def printers : List (String × Nat) := [("printf", 0), ("fprintf", 1), ("dprintf", 1), ("sprintf", 1), ("snprintf", 2)]

def calleeOf (r : Req) : Slot → Option Task.Callee
  | .call k | .tail k => some (r.callees.getD k { name := "?" })
  | .word w => match decode w with | some (.blr _) => some { name := "?" } | _ => none
  | _ => none

partial def reachP (e : List (Nat × Nat)) (work seen : List Nat) : List Nat :=
  match work with
  | [] => seen
  | i :: t => if seen.contains i then reachP e t seen else reachP e ((e.filter (·.1 == i)).map (·.2) ++ t) (i :: seen)

def makersOf (r : Req) : List (Nat × Maker) :=
  let e := edges r.code
  r.code.zipIdx.filterMap fun (s, i) => match s with
    | .call k => match (r.callees[k]?).map (·.name) with
      | some "malloc" => some (i, .fresh)
      | some "calloc" => some (i, .zero)
      | some "realloc" => some (i, .grow)
      | _ => none
    | _ => none
    |>.bind fun q => if (reachP e [q.1 + 1] []).contains q.1 then none else some q

def copiesOf (r : Req) : List (Nat × Maker) :=
  r.code.zipIdx.filterMap fun (s, i) => match s with
    | .call k => match (r.callees[k]?).map (·.name) with
      | some "memcpy" | some "memmove" | some "memset" => some (i, .copy)
      | _ => none
    | _ => none

def newKey (i : Nat) : Nat := 100000 + i

def cfg0 (r : Req) (loads : List (Nat × Nat × Nat)) : Cfg :=
  { code := r.code, D := 65536
    al := (ptrArgs r).filterMap (fun (k, a) => if a > 1 then some (4 * k + 2, a, 0) else none) ++ r.syms.filterMap (fun y => if y.al > 1 then some (4 * y.k, y.al, y.off % y.al) else none) ++ (makersOf r).map (fun q => (4 * newKey q.1, 16, 0))
    news := (makersOf r).map fun q => (q.1, newKey q.1)
    ptrs := (ptrArgs r).map (·.1), loads := loads, gone := Req.goneAt r }

def baseOf : Slot → Option Reg
  | .word w =>
    if (sizeW w).isSome then some (w.extractLsb' 5 5) else none
  | .loadD _ rn _ | .loadQ _ rn _ | .memLo _ _ rn _ | .gotLo _ rn _ _ => some rn
  | _ => none

def plainLoad (sl : Slot) (r : Nat) : Bool :=
  match sl with
  | .word w => match decode w with
    | some (.ldr .x rt _) => rt.toNat == r
    | some (.ldp .x a b _) => a.toNat == r || b.toNat == r
    | _ => false
  | .memLo (.ldr .x _ _) rt _ _ => rt.toNat == r
  | _ => false

def copies (sl : Slot) (r : Nat) : Option Nat :=
  match sl with
  | .word w => match decode w with
    | some (.addSubImm _ .x rd rn _ _) => if rd.toNat == r && rn.toNat < 31 then some rn.toNat else none
    | some (.logicReg .orr .x rd rn rm _ k) => if rd.toNat == r && rn == 31#5 && k == 0#6 then some rm.toNat else none
    | some (.addSubReg _ .x rd rn _ _ _) => if rd.toNat == r then some rn.toNat else none
    | some (.addSubExt _ .x rd rn _ _ _) => if rd.toNat == r && rn.toNat < 31 then some rn.toNat else none
    | _ => none
  | _ => none

def destOf (sl : Slot) : List Nat :=
  match sl with
  | .word w => match decode w with
    | some (.str _ _ _) | some (.stp _ _ _ _) => []
    | some (.ldp _ a b _) => [a.toNat, b.toNat]
    | some (.b _) | some (.bCond _ _) | some (.cbz ..) | some (.cbnz ..) | some (.tbz ..) | some (.tbnz ..) => []
    | some _ => [(w.extractLsb' 0 5).toNat]
    | none => []
  | .page rd _ | .addLo rd _ _ | .adrAt rd _ | .tls _ rd _ _ => [rd.toNat]
  | .memLo (.ldr ..) rt _ _ => [rt.toNat]
  | .litAt _ rt _ | .gotLo rt .. => [rt.toNat]
  | .call _ => List.range 19 ++ [30]
  | _ => []

partial def origin (c : Cfg) (seen : Array (Nat × St)) (i r : Nat) (fuel : Nat) : Option (Nat × Nat) := Id.run do
  if fuel == 0 then return none
  let some at_i := seen.findIdx? (·.1 == i) | return none
  let mut k := at_i
  while k > 0 do
    k := k - 1
    let (j, A) := seen[k]!
    let sl := (c.code[j]?).getD (.word 0#32)
    if isCall sl && r < 19 then return if r == 0 then some (j, 0) else none
    if (destOf sl).contains r then
      if let some q := copies sl r then return origin c seen j q (fuel - 1)
      if plainLoad sl r then
        let a := (accs c.al A sl).head?
        match a with
        | some y =>
          if y.a.root != .sp then return some (j, r)
          let o := y.a.lo
          for (q, B) in seen do
            let sq := (c.code[q]?).getD (.word 0#32)
            for z in accs c.al B sq do
              if z.st && z.a.root == .sp && z.a.lo == o && z.a.hi == o then
                for t in storesOf sq do
                  if t.toNat < 31 then
                    if let some x := origin c seen q t.toNat (fuel - 1) then return some x
          return none
        | none => return none
      return none
  return none

structure Proof where
  rd : Ready
  K : Kinds
  weak : Nat := 16
  why : List (String × String) := []

def unaligned (c : Cfg) (q : Nat) (seen : Array (Nat × St)) : List (Nat × Nat) :=
  (seen.toList.flatMap fun (i, A) => match c.code[i]? with
    | some sl => (accs c.al A sl).filterMap fun y => if dvdA c.al (need q y.n) y.a then none else some (i, need q y.n)
    | none => []).eraseDups

partial def solveAll (r : Req) (loads : List (Nat × Nat × Nat)) (n : Nat) (flat : Bool := false) : Except Nat Ready :=
  match ready (cfg0 r loads) 24 flat with
  | .error (i, _) => .error i
  | .ok rd =>
    if n == 0 then .ok rd
    else
      let bad := unaligned rd.c 16 rd.fix.seen
      let more := bad.filterMap fun (i, m) => do
        let sl ← rd.c.code[i]?
        let b ← baseOf sl
        if b == 31#5 then none
        else
          let (j, q) ← origin rd.c rd.fix.seen i b.toNat 10
          let sj ← rd.c.code[j]?
          let m := if isCall sj then (match sj with | .call k => if allocs.contains ((r.callees[k]?).map (·.name) |>.getD "") then 16 else min m 8 | _ => min m 8) else min m 8
          if (makersOf r).any (·.1 == j) || loads.any fun (a, b, m') => a == j && b == q && m' ≥ m then none else some (j, q, m)
      if more.isEmpty then .ok rd
      else
        let loads' := more.foldl (fun l (j, q, m) => if l.any fun (a, b, m') => a == j && b == q && m' ≥ m then l else (l.filter fun (a, b, _) => !(a == j && b == q)) ++ [(j, q, m)]) loads
        match solveAll r loads' (n - 1) flat with
        | .ok x => .ok x
        | .error _ => .ok rd

def libc : List (String × List Nat) :=
  [("strlen", []), ("strcmp", []), ("strncmp", []), ("memcmp", []), ("strchr", []), ("printf", []), ("puts", []), ("memcpy", [0]), ("memmove", [0]), ("memset", [0]), ("strcpy", [0]), ("strncpy", [0]),
   ("snprintf", [0]), ("sprintf", [0]), ("strcat", [0]), ("free", []), ("malloc", []), ("calloc", []), ("realloc", []), ("abort", []), ("exit", []), ("__stack_chk_fail", [])]

def isConst (r : Req) (t : Root) : Bool := match t with
  | .dat n => if n % 4 == 0 then (r.syms.any fun y => y.k == n / 4 && !y.wr) else if n % 4 == 1 then true else false
  | _ => false

def hull (l : List (Root × Int × Int)) : List (Root × Int × Int) :=
  l.foldl (fun acc (t, lo, hi) => match acc.find? (·.1 == t) with
    | some (_, a, b) => (t, min a lo, max b hi) :: acc.filter (·.1 != t)
    | none => acc ++ [(t, lo, hi)]) []

def storePlan (r : Req) (c : Cfg) (seen : Array (Nat × St)) (gone : Option Nat) : Except String (List (Root × Int × Int) × List String) := Id.run do
  let mut os : List (Root × Int × Int) := []
  let mut as : List String := []
  let mut leak := if gone.isSome then "the address of a constant is merged with another value" else ""
  let mut free := false
  for (i, A) in seen do
    let some sl := c.code[i]? | continue
    for y in accs c.al A sl do
      if y.st then
        if isConst r y.a.root then return .error s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}: the write may reach a constant"
        os := hull ((y.a.root, y.a.lo, y.a.hi + y.len) :: os)
        if y.a.root == .num then free := true
      else if isConst r y.a.root && y.len ≥ 8 then leak := "a pointer is read from a constant table"
    for q in storesOf sl do
      if q.toNat < 31 && isConst r (at_ A.x q.toNat).root then leak := "the address of a constant is stored"
    if let .word w := sl then
      if let some j := decode w then
        for q in Find.readsOf j do
          if q.toNat < 31 && isConst r (at_ A.x q.toNat).root && !isMov w then
            match c.next i A with
            | some ((_, B) :: _) => let rd := (w.extractLsb' 0 5).toNat; if rd < 31 && !isConst r (at_ B.x rd).root then leak := "the address of a constant is mixed with another value"
            | _ => pure ()
    if let some cal := calleeOf r sl then
      let wr : Option (List Nat) := if cal.calm then some [] else (libc.find? (·.1 == cal.name)).map (·.2)
      for q in List.range 8 do
        if isConst r (at_ A.x q).root then
          match wr with
          | some l => if l.contains q then return .error s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}: {cal.name} writes to a constant"
          | none => return .error s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}: {cal.name} gets the address of a constant and may write"
  if free then
    if leak != "" then return .error s!"a write goes through a loaded or computed address, and {leak}"
    as := as ++ ["loaded_writable"]
  if os.any fun (t, _) => match t with | .dat n => n % 4 == 2 | _ => false then as := as ++ ["args_writable"]
  let big (t : Root) (lo hi : Int) : Bool := match t with
    | .sp => lo < -(c.D : Int) || hi > 0
    | .dat n => n % 4 == 0 && match r.syms.find? (fun y => 4 * y.k == n) with | some y => lo + y.off < 0 || hi + y.off > y.size | none => true
    | .num => false
  if os.any fun (t, lo, hi) => big t lo hi then as := as ++ ["in_bounds"]
  return .ok (os, as)

def hexN (n : Nat) : String := "+0x" ++ String.ofList (Nat.toDigits 16 n)

def gotU (r : Req) : List String := if r.code.any isGot then ["got:fixed"] else []

def assume (l : List String) : String := let l := (l.filter (· != "")).eraseDups; if l.isEmpty then "" else s!"; [assume {" ".intercalate l}]"

def rowT (r : Req) (addr kind verdict theoremN detail : String) : String := "\t".intercalate [r.name, addr, kind, verdict, theoremN, detail] ++ "\n"

def callNames (r : Req) : List String :=
  (r.code.filterMap fun s => match s with
    | .call k | .tail k => (r.callees[k]?).map fun c => "callee:" ++ c.name
    | .word w => match decode w with | some (.blr _) => some "callee:pointer" | _ => none
    | _ => none).eraseDups

def bareOwn (a : AV) : Bool := a.root == .sp

def reach (a : AV) (len : Int := 0) : Option (Root × Int × Int) :=
  let o := (a.root, a.lo, a.hi + len)
  match a.root with
  | .num => if 0 ≤ a.lo ∧ a.hi < 4294967296 then some o else none
  | _ => if -big ≤ a.lo ∧ a.hi ≤ big then some o else none

def stray (r : Req) (c : Cfg) (o : Root × Int × Int) : Bool :=
  let (t, lo, hi) := o
  let still := lo == 0 && hi == 0
  match t with
  | .sp => lo < -(c.D : Int) || hi > 0
  | .num => false
  | .dat n => match n % 4 with
    | 0 => match r.syms.find? (·.k == n / 4) with
      | some y => lo + y.off < 0 || hi + y.off > y.size
      | none => !still
    | 2 => !still
    | _ => true

def strays (r : Req) (c : Cfg) (os : List (Root × Int × Int)) (name : String := "in_bounds") : List String :=
  (if os.any (stray r c) then [name] else []) ++ if os.any fun (t, lo, hi) => t == .num && lo != hi then ["stack:high"] else []

def pointed (c : Cfg) (t : Root) : Bool := match t with
  | .num => false
  | .sp => true
  | .dat n => n % 4 == 0 || n % 4 == 2 && c.ptrs.contains (n / 4)

def origins (os : List (Root × Int × Int)) : String := list (fun (t, lo, hi) => s!"({root t}, {int lo}, {int hi})") os

def livePlan (r : Req) (c : Cfg) (seen : Array (Nat × St)) (gone : Option Nat) : Except String (List Nat × List (Root × Int × Int) × List String) := Id.run do
  let ptr := r.ret == "p"
  let far (a : AV) : Option (Root × Int × Int) := if a.root == .sp then none else reach a
  let mut L : List Nat := []
  let mut os : List (Root × Int × Int) := []
  let mut vs : List (Root × Int × Int) := []
  let mut mixed := match gone with | some i => s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}" | none => ""
  let mut kept := false
  let mut wide := false
  for (i, A) in seen do
    let some sl := c.code[i]? | continue
    let l := accs c.al A sl
    let at_i := s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}"
    for y in l do
      if !(pushS sl || (ownA y.a && ownA A.sp && decide (A.sp.hi ≤ y.a.lo))) then
        if let some o := far y.a then os := hull (o :: os)
        else if y.a.root == .sp then return .error s!"{at_i}: the access may lie below the stack pointer" else L := i :: L
      if let .word w := sl then
        if (decode w).isNone && y.st && y.a.root != .sp then wide := true
    for q in keepS sl do
      let v := valA A q.toNat
      let own := l.all (inA c.D)
      if own && v.root == .sp && q.toNat != 29 then kept := true
      if !own then
        if let some o := far v then vs := hull (o :: vs)
        else if v.root == .sp then return .error s!"{at_i}: the address of a local variable is stored outside the frame" else L := i :: L
    if ptr && retS sl then
      if let some o := far (at_ A.x 0) then vs := hull (o :: vs)
      else if (at_ A.x 0).root == .sp then return .error s!"{at_i}: the function returns the address of its own local variable" else L := i :: L
    if let .word w := sl then
      if let some j := decode w then
        for q in Find.readsOf j do
          if q.toNat < 31 && (at_ A.x q.toNat).root == .sp && !isMov w then
            match c.next i A with
            | some ((_, B) :: _) => let rd := (w.extractLsb' 0 5).toNat; if rd < 31 && (at_ B.x rd).root != .sp then mixed := at_i
            | _ => pure ()
  L := L.eraseDups
  if !L.isEmpty && mixed != "" then return .error s!"{mixed}: the address of a local variable is mixed with another value"
  if !L.isEmpty && kept then return .error "the frame holds the address of a local variable, and a value of unknown origin is used as an address or leaves the function"
  if kept && wide then return .error "the frame holds the address of a local variable, and a wide register is stored outside the frame"
  return .ok (L, hull (vs ++ os), strays r c os ++ strays r c vs "made_in_bounds")

def maskArgs (r : Req) : Nat :=
  let g := (r.args.filter fun a => match a with | .d | .s => false | _ => true).length
  let f := (r.args.filter fun a => match a with | .d | .s => true | _ => false).length
  bits (List.range (min g 8) ++ (List.range (min f 8)).map (32 + ·))

partial def solveSets (c : Cfg) (inv : List (Nat × St)) (m0 : Nat) (n : Nat) (ms : List (Nat × Nat)) : List (Nat × Nat) :=
  let rec run (work : List (Nat × St × Nat × Bool)) (ms : List (Nat × Nat)) (fuel : Nat) : List (Nat × Nat) :=
    match work, fuel with
    | [], _ | _, 0 => ms
    | (i, A, m, first) :: t, fuel + 1 =>
      if !first && ms.any (·.1 == i) then run t (ms.map fun q => if q.1 == i then (i, q.2 &&& m) else q) fuel
      else match c.next i A with
        | none => ms
        | some l => run (l.map (fun p => (p.1, p.2, nextS c.code i A p m, false)) ++ t) ms fuel
  let ms' := run ((0, entrySt c, m0, false) :: inv.map fun (h, A) => (h, A, ((ms.find? (·.1 == h)).map (·.2)).getD 0, true)) ms 20000
  if n == 0 || ms' == ms then ms' else solveSets c inv m0 (n - 1) ms'

def printPlan (r : Req) (c : Cfg) (seen : Array (Nat × St)) : Except String (List (Nat × Nat × Nat × Int × String)) := Id.run do
  let mut out : List (Nat × Nat × Nat × Int × String) := []
  for (i, A) in seen do
    let some sl := c.code[i]? | continue
    let some cal := calleeOf r sl | continue
    if cal.name == "?" then return .error "a call through a pointer"
    let some (_, fx) := printers.find? (·.1 == cal.name) | continue
    if out.any (·.1 == i) then continue
    let at_i := s!"+0x{String.ofList (Nat.toDigits 16 (4 * i))}"
    let v := at_ A.x fx
    let k := match v.root with | .dat n => if n % 4 == 0 then n / 4 else 0xffffff | _ => 0xffffff
    match r.syms.find? (·.k == k) with
    | some y =>
      if v.lo != v.hi || v.lo + y.off < 0 || y.wr then return .error s!"{at_i}: the format string is not one constant"
      match y.bytes with
      | none => return .error s!"{at_i}: the bytes of the format string are not known"
      | some b =>
        let t := (b.drop (v.lo + y.off).toNat).takeWhile (· != 0#8)
        if t.any (fun c => c.toNat < 9 || c.toNat > 126) then return .error s!"{at_i}: the format string has unusual characters"
        let tx := String.ofList (t.map fun c => Char.ofNat c.toNat)
        if ((wants tx.toList).bind (regsFor (fx + 1) 0)).isNone then return .error s!"{at_i}: no rule for the format string"
        out := out ++ [(i, fx, k, v.lo, tx)]
    | none => return .error s!"{at_i}: the format string is not one constant"
  return .ok out

def quoted (s : String) : String := "\"" ++ String.join (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t" else if c == '\r' then "\\r" else c.toString) ++ "\""

def tabledU (r : Req) : List String :=
  let has (f : BitVec 32 → Bool) : Bool := r.code.any fun s => match s with
    | .word w => f w
    | _ => false
  (if has tabled then ["effects:table"] else []) ++ if has widened then ["isa:wide"] else []

def precT : Arm64.FpPrec → String
  | .f16 => ".f16"
  | .f32 => ".f32"
  | .f64 => ".f64"

def factT (b : FB) : String :=
  let a := b.f
  let pair := fun (n, m, p) => s!"({n.toNat}, {m.toNat}, {precT p})"
  s!"\{ f := \{ vals := {list (fun (r, p, v) => s!"({r.toNat}, {precT p}, {v.toNat}#64)") a.vals}, rng := {list (fun (r, p, lo, hi) => s!"({r.toNat}, {precT p}, {int lo}, {int hi})") a.rng}, " ++
  s!"cmp := {opt (fun (r, p, k) => s!"({r.toNat}, {precT p}, {int k})") a.cmp}, abs := {list (fun (r, p, z, lo, hi) => s!"({r.toNat}, {precT p}, {z}, {int lo}, {int hi})") a.abs}, nz := {list (fun r => s!"{r.toNat}") a.nz} }, " ++
  s!"pr := {opt pair b.pr}, gt := {list pair b.gt}, " ++
  s!"df := {list (fun (d, n, m, p) => s!"({d.toNat}, {n.toNat}, {m.toNat}, {precT p})") b.df}, sg := {opt (fun (d, p) => s!"({d.toNat}, {precT p})") b.sg} }"

def spansF (a : FA) : List (Reg × Arm64.FpPrec × Int × Int) := a.rng ++ a.vals.filterMap fun (r, p, v) => if nanF p v then none else some (r, p, ordF p v, ordF p v)

def joinF (a b : FB) : FB :=
  let y := spansF b.f
  { f := { vals := a.f.vals.filter b.f.vals.contains,
           rng := ((spansF a.f).filterMap fun (r, p, lo, hi) => (y.find? fun q => q.1 == r && q.2.1 == p).map fun q => (r, p, min lo q.2.2.1, max hi q.2.2.2)).eraseDups,
           cmp := if a.f.cmp == b.f.cmp then a.f.cmp else none, abs := a.f.abs.filter b.f.abs.contains, nz := a.f.nz.filter b.f.nz.contains },
    pr := if a.pr == b.pr then a.pr else none, gt := a.gt.filter b.gt.contains, df := a.df.filter b.df.contains, sg := if a.sg == b.sg then a.sg else none }

partial def gatherF (c : Cfg) (inv : List (Nat × St)) (n : Nat) (work : List (Bool × Nat × St × FB)) (acc : List (Nat × FB)) : Option (List (Nat × FB)) :=
  match n, work with
  | _, [] => some acc
  | 0, _ => none
  | n + 1, (first, i, A, a) :: rest =>
    if !first && inv.any (·.1 == i) then gatherF c inv n rest (if acc.any (·.1 == i) then acc.map fun q => if q.1 == i then (i, joinF q.2 a) else q else (i, a) :: acc)
    else match c.next i A with
      | none => none
      | some l => gatherF c inv n (l.map (fun p => (false, p.1, p.2, nextF c i A p a)) ++ rest) acc

def headsF (c : Cfg) (inv : List (Nat × St)) : List (Nat × St × FB) := Id.run do
  let none := inv.map fun (h, A) => (h, A, ({} : FB))
  let mut cur : List (Nat × FB) := []
  for _ in List.range 6 do
    match gatherF c inv 6000 ((false, 0, entrySt c, {}) :: inv.filterMap fun (h, A) => (cur.lookup h).map fun a => (true, h, A, a)) [] with
    | .none => return none
    | .some acc =>
      let nxt := inv.filterMap fun (h, _) => match cur.lookup h, acc.lookup h with
        | .some a, .some b => some (h, if leB b a then a else joinF a b)
        | .some a, .none => some (h, a)
        | .none, .some b => some (h, b)
        | .none, .none => Option.none
      if nxt == cur then return inv.map fun (h, A) => (h, A, (cur.lookup h).getD {})
      cur := nxt
  return none

def fconstsOf (r : Req) : List (Nat × BitVec 64) :=
  r.syms.filterMap fun y =>
    if y.wr then none
    else match y.bytes with
    | none => none
    | some bs =>
      let s := bs.drop y.off
      match s with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
        let v := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))
        if r.code.any fun sl => match sl with | .memLo .fldr _ _ k => k == y.k | _ => false then some (y.k, BitVec.ofNat 64 v) else none
      | _ => none

def headsFC (fc : List (Nat × BitVec 64)) (c : Cfg) (inv : List (Nat × St)) : List (Nat × St × FB) := Id.run do
  let none := inv.map fun (h, A) => (h, A, ({} : FB))
  let mut cur : List (Nat × FB) := []
  for _ in List.range 6 do
    match gatherFC fc c inv 6000 ((false, 0, entrySt c, {}) :: inv.filterMap fun (h, A) => (cur.lookup h).map fun a => (true, h, A, a)) [] with
    | .none => return none
    | .some acc =>
      let nxt := inv.filterMap fun (h, _) => match cur.lookup h, acc.lookup h with
        | .some a, .some b => some (h, if leB b a then a else joinF a b)
        | .some a, .none => some (h, a)
        | .none, .some b => some (h, b)
        | .none, .none => Option.none
      if nxt == cur then return inv.map fun (h, A) => (h, A, (cur.lookup h).getD {})
      cur := nxt
  return none
where
  gatherFC (fc : List (Nat × BitVec 64)) (c : Cfg) (inv : List (Nat × St)) (n : Nat) (work : List (Bool × Nat × St × FB)) (acc : List (Nat × FB)) : Option (List (Nat × FB)) :=
    match n, work with
    | _, [] => some acc
    | 0, _ => none
    | n + 1, (first, i, A, a) :: rest =>
      if !first && inv.any (·.1 == i) then gatherFC fc c inv n rest (if acc.any (·.1 == i) then acc.map fun q => if q.1 == i then (i, joinF q.2 a) else q else (i, a) :: acc)
      else match c.next i A with
        | none => none
        | some l => gatherFC fc c inv n (l.map (fun p => (false, p.1, p.2, nextFC fc c i A p a)) ++ rest) acc

partial def handed (r : Req) (c : Cfg) (mk : List (Nat × Maker)) : Bool :=
  let bad (i : Nat) (A : St) (a : HA) : Bool := match (c.code[i]?).bind (calleeOf r) with
    | some cal => !(cal.name == "free" || cal.name == "realloc" || cal.name == "memset") && (if cal.name == "memcpy" || cal.name == "memmove" then [1] else List.range 8).any fun q => a.1.any fun b => (at_ A.x q).root == symR b.k && !b.full
    | none => false
  let rec run (work : List (Nat × St × HA)) (fuel : Nat) : Bool :=
    match work, fuel with
    | [], _ => true
    | _, 0 => false
    | (i, A, a) :: t, fuel + 1 => if bad i A a then false else match c.next i A with
      | none => false
      | some l => run (l.map (fun p => (p.1, p.2, nextAH c mk i A p a)) ++ t) fuel
  run [(0, entrySt c, ([], none))] 20000

partial def readsOf (c : Cfg) (mk : List (Nat × Maker)) : List (Root × Int × Int) :=
  let here (i : Nat) (A : St) (a : HA) (os : List (Root × Int × Int)) : List (Root × Int × Int) :=
    if a.1.all Blk.full then os else match c.code[i]? with
    | none => os
    | some sl => (accs c.al A sl).foldl (fun os y => if y.st || !pointed c y.a.root || c.news.any (fun q => y.a.root == symR q.2) then os else match reach y.a y.len with
      | some o => hull (o :: os)
      | none => os) os
  let rec run (work : List (Nat × St × HA)) (os : List (Root × Int × Int)) (fuel : Nat) : List (Root × Int × Int) :=
    match work, fuel with
    | [], _ | _, 0 => os
    | (i, A, a) :: t, fuel + 1 => match c.next i A with
      | none => os
      | some l => run (l.map (fun p => (p.1, p.2, nextAH c mk i A p a)) ++ t) (here i A a os) fuel
  run [(0, entrySt c, ([], none))] [] 20000

def textsOf (c : Cfg) (seen : Array (Nat × St)) (l : List Print) : List (Root × Int × Int) :=
  seen.foldl (fun os (i, A) => (l.filter (·.i == i)).foldl (fun os p => p.texts.foldl (fun os q =>
    let a := at_ A.x q
    if pointed c a.root then match reach a with | some o => hull (o :: os) | none => os else os) os) os) []

def wordArgs (r : Req) : List Nat := r.args.zipIdx.filterMap fun (a, k) => match a with | .w => gpOf r k | _ => none

def rowKinds : List String := ["falls", "stack", "align", "const_write", "float_int", "dangling"]

structure Out where
  rows : List String := []
  lean : String := ""
  heap : String := ""
  deriving Inhabited

def leavesOf (r : Req) : Bool :=
  match solveAll r [] 0 with
  | .ok rd => rd.fix.seen.toList.any fun (i, _) => match rd.c.code[i]? with | some sl => isExit sl | none => false
  | .error _ => true

structure NestPlan where
  cs : List Cfg
  links : List (Nat × Nat × Nat)
  D : Nat
  K : Nat
  reg : Nat
  fuel : Nat

def nestPlan (group : List Req) : Except String NestPlan := Id.run do
  let mut rds : List Ready := []
  for q in group do
    if !q.odd.isEmpty then return .error s!"{q.name} was not read"
    match solveAll q [] 0 with
    | .ok rd => rds := rds ++ [rd]
    | .error _ => return .error s!"no invariant for {q.name}"
  let cs := rds.map fun rd => { rd.c with ents := [], al := rd.c.al.filter fun q => q.1 % 4 < 2 }
  let names := group.map (·.name)
  let links := (group.zipIdx.flatMap fun (q, f) => q.callees.zipIdx.filterMap fun (c, k) => (names.findIdx? (· == c.name)).map fun g => (f, k, g))
  let D := rds.foldl (fun n rd => max n rd.c.D) 1
  let fuel := (group.map (·.code.length)).foldl max 0 * 2 + 50
  let ks := ((Find.consts (group.flatMap (·.code))).filterMap fun k => if 0 ≤ k ∧ k < 5000 then some k.toNat else none).eraseDups.toArray.qsort (· < ·)
  for reg in [0, 1, 2, 3] do
    for K in ks do
      if (List.range cs.length).all fun f => nestRun cs links D reg fuel f 0 (K + 1) 4294967295 then
        if nestAll cs links D K reg fuel then return .ok { cs := cs, links := links, D := D, K := K, reg := reg, fuel := fuel }
  return .error "the function calls itself, and no falling argument was found that bounds the nested calls"

def nestProof (n : String) (p : NestPlan) : String :=
  let a := s!"{n}.group {n}.links {p.D}"
  let parts (f : Nat) : List (Nat × Nat) := (List.range ((p.K + 10) / 10)).map fun j => (10 * j, min 10 (p.K + 1 - 10 * j))
  let one (f : Nat) : String :=
    let run := s!"nestRun {a} {p.reg} {p.fuel} {f}"
    String.join ((parts f).map fun (x, m) => s!"theorem {n}.part{f}_{x} : nestPart {a} {p.reg} {p.fuel} {f} {x} {m} = true := by kernel_rfl\ntheorem {n}.upto{f}_{x + m} : ∀ k, k < {x + m} → {run} k k k = true := part_more (a := {x}) (n := {m}) {if x == 0 then "part_none" else s!"{n}.upto{f}_{x}"} {n}.part{f}_{x}\n") ++
      s!"theorem {n}.high{f} : {run} 0 {p.K + 1} 4294967295 = true := by kernel_rfl\n" ++
      s!"theorem {n}.one{f} : NestOk {a} {p.K} {p.reg} {p.fuel} {f} := ⟨{n}.high{f}, {n}.upto{f}_{p.K + 1}⟩\n"
  let fs := List.range p.cs.length
  String.join (fs.map one) ++ s!"theorem {n}.nestWalk : nestAll {a} {p.K} {p.reg} {p.fuel} = true := nestAll_of (by decide) ({fs.foldl (fun t f => s!"nest_more ({t}) {n}.one{f}") "part_none"})\n\n"

abbrev Run := Nat × Nat × Find.Fix

def splitReady (r : Req) (loads : List (Nat × Nat × Nat)) (reg : Nat) (ps : List (Nat × Nat)) : Except Nat (Ready × List Run) := do
  let c0 := { cfg0 r loads with D := 65536 }
  let mut c := c0
  let mut D := 0
  let mut heads : List (List Nat) := []
  for (lo, hi) in ps ++ ps do
    match ready (bounded c reg lo hi) 24 with
    | .error (i, _) => throw i
    | .ok rd =>
      c := { c0 with far := rd.c.far, keep := rd.c.keep }
      D := max D rd.c.D
      heads := heads ++ [rd.heads]
  c := { c with D := D }
  let mut runs : List Run := []
  for ((lo, hi), hs) in ps.zip (heads.drop ps.length) do
    let fx := solve (bounded c reg lo hi) hs 20000
    if let some i := fx.bad then throw i
    runs := runs ++ [(lo, hi, fx)]
  return (⟨c, { seen := runs.foldl (fun a q => a ++ q.2.2.seen) #[] }, []⟩, runs)

def bare (r : Req) : Req := { r with args := r.args.map fun a => match a with | .p n _ len z => .p n 1 len z | a => a }

def proofPart (r0 : Req) (group : List Req) (sp : Option (Nat × List (Nat × Nat)) := none) (flat : Bool := false) (tight : Bool := false) : Out := Id.run do
  let r := if tight then r0 else bare r0
  if !r.odd.isEmpty then
    let why := s!"not read: {", ".intercalate (r.odd.take 3)}"
    return { rows := rowKinds.map fun k => rowT r "" k "unknown" "" why }
  let solved : Except Nat (Ready × List Run) := match sp with
    | none => (solveAll r [] (if tight then 6 else 0) flat).map fun rd => (rd, [])
    | some (reg, ps) => splitReady r (match solveAll r [] (if tight then 6 else 0) with | .ok rd => rd.c.loads | .error _ => []) reg ps
  match solved with
  | .error i =>
    let last := i + 1 ≥ r.code.length && i < r.code.length
    let why := if i ≥ 1000000 then "no invariant found" else if i ≥ r.code.length || last && (isCall (r.code[i]?.getD (.tail 0))) then "the run may go past the last instruction"
      else s!"{hexN (4 * i)}: no rule for {slot (r.code[i]?.getD (.tail 0))}"
    return { rows := rowKinds.map fun k => rowT r (if i < 1000000 then hexN (4 * i) else "") k "unknown" "" why }
  | .ok (rd0, runs) =>
    let base := rd0.c
    let rd := match sp with | none => rd0 | some (reg, _) => { rd0 with c := { bounded base reg 0 0 with ents := [] } }
    let seen := rd.fix.seen
    let n := "F_" ++ clean r.name ++ (if sp.isSome then "_split" else if flat then "_flat" else "") ++ (if tight then "_aligned" else "")
    let calls := callNames r
    let far := if rd.c.far.isEmpty then [] else ["stores_outside_frame"]
    let loaded := rd.c.loads.map fun (i, _, _) => match rd.c.code[i]? with
      | some (.call k) => let nm := ((r.callees[k]?).map (·.name)).getD "?"; if allocs.contains nm then "aligned:heap" else "callee:" ++ nm
      | some (.word w) => if (decode w).any fun j => match j with | .blr _ => true | _ => false then "callee:pointer" else "aligned:loaded"
      | _ => "aligned:loaded"
    let args := if (ptrArgs r).any (fun (_, a) => a > 1) then ["aligned:args"] else []
    let common := far ++ calls ++ (if (makersOf r).isEmpty then [] else ["contract:malloc"]) ++ tabledU r ++ gotU r ++ args ++ loaded
    let use (f a : String) : String := match sp with
      | none => s!"{f} {n}.walk{a} h hg"
      | some _ => s!"by obtain ⟨_, _, _, w, s, g⟩ := split_ok {n}.walk h hg; exact {f} w{a} s g"
    let mut rows : List String := []
    let mut K : Kinds := {}
    let mut ths := ""
    let ax (k : String) : String := s!"\n#print axioms {n}.{k}\n"
    let hyp := s!"\{W : World} (h : Starts {n}.cfg W) \{t : State} (hg : Goes {n}.cfg W t)"
    ths := ths ++ s!"theorem {n}.falls {hyp} : ∃ i, i < {r.code.length} ∧ t.pc = pcOf W.base i := {use "no_fall" ""}\n" ++ ax "falls" ++ "\n"
    rows := rows ++ [rowT r "" "falls" "proved" s!"{n}.falls" s!"the run stays in the {r.code.length} instructions of the function until it returns{assume common}"]
    let L := rd.c.D
    let sizes := seen.toList.all fun (_, A) => stackChk (max L 1) A
    let mut nest := ""
    if !group.isEmpty && sp.isNone && !flat then
      match nestPlan group with
      | .error e => rows := rows ++ [rowT r "" "stack" "unknown" "" e]
      | .ok p =>
        let N := (p.K + 1) * p.D
        if N > limitStack then rows := rows ++ [rowT r "" "stack" "unknown" "" s!"up to {p.K} nested calls with {p.D} bytes each are more than 1 MB"]
        else
          nest := s!"def {n}.group : List Cfg := [\n  {",\n  ".intercalate (p.cs.map cfg)}]\n\ndef {n}.links : List (Nat × Nat × Nat) := {p.links}\n\n{nestProof n p}theorem {n}.stack \{E : Family} (hE : FamilyOk E {n}.group {n}.links) \{s0 : State} (h0 : Enter E 0 s0) \{d f : Nat} \{s : State} (hn : Nest E {n}.group {n}.links 0 s0 d f s)\n    \{c : Cfg} (hc : {n}.group[f]? = some c) \{t : State} (hg : Goes c (E.world f s) t) : d ≤ {p.K} ∧ ∃ n, n ≤ {N} ∧ t.sp = s0.sp - BitVec.ofNat 64 n :=\n  nest_stack {n}.nestWalk hE h0 (by decide) hn hc hg\n" ++ ax "stack" ++ "\n"
          rows := rows ++ [rowT r "" "stack" "proved" s!"{n}.stack" s!"at most {p.K} nested calls and {N} bytes of stack for every input{assume ("stack:8M" :: common ++ (group.flatMap callNames))}"]
    else if L ≤ limitStack && sizes then
      K := { K with stack := max L 1 }
      ths := ths ++ s!"theorem {n}.stack {hyp} : ∃ n : Nat, n ≤ {max L 1} ∧ t.sp = W.s0.sp - BitVec.ofNat 64 n := {use "stack_low" " (fun _ _ k => kind_stack k (by decide))"}\n" ++ ax "stack" ++ "\n"
      rows := rows ++ [rowT r "" "stack" "proved" s!"{n}.stack" s!"own frame at most {L} bytes for every input{assume ("stack:8M" :: common)}"]
    else rows := rows ++ [rowT r "" "stack" "unknown" "" "the stack pointer has no bound that was found"]
    let q := ([16, 8, 4, 2, 1].find? fun q => (unaligned rd.c q seen).isEmpty)
    match q with
    | some q =>
      K := { K with align := q }
      ths := ths ++ s!"theorem {n}.align {hyp} : ∀ x, x ∈ touches t → need {q} x.n ∣ x.a.toNat := {use "aligned" " (fun _ _ k => kind_align k (by decide))"}\n" ++ ax "align" ++ "\n"
      let as := (if q < 16 then ["quad_elems"] else [])
      rows := rows ++ [rowT r "" "align" "proved" s!"{n}.align" s!"every address is a multiple of the size of the access{if q < 16 then s!", 16 byte registers of {q}" else ""}{assume (as ++ common)}"]
    | none =>
      let bad := unaligned rd.c 1 seen
      rows := rows ++ bad.eraseDups.map fun (i, m) => rowT r (hexN (4 * i)) "align" "unknown" "" s!"the address may not be a multiple of {m}; the same machine code comes from a byte copy, so this alone is no finding"
    let fixes := if runs.isEmpty then [rd.fix] else runs.map (·.2.2)
    match storePlan r rd.c seen (lost rd.c fixes (isConst r)) with
    | .ok (os, as) =>
      K := { K with store := some os }
      let ot := origins os
      ths := ths ++ s!"theorem {n}.const_write {hyp} : ∀ x, x ∈ touches t → x.st = true → ∃ o, o ∈ ({ot} : List (Root × Int × Int)) ∧ Within W.R o x := {use "stored" " (fun _ _ k => kind_store k rfl)"}\n" ++ ax "const_write" ++ "\n"
      rows := rows ++ [rowT r "" "const_write" "proved" s!"{n}.const_write" s!"no write starts from the address of a constant{assume (as ++ common)}"]
    | .error e => rows := rows ++ [rowT r "" "const_write" "unknown" "" e]
    let mut fits := ""
    match r.code.zipIdx.find? fun (s, _) => slotConv s with
    | none =>
      K := { K with conv := true }
      ths := ths ++ s!"theorem {n}.float_int {hyp} : isConv t = false := {use "no_conv" " rfl"}\n" ++ ax "float_int" ++ "\n"
      rows := rows ++ [rowT r "" "float_int" "proved" s!"{n}.float_int" s!"no conversion of a floating point number to an integer{assume common}"]
    | some (_, i) =>
      let fc := fconstsOf r
      let inv := if fc.isEmpty then headsF rd.c rd.fix.inv else headsFC fc rd.c rd.fix.inv
      let fuel := 6000
      let table := s!"def {n}.floats : List (Nat × Ub.St × FB) :=\n  {list (fun (h, A, a) => s!"({h}, {stT A}, {factT a})") inv}\n\n"
      if sp.isNone && !flat && checkG rd.c ({} : FB) inv (fitChk rd.c) (nextF rd.c) leB fuel then
        fits := table ++ s!"theorem {n}.fitWalk : checkG {n}.cfg (\{} : FB) {n}.floats (fitChk {n}.cfg) (nextF {n}.cfg) leB {fuel} = true := by kernel_rfl\n\ntheorem {n}.float_int {hyp} : misfit t = false := floats_fit {n}.fitWalk h hg\n" ++ ax "float_int" ++ "\n"
        rows := rows ++ [rowT r "" "float_int" "proved" s!"{n}.float_int" s!"every floating point number that is converted fits the integer{assume common}"]
      else if sp.isNone && !flat && checkG rd.c ({} : FB) inv (fitChkU rd.c) (nextF rd.c) leB fuel then
        fits := table ++ s!"theorem {n}.fitWalk : checkG {n}.cfg (\{} : FB) {n}.floats (fitChkU {n}.cfg) (nextF {n}.cfg) leB {fuel} = true := by kernel_rfl\n\ntheorem {n}.float_int {hyp} : misfit t = false ∨ Unread t := floats_used {n}.fitWalk h hg\n" ++ ax "float_int" ++ "\n"
        rows := rows ++ [rowT r "" "float_int" "proved" s!"{n}.float_int" s!"the result of a conversion that does not fit is thrown away before anything depends on it{assume common}"]
      else if sp.isNone && !flat && !fc.isEmpty && checkG rd.c ({} : FB) inv (fitChkU rd.c) (nextFC fc rd.c) leB fuel then
        let fct := list (fun (k, v) => s!"({k}, 0x{String.ofList (Nat.toDigits 16 v.toNat)}#64)") fc
        fits := table ++ s!"def {n}.fconsts : List (Nat × BitVec 64) := {fct}\n\ntheorem {n}.fitWalk : checkG {n}.cfg (\{} : FB) {n}.floats (fitChkU {n}.cfg) (nextFC {n}.fconsts {n}.cfg) leB {fuel} = true := by kernel_rfl\n\ntheorem {n}.float_int {hyp} (hfc : FConstsOk W {n}.fconsts) : misfit t = false ∨ Unread t := floats_used_c {n}.fitWalk h hfc hg\n" ++ ax "float_int" ++ "\n"
        rows := rows ++ [rowT r "" "float_int" "proved" s!"{n}.float_int" s!"the result of a conversion that does not fit is thrown away before anything depends on it{assume common}"]
      else rows := rows ++ [rowT r (hexN (4 * i)) "float_int" "unknown" "" "the range of the converted number is not known"]
    match livePlan r rd.c seen (lost rd.c fixes (· == .sp)) with
    | .ok (L, os, as) =>
      let ptr := r.ret == "p"
      K := { K with live := some (rd.c.D, L, os, ptr) }
      ths := ths ++ s!"theorem {n}.dangling {hyp} : Alive W {rd.c.D} {L} {origins os} {ptr} t := {use "alive" " (fun _ _ k => kind_live k rfl)"}\n" ++ ax "dangling" ++ "\n"
      rows := rows ++ [rowT r "" "dangling" "proved" s!"{n}.dangling" s!"no access below the stack pointer, and no address of a local variable leaves the function by a result or a store{assume ((if L.isEmpty then [] else ["loaded_alive"]) ++ as ++ common)}"]
    | .error e => rows := rows ++ [rowT r "" "dangling" "unknown" "" e]
    let mut more := nest ++ fits
    if sp.isNone && !flat && (r.callees.any fun c => printers.any (·.1 == c.name)) then
      match printPlan r rd.c seen with
      | .error e => rows := rows ++ [rowT r "" "format" "unknown" "" e]
      | .ok ps =>
        let m0 := maskArgs r
        let ms := solveSets rd.c rd.fix.inv m0 60 (rd.fix.inv.map fun (h, _) => (h, 0xffffffffffffffff))
        let inv := rd.fix.inv.map fun (h, A) => (h, A, ((ms.find? (·.1 == h)).map (·.2)).getD 0)
        let l := ps.map fun (i, fx, k, o, tx) => printOf i fx k o tx
        let fuel := 2 * r.code.length + 50
        let os := textsOf rd.c seen l
        if checkG rd.c m0 inv (printChk l os) (nextS rd.c.code) leM fuel then
          let lt := list (fun (i, fx, k, o, tx) => s!"printOf {i} {fx} {k} {int o} {quoted tx}") ps
          more := more ++ s!"def {n}.prints : List Print := {lt}\n\ndef {n}.texts : List (Root × Int × Int) := {origins os}\n\ndef {n}.sets : List (Nat × Ub.St × Nat) :=\n  {list (fun (h, A, m) => s!"({h}, {stT A}, {m})") inv}\n\ntheorem {n}.printWalk : checkG {n}.cfg {m0} {n}.sets (printChk {n}.prints {n}.texts) (nextS {n}.cfg.code) leM {fuel} = true := by kernel_rfl\n\ntheorem {n}.format \{W : World} (h : Starts {n}.cfg W) \{t : State} \{m : Nat} (hg : GoesG {n}.cfg W {m0} nextM t m) : Printed W {n}.prints {n}.texts t m := printed {n}.printWalk h hg\n" ++ ax "format" ++ "\n"
          rows := rows ++ [rowT r "" "format" "proved" s!"{n}.format" s!"every register that a format string reads was set, and every text is an address{assume ("contract:printf" :: strays r rd.c os "made_in_bounds" ++ common)}"]
        else rows := rows ++ [rowT r "" "format" "unknown" "" "a register that the format string reads may not be set, or a text argument is no known address"]
    let mk0 := makersOf r
    let mut slow := ""
    if sp.isNone && !flat && !tight && (r.callees.any fun c => allocs.contains c.name) then
      let calls := r.code.zipIdx.filter fun (s, _) => match calleeOf r s with | some c => allocs.contains c.name | none => false
      let fuel := 6000
      let cps := copiesOf r
      let mk := mk0 ++ cps
      let mt := list (fun (i, m) => s!"({i}, {match m with | .fresh => ".fresh" | .zero => ".zero" | .grow => ".grow" | .copy => ".copy"})") mk
      let claim (os : List (Root × Int × Int)) : String := s!"theorem {n}.heap_unwritten \{W : World} (h : Starts {n}.cfg W) \{t : State} \{g : Hp} (hg : GoesG {n}.cfg W Hp.all (nextH W.base {n}.makers) t g) :\n    ∀ x, x ∈ touches t → x.st = false → Apart W {n}.cfg {origins os} x ∨ ∀ j, j < x.len → g.wr (x.a + BitVec.ofNat 64 j) = true :="
      let row (os : List (Root × Int × Int)) : String := rowT r "" "heap_unwritten" "proved" s!"{n}.heap_unwritten" s!"every byte that is read from a new block was written before{assume ("contract:malloc" :: (if cps.isEmpty then [] else ["contract:memcpy"]) ++ strays r rd.c os ++ common)}"
      let os := readsOf rd.c mk
      let whole := mk0.length == calls.length
      if whole && checkG rd.c (([], none) : HA) [] (heapChk rd.c mk os) (nextAH rd.c mk) (fun a b => a == b) fuel && handed r rd.c mk then
        more := more ++ s!"def {n}.makers : List (Nat × Maker) := {mt}\n\ntheorem {n}.heapWalk : checkG {n}.cfg (([], none) : HA) [] (heapChk {n}.cfg {n}.makers {origins os}) (nextAH {n}.cfg {n}.makers) (fun a b => a == b) {fuel} = true := by kernel_rfl\n\n{claim os}\n  heap_read {n}.heapWalk heap_chk (by kernel_rfl) h hg\n{ax "heap_unwritten"}\n"
        rows := rows ++ [row os]
      else
        let ks := ((Find.consts r.code).filterMap fun k => if 0 < k ∧ k < 256 then some k.toNat else none).eraseDups.toArray.qsort (· < ·)
        let mut done := false
        if whole then
          for reg in wordArgs r do
            for k in ks do
              if !done then
                let ps := (List.range (k + 1)).map (fun j => (j, j)) ++ [(k + 1, 4294967295)]
                let os := hull (ps.flatMap fun p => readsOf (bounded rd.c reg p.1 p.2) mk)
                if ps.reverse.all fun p => heapOne rd.c reg mk os fuel p && handed r (bounded rd.c reg p.1 p.2) mk then
                  done := true
                  let parts := ps.map fun q => [q]
                  let pt (l : List (Nat × Nat)) : String := list (fun (a, b) => s!"({a}, {b})") l
                  let one := s!"allOf (heapOne {n}.cfg {reg} {n}.makers {origins os} {fuel})"
                  let steps := String.join (parts.zipIdx.map fun (l, j) => s!"theorem {n}.heap{j} : {one} {pt l} = true := by kernel_rfl\n")
                  let all := (parts.zipIdx.reverse.foldl (fun (a : Option String) (_, j) => some (match a with | none => s!"{n}.heap{j}" | some t => s!"all_two {n}.heap{j} ({t})")) none).getD ""
                  let pl := (parts.reverse.foldl (fun (a : Option String) l => some (match a with | none => pt l | some t => s!"{pt l} ++ ({t})")) none).getD "[]"
                  slow := s!"def {n}.cfg : Cfg :=\n  {cfg rd.c}\n\ndef {n}.makers : List (Nat × Maker) := {mt}\n\n{steps}\ntheorem {n}.heapWalk : {one} ({pl}) = true := {all}\n\n{claim os}\n  heap_split (by kernel_rfl) {n}.heapWalk (by kernel_rfl) h hg\n{ax "heap_unwritten"}\n"
                  rows := rows ++ [row os]
        if !done then rows := rows ++ [rowT r "" "heap_unwritten" "unknown" "" "a byte that is read from a new block may not be written"]
    let kt := s!"\{ stack := {K.stack}, align := {K.align}, store := {opt origins K.store}, conv := {K.conv}, live := {opt (fun (D, L, os, p) => s!"({D}, {L}, {origins os}, {p})") K.live} }"
    let fuel := if flat then 4100 else 2 * r.code.length + 50
    let invT (nm : String) (l : List (Nat × St)) : String := s!"def {nm} : List (Nat × Ub.St) :=\n  {list (fun (h, A) => s!"({h}, {stT A})") l}\n\n"
    let kinds := s!"def {n}.kinds : Kinds := {kt}\n\n"
    let bad : Out := { rows := rowKinds.map fun k => rowT r "" k "unknown" "" "the certificate does not pass the check" }
    if ths == "" then return { rows := rows }
    match sp with
    | none =>
      if !(check rd.c rd.fix.inv (kindChk rd.c K) fuel) then return bad
      let defs := s!"def {n}.cfg : Cfg :=\n  {cfg rd.c}\n\n{invT s!"{n}.inv" rd.fix.inv}{kinds}"
      let walk := s!"theorem {n}.walk : check {n}.cfg {n}.inv (kindChk {n}.cfg {n}.kinds) {fuel} = true := by kernel_rfl\n\n"
      return { rows := rows, lean := defs ++ walk ++ ths ++ more, heap := if slow == "" then "" else head ++ slow }
    | some (reg, _) =>
      if !(checkS base reg (runs.map fun q => (q.1, q.2.1, q.2.2.inv)) (fun c => kindChk c K) fuel) then return bad
      let defs := s!"def {n}.cfg : Cfg :=\n  {cfg base}\n\n{String.join (runs.zipIdx.map fun (q, j) => invT s!"{n}.inv{j}" q.2.2.inv)}{kinds}"
      let ps := list (fun (q, j) => s!"({q.1}, {q.2.1}, {n}.inv{j})") runs.zipIdx
      let walk := s!"theorem {n}.walk : checkS {n}.cfg {reg} {ps} (fun c => kindChk c {n}.kinds) {fuel} = true := by kernel_rfl\n\n"
      return { rows := rows, lean := defs ++ walk ++ ths }

def classPart (r : Req) (p x : Nat) : Option Out := Id.run do
  let n := "F_" ++ clean r.name ++ "_class"
  let c0 := cfg0 r []
  let mut c := { c0 with al := c0.al.filter (·.1 != 4 * p + 2) }
  let clean0 := c
  let mut D := 0
  for j in List.range 64 do
    match ready (classed c p x j) 24 with
    | .error _ => return none
    | .ok rd =>
      c := { clean0 with far := rd.c.far, keep := rd.c.keep }
      D := max D rd.c.D
  c := { c with D := D }
  let mut runs : List Find.Fix := []
  for j in List.range 64 do
    let fx := solve (classed c p x j) (backHeads c.code) 20000
    if fx.bad.isSome then return none
    runs := runs ++ [fx]
  let some q := [16, 8].find? fun q => runs.zipIdx.all fun (fx, j) => (unaligned (classed c p x j) q fx.seen).isEmpty | return none
  let K : Kinds := { align := q }
  let fuel := 2 * r.code.length + 50
  let inv := runs.map (·.inv)
  if !(checkC c p x inv (fun c => kindChk c K) fuel) then return none
  let it := if inv.all (·.isEmpty) then "[]" else list (fun l => list (fun (h, A) => s!"({h}, {stT A})") l) inv
  let lean := s!"def {n}.cfg : Cfg :=\n  {cfg c}\n\ndef {n}.inv : List (List (Nat × Ub.St)) :=\n  {it}\n\ntheorem {n}.walk : checkC {n}.cfg {p} {x} {n}.inv (fun c => kindChk c \{ align := {q} }) {fuel} = true := by kernel_rfl\n\n" ++
    s!"theorem {n}.align \{W : World} (h : Starts {n}.cfg W) \{t : State} (hg : Goes {n}.cfg W t) : ∀ x, x ∈ touches t → need {q} x.n ∣ x.a.toNat := by\n  obtain ⟨_, _, w, s, g⟩ := class_ok {n}.walk h hg\n  exact aligned w (fun _ _ k => kind_align k (by decide)) s g\n\n#print axioms {n}.align\n"
  let far := if c.far.isEmpty then [] else ["stores_outside_frame"]
  return some { rows := [rowT r "" "align" "proved" s!"{n}.align" s!"every address is a multiple of the size of the access, for every start address{assume ((if q < 16 then ["quad_elems"] else []) ++ far ++ gotU r ++ callNames r)}"], lean := lean }

def kindOf (row : String) : String := (row.splitOn "\t").getD 2 ""

def proved (rows : List String) (k : String) : Bool := rows.any (fun w => kindOf w == k) && rows.all fun w => kindOf w != k || (w.splitOn "\t").getD 3 "" == "proved"

def searchFor (r : Req) (group : List Req) (tight : Bool) (loose : Bool) (want : List String) : List String × Out := Id.run do
  let ks := ((Find.consts r.code).filterMap fun k => if 0 < k ∧ k < 1048576 then some k.toNat else none).eraseDups.toArray.qsort (· < ·)
  let mut best : Out := {}
  let mut gain : List String := []
  if loose || !(backHeads r.code).isEmpty then
    let b := proofPart r group none true tight
    let g := want.filter (proved b.rows)
    if !g.isEmpty then
      gain := g
      best := b
  for reg in wordArgs r do
    for k in ks.toList.take 40 do
      if gain.length < want.length then
        let b := proofPart r group (some (reg, [(0, 0), (1, k), (k + 1, 4294967295)])) false tight
        let g := want.filter (proved b.rows)
        if g.length > gain.length then
          gain := g
          best := b
  return (gain, best)

def proofFor (r : Req) (group : List Req) : Out := Id.run do
  let a := proofPart r group
  let full (o : Out) : Out := if o.lean == "" then o else { o with lean := head ++ o.lean }
  if !r.odd.isEmpty then return full a
  let mut want := (["falls", "stack", "align", "const_write", "dangling"].filter fun k => !proved a.rows k && (k != "stack" || group.isEmpty))
  let mut out := a
  let join (o : Out) (g : List String) (b : Out) : Out :=
    { o with rows := o.rows.filter (fun w => !g.contains (kindOf w)) ++ b.rows.filter (fun w => g.contains (kindOf w)), lean := o.lean ++ b.lean }
  if !want.isEmpty then
    let t := proofPart r group none false true
    let g := want.filter (proved t.rows)
    if !g.isEmpty then
      out := join out g t
      want := want.filter fun k => !g.contains k
  for tight in [false, true] do
    if !want.isEmpty then
      let (g, b) := searchFor r group tight (a.lean == "") want
      if !g.isEmpty then
        out := join out g b
        want := want.filter fun k => !g.contains k
  if want.contains "align" then
    for (p, _) in ptrArgs r do
      for x in wordArgs r do
        if want.contains "align" then
          if let some b := classPart (bare r) p x then
            out := join out ["align"] b
            want := want.filter (· != "align")
  return full out

end A64Safe.Ub.Row

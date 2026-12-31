import A64Run.Plan

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run.Print

open A64 A64Run A64Run.Plan

def hexNat (n : Nat) : String :=
  if n < 10 then toString n else "0x" ++ String.ofList (Nat.toDigits 16 n)

def tyOf : Width → String
  | .w => "BitVec 32"
  | .x => "BitVec 64"

structure VarTx where
  text : String
  wd : Width
  lvl : Nat
  deriving Inhabited

abbrev Names := List (Nat × VarTx)

def lookup (ns : Names) (i : Nat) : VarTx :=
  ((ns.find? fun p => p.1 == i).map (·.2)).getD ⟨s!"BAD{i}", .x, 2⟩

def paren (b : Bool) (s : String) : String :=
  if b then s else "(" ++ s ++ ")"

def bare : Width → E → Bool
  | _, .bit _ _ => true
  | w, .not a => bare w a
  | .w, .low a => bare .w a
  | w, .bin .sdiv a _ | w, .bin .sar a _ | w, .bin .ror a _ => bare w a
  | w, .shi .asr a _ | w, .shi .ror a _ => bare w a
  | _, _ => false

def bareR (w : Width) : Rhs → Bool
  | .val e => bare w e
  | .sel .. => false

mutual

partial def pa (ns : Names) (w : Width) (e : E) : String :=
  let (s, a) := pe ns w e
  paren (a == 2) s

partial def pi (ns : Names) (w : Width) (e : E) : String :=
  let (s, a) := pe ns w e
  if bare w e then s!"(let t : {tyOf w} := {s}; t)" else paren (a ≥ 1) s

partial def pe (ns : Names) (w : Width) (e : E) : String × Nat :=
  match e with
  | .lit n => (s!"{hexNat (n % 2 ^ w.bits)}#{w.bits}", 1)
  | .var k i =>
    let t := lookup ns i
    match k, w with
    | .w, .w => (t.text, t.lvl)
    | .x, .x => (t.text, t.lvl)
    | .w, .x => (paren (t.lvl == 2) t.text ++ ".setWidth 64", 1)
    | .x, .w => (paren (t.lvl == 2) t.text ++ ".setWidth 32", 1)
  | .bin o a b =>
    let sym (s : String) := (s!"{pi ns w a} {s} {pi ns w b}", 0)
    match o with
    | .add => sym "+"
    | .sub => sym "-"
    | .mul => sym "*"
    | .and => sym "&&&"
    | .or => sym "|||"
    | .xor => sym "^^^"
    | .udiv => sym "/"
    | .sdiv => (s!"sdiv {pa ns w a} {pa ns w b}", 1)
    | .shl => (s!"{pi ns w a} <<< ({pa ns w b}.toNat % {w.bits})", 0)
    | .shr => (s!"{pi ns w a} >>> ({pa ns w b}.toNat % {w.bits})", 0)
    | .sar => (s!"{pa ns w a}.sshiftRight ({pa ns w b}.toNat % {w.bits})", 1)
    | .ror => (s!"(if {pa ns w b}.toNat % {w.bits} = 0 then {pa ns w a} else ror {pa ns w a} ({pa ns w b}.toNat % {w.bits}))", 1)
  | .shi o a k =>
    match o with
    | .lsl => (s!"{pi ns w a} <<< {k}", 0)
    | .lsr => (s!"{pi ns w a} >>> {k}", 0)
    | .asr => (s!"{pa ns w a}.sshiftRight {k}", 1)
    | .ror => (s!"ror {pa ns w a} {k}", 1)
  | .not a => (s!"~~~{pa ns w a}", 0)
  | .low a =>
    match w with
    | .w => pe ns .w a
    | .x => (s!"{pa ns .w a}.setWidth 64", 1)
  | .sx a => (s!"{pa ns .w a}.signExtend {w.bits}", 1)
  | .mulh s a b =>
    let t := s!"{if s then "smulh" else "umulh"} {pa ns .x a} {pa ns .x b}"
    match w with
    | .x => (t, 1)
    | .w => (s!"({t}).setWidth 32", 1)
  | .bit op a =>
    let opS := match op with
      | .rbit => ".rbit" | .rev16 => ".rev16" | .rev32 => ".rev32" | .rev64 => ".rev64" | .clz => ".clz"
    let wS := match w with | .w => ".w" | .x => ".x"
    (s!"(evBit {opS} {wS} {pa ns w a} : BitVec {w.bits})", 1)

end

partial def pc (ns : Names) (c : Cnd) : String × Bool :=
  let p (c : Cnd) := let (s, a) := pc ns c; paren a s
  match c with
  | .tt => ("true", true)
  | .ff => ("false", true)
  | .cmp o w a b =>
    let sym (s : String) := (s!"{pi ns w a} {s} {pi ns w b}", false)
    let fn (s : String) := (s!"{pa ns w a}.{s} {pa ns w b}", false)
    match o with
    | .eq => sym "=="
    | .ne => sym "!="
    | .ult => fn "ult"
    | .ule => fn "ule"
    | .slt => fn "slt"
    | .sle => fn "sle"
  | .bit w a k => (s!"{pa ns w a}.getLsbD {k}", false)
  | .carry w a b => (s!"BitVec.uaddOverflow {pa ns w a} {pa ns w b}", false)
  | .addOv w a b => (s!"BitVec.saddOverflow {pa ns w a} {pa ns w b}", false)
  | .subOv w a b => (s!"BitVec.ssubOverflow {pa ns w a} {pa ns w b}", false)
  | .not c => (s!"!{p c}", false)
  | .and a b => (s!"{p a} && {p b}", false)
  | .or a b => (s!"{p a} || {p b}", false)

def usesE (n : Nat) : E → Nat
  | .lit _ => 0
  | .var _ i => if i == n then 1 else 0
  | .bin _ a b => usesE n a + usesE n b
  | .shi _ a _ => usesE n a
  | .not a => usesE n a
  | .low a => usesE n a
  | .sx a => usesE n a
  | .mulh _ a b => usesE n a + usesE n b
  | .bit _ a => usesE n a

def usesC (n : Nat) : Cnd → Nat
  | .tt => 0
  | .ff => 0
  | .cmp _ _ a b => usesE n a + usesE n b
  | .bit _ a _ => usesE n a
  | .carry _ a b => usesE n a + usesE n b
  | .addOv _ a b => usesE n a + usesE n b
  | .subOv _ a b => usesE n a + usesE n b
  | .not c => usesC n c
  | .and a b => usesC n a + usesC n b
  | .or a b => usesC n a + usesC n b

def usesR (n : Nat) : Rhs → Nat
  | .val e => usesE n e
  | .sel c a b => usesC n c + usesE n a + usesE n b

def usesA (n : Nat) (as : List (Width × E)) : Nat :=
  as.foldl (fun t p => t + usesE n p.2) 0

def usesP (n : Nat) : Prog → Nat
  | .ret e => usesE n e
  | .bind _ r k => usesR n r + usesP n k
  | .ite c t f => usesC n c + usesP n t + usesP n f
  | .jump _ as => usesA n as
  | .callT _ _ as k => usesA n as + usesP n k
  | .callP _ _ as k => usesA n as + usesP n k
  | .load _ o k => usesE n o + usesP n k
  | .store _ _ o v k => usesE n o + usesE n v + usesP n k
  | .loadN _ o k => usesE n o + usesP n k
  | .storeN _ _ o v k => usesE n o + usesE n v + usesP n k

structure Style where
  blocks : List String
  callees : List String
  partial_ : Bool
  mem : Bool
  rw : Width

def pr (ns : Names) (w : Width) : Rhs → String × Nat
  | .val e => pe ns w e
  | .sel c a b => (s!"if {(pc ns c).1} then {(pe ns w a).1} else {(pe ns w b).1}", 0)

def pad (k : Nat) : String := String.ofList (List.replicate k ' ')

def args (ns : Names) (as : List (Width × E)) : String :=
  String.join (as.map fun p => " " ++ pa ns p.1 p.2)

def inlineMax : Nat := 60

def calleeName (v : Style) (w : Width) (g : Nat) : String :=
  if g ≥ fbase then fopName w (g - fbase) else v.callees.getD g "BAD"

partial def pp (v : Style) (k : Nat) (n : Nat) (ns : Names) (p : Prog) : String :=
  match p with
  | .ret e => pad k ++ (if v.partial_ then s!"some {pa ns v.rw e}" else (pe ns v.rw e).1) ++ "\n"
  | .bind w r rest =>
    let u := usesP n rest
    let (t, a) := pr ns w r
    let isSel := match r with
      | .sel .. => true
      | _ => false
    if u == 0 then pp v k (n + 1) ns rest
    else if u == 1 && t.length ≤ inlineMax && !isSel && !bareR w r then
      pp v k (n + 1) ((n, ⟨t, w, a⟩) :: ns) rest
    else
      pad k ++ s!"let v{n} : {tyOf w} := {t}\n" ++ pp v k (n + 1) ((n, ⟨s!"v{n}", w, 2⟩) :: ns) rest
  | .ite c t f =>
    pad k ++ s!"if {(pc ns c).1} then\n" ++ pp v (k + 2) n ns t ++ pad k ++ "else\n" ++ pp v (k + 2) n ns f
  | .jump h as =>
    pad k ++ v.blocks.getD h "BAD" ++ args ns as ++ (if v.mem then " m" else "") ++ "\n"
  | .callT w g as rest =>
    let u := usesP n rest
    if u == 0 then pp v k (n + 1) ns rest
    else
      pad k ++ s!"let v{n} : {tyOf w} := {calleeName v w g}{args ns as}\n" ++
        pp v k (n + 1) ((n, ⟨s!"v{n}", w, 2⟩) :: ns) rest
  | .callP w g as rest =>
    pad k ++ s!"{v.callees.getD g "BAD"}{args ns as} >>= fun (v{n} : {tyOf w}) =>\n" ++
      pp v k (n + 1) ((n, ⟨s!"v{n}", w, 2⟩) :: ns) rest
  | .load w o rest =>
    pad k ++ s!"ld{w.bits} m {pa ns .x o} >>= fun (v{n} : {tyOf w}) =>\n" ++
      pp v k (n + 1) ((n, ⟨s!"v{n}", w, 2⟩) :: ns) rest
  | .store w size o x rest =>
    pad k ++ s!"st{w.bits} {size} {if v.mem then "m" else "noMem"} {pa ns .x o} {pa ns w x} >>= fun (m : Mem) =>\n" ++ pp v k n ns rest
  | .loadN h o rest =>
    pad k ++ s!"ldN m {pa ns .x o} {h} >>= fun (v{n} : {tyOf .w}) =>\n" ++
      pp v k (n + 1) ((n, ⟨s!"v{n}", .w, 2⟩) :: ns) rest
  | .storeN h size o x rest =>
    pad k ++ s!"stN {size} m {pa ns .x o} {h} {pa ns .w x} >>= fun (m : Mem) =>\n" ++ pp v k n ns rest

def paramName (nm : String) (w : Width) : String :=
  match w, nm.toList with
  | .w, 'x' :: t => String.ofList ('w' :: t)
  | _, _ => nm

def params (ks : List Width) (nm : List String) : List (String × Width) :=
  (ks.zip nm).map fun (w, s) => (paramName s w, w)

def binders (ps : List (String × Width)) : String :=
  String.join (ps.map fun (s, w) => s!" ({s} : {tyOf w})")

end A64Run.Print

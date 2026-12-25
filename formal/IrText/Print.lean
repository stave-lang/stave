import IrText.Share
set_option autoImplicit false

namespace Ir.Read

abbrev Out := ByteArray

@[inline] def Out.s (o : Out) (s : String) : Out := o ++ s.toUTF8
@[inline] def Out.c (o : Out) (c : UInt8) : Out := o.push c

def Out.n (o : Out) (n : Nat) : Out :=
  if h : n < 10 then o.push (48 + n.toUInt8) else (Out.n o (n / 10)).push (48 + (n % 10).toUInt8)
termination_by n

def Out.z (o : Out) : Int → Out
  | .ofNat n => o.n n
  | .negSucc n => (o.c 45).n (n + 1)

def digit (n : Nat) : UInt8 := if n < 10 then 48 + n.toUInt8 else 87 + n.toUInt8

def Out.hex (o : Out) : Nat → Nat → Out
  | 0, _ => o
  | k + 1, n => Out.hex (o.push (digit (n >>> (4 * k) % 16))) k n

def Out.byte (o : Out) (c : UInt8) : Out :=
  if c == 34 then o.s "\\\"" else if c == 92 then o.s "\\\\" else if c == 10 then o.s "\\n" else if c == 9 then o.s "\\t"
  else if 32 ≤ c && c ≤ 126 then o.push c else (o.s "\\x").hex 2 c.toNat

def Out.quote (o : Out) (bs : List UInt8) : Out := (bs.foldl Out.byte (o.push 34)).push 34

def wordAll (b : ByteArray) : Bool := 0 < b.size && !isDigit (at' b 0) && at' b 0 != 46 && wordEnd b 0 == b.size

def Out.path (o : Out) (p : String) : Out :=
  let b := p.toUTF8
  if wordAll b then o ++ b else o.quote b.toList

@[specialize] def Out.each {α : Type} (o : Out) (sep : String) (f : Out → α → Out) : List α → Out
  | [] => o
  | [a] => f o a
  | a :: as => Out.each ((f o a).s sep) sep f as

@[specialize] def Out.lead {α : Type} (o : Out) (sep : String) (f : Out → α → Out) (as : List α) : Out :=
  as.foldl (fun o a => f (o.s sep) a) o

@[specialize] def Out.rows {α : Type} (o : Out) (f : Out → Nat → α → Out) (as : Array α) (i : Nat := 0) : Out :=
  if h : i < as.size then Out.rows (f o i as[i]) f as (i + 1) else o
termination_by as.size - i

@[inline] def Out.some {α : Type} (o : Out) (w : String) (f : Out → α → Out) : Option α → Out
  | .none => o
  | .some a => f (o.s w) a

@[inline] def Out.flag (o : Out) (w : String) (b : Bool) : Out := if b then o.s w else o

@[inline] def Out.nl (o : Out) : Out := o.push 10

def Out.name (o : Out) (f : FnName) : Out := ((o.s "@").each "." Out.n f.id).flag ".u" f.unchecked

structure Back where
  tys : Array Nat
  strs : Array Nat
  names : Array FnName

def Back.t (k : Back) (o : Out) (t : Ty) : Out := (o.c 116).n (k.tys.getD t k.tys.size)
def Back.s (k : Back) (o : Out) (s : Nat) : Out := (o.c 115).n (k.strs.getD s k.strs.size)
def Back.fn (k : Back) (o : Out) (f : FnId) : Out := o.name (k.names.getD f ⟨[], false⟩)

def Back.garg (k : Back) (o : Out) : GArg → Out
  | .ty t => k.t o t
  | .num n => o.z n

def Out.feature (o : Out) (f : Nat) : Out := o.s (features.getD f "?")

def IntW.text : IntW → String | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64" | .size => "size"
def FltW.text : FltW → String | .f16 => "16" | .bf16 => "b16" | .f32 => "32" | .f64 => "64"

def Back.key (k : Back) (o : Out) : Key → Out
  | .int s w => (o.s (if s then "int s " else "int u ")).s (IntW.text w)
  | .float w => (o.s "float ").s (FltW.text w)
  | .bool => o.s "bool"
  | .char => o.s "char"
  | .str => o.s "str"
  | .ref w t => k.t (o.s (if w then "ref mut " else "ref ")) t
  | .ptr w t => k.t (o.s (if w then "ptr mut " else "ptr const ")) t
  | .array t n => ((k.t (o.s "array ") t).s " ").n n
  | .slice t a => (k.t (o.s "slice ") t).some " align " Out.n a
  | .tuple ts => (o.s "tuple").lead " " k.t ts
  | .adt d as => ((o.s "adt d").n d).lead " " k.garg as
  | .fn ps r ns => (k.t (((o.s "fntype").lead " " k.t ps).s " -> ") r).lead " " Out.feature ns
  | .vec t n => ((k.t (o.s "vec ") t).s " ").n n
  | .mask w n => (((o.s "mask ").n w).s " ").n n

def Back.shape (k : Back) (o : Out) : Shape → Out
  | .struct ts => (o.s " struct").lead " " k.t ts
  | .enum vs => (o.s " enum").lead " |" (fun o ts => o.lead " " k.t ts) vs

def Out.site (o : Out) (s : Site) : Out :=
  ((((((o.quote s.file).s " ").n s.line).s " ").n s.col).s " ").path s.path

def Back.static (k : Back) (o : Out) (i : Nat) (s : Static) : Out :=
  let o := ((k.t (((o.s "static ").n i).s " ") s.ty).s " ").path s.path |>.nl
  let o := s.data.foldl (fun o d => (d.2.foldl (fun o c => o.hex 2 c.toNat) ((((o.s "data ").n i).s " ").n d.1 |>.s " x")).nl) o
  s.refs.foldl (fun o r =>
    let o := (((o.s "ref ").n i).s " ").n r.off
    let o := match r.target with | .inl s => k.s (o.s " ") s | .inr j => (o.s " static ").n j
    ((o.s " ").n r.add).nl) o

def Back.head (k : Back) (o : Out) (h : Head) : Out :=
  let o := ((o.s "fn ").name h.name |>.s " ").path h.path
  let o := match h.gargs with | [] => o | as => ((o.s "<").each "," k.garg as).s ">"
  let o := (((o.s "(").each ", " k.t h.params).s ")").some " -> " k.t h.ret
  let o := match h.needs with | [] => o | ns => ((o.s " needs(").each ", " Out.feature ns).s ")"
  let o := o.some " symbol " (fun o s => o.quote s.toUTF8.toList) h.symbol
  let o := o.some " library " (fun o s => o.quote s.toUTF8.toList) h.library
  let o := (((o.flag " variadic" h.variadic).flag " known" h.known).flag " altstack" h.altstack).flag " unbuilt" h.unbuilt
  ((o.some " site " Out.n h.site).flag " {" h.hasBody).nl

def Back.opnd (k : Back) (o : Out) : Opnd → Out
  | .val v => (o.c 37).n v
  | .int z _ => o.z z
  | .float w b => match w with
    | .f16 => (o.s "0x").hex 4 b
    | .bf16 => (o.s "bf16 0x").hex 4 b
    | .f32 => (o.s "0x").hex 8 b
    | .f64 => (o.s "0x").hex 16 b
  | .str s => k.s o s
  | .fn f => k.fn o f
  | .ty t => k.t o t

def Back.opnds (k : Back) (o : Out) (as : List Opnd) : Out := o.lead " " k.opnd as

def Out.at (o : Out) (s : Option Nat) : Out := o.some " !" Out.n s

def Back.inst (k : Back) (o : Out) (i : Inst) : Out :=
  let o := match i.res with | some r => ((o.s "  %").n r).s " = " | none => o.s "  "
  let o := match i.ty with | some t => k.t ((o.s i.op.word).s " ") t | none => (o.s i.op.word).s " ()"
  ((k.opnds (k.opnds (k.opnds o i.op.before) i.args) i.op.after).at i.site).nl

def Back.target (k : Back) (o : Out) (t : Target) : Out :=
  ((((o.s "b").n t.blk).s "(").each ", " k.opnd t.args).s ")"

def Back.term (k : Back) (o : Out) : Term → Out
  | .br t => k.target (o.s "  br ") t
  | .cbr c t f => k.target ((k.target ((k.opnd (o.s "  cbr ") c).s " ") t).s " ") f
  | .switch c cs d =>
    k.target ((cs.foldl (fun o x => k.target (((o.s " ").z x.1).s ":") x.2) (k.opnd (o.s "  switch ") c)).s " _:") d
  | .ret a => (o.s "  ret").some " " k.opnd a
  | .unreachable => o.s "  unreachable"

def Back.param (k : Back) (o : Out) (p : Vid × Ty) : Out := k.t (((o.c 37).n p.1).s ": ") p.2

def Back.block (k : Back) (o : Out) (i : Nat) (b : Block) : Out :=
  (k.term (b.insts.foldl k.inst ((((o.s "b").n i).s "(").each ", " k.param b.params |>.s "):\n")) b.term).nl

def Out.cterm (o : Out) : CTerm → Out
  | .zero => o.s "zero"
  | .result => o.s "result"
  | .lenResult => o.s "lenresult"
  | .par i => (o.s "p ").n i
  | .lenPar i => (o.s "lenp ").n i

def Out.claim (o : Out) (f : FnName) (c : Claim) : Out :=
  let o := ((o.s "claim ").name f).s (if c.post then " post " else if c.checked then " pre checked " else " pre ")
  ((((o.cterm c.a).s " <= ").cterm c.b).s " ").z c.w |>.nl

def Back.func (k : Back) (o : Out) (f : Fn) : Out :=
  let o := k.head o f.head
  let o := match f.body with | some bs => (o.rows k.block bs).s "}\n" | none => o
  f.claims.foldl (fun o c => o.claim f.head.name c) o

def back (own : Array Nat) (size : Nat) : Array Nat :=
  (own.foldl (fun (x : Array Nat × Nat) t => (x.1.setIfInBounds t x.2, x.2 + 1)) (.replicate size own.size, 0)).1

def Module.names (M : Module) : Array FnName := M.fns.map fun f => match f with | some f => f.head.name | none => ⟨[], false⟩

def print (N : Numbers) (M : Module) : ByteArray :=
  let B := M.tab
  let k : Back := ⟨back N.types B.types.keys.size, back N.strs B.strs.size, Module.names M⟩
  let decls := B.decls.toArray
  let o : Out := (Out.s (ByteArray.emptyWithCapacity 65536) "stave.ir 4 ") |>.quote B.target.toUTF8.toList
  let o := (o.s (if B.release then " release " else " debug ")).s
    (match M.level with | .lowered => "lowered\n" | .checked => "checked\n" | .opt => "opt\n")
  let o := N.decls.foldl (fun o i => match decls[i]? with
    | some (d, e, p) => (((o.s "decl d").n d).s (if e then " enum " else " struct ")).path p |>.nl
    | none => o) o
  let o := o.rows (fun o i t => (k.key (((o.s "type t").n i).s " ") (B.types.key t)).nl) N.types
  let o := N.shapes.foldl (fun o t => (k.shape ((o.s "shape t").n t) (B.types.shape (N.types.getD t 0))).nl) o
  let o := o.rows (fun o i s => ((((o.s "str s").n i).s " ").quote (B.strs.getD s [])).nl) N.strs
  let o := o.rows (fun o i s => ((((o.s "site ").n i).s " ").site s).nl) B.sites
  let o := o.rows k.static B.statics
  let o := o.some "main " (fun o f => (k.fn o f).nl) B.main
  let o := o.some "cell d" (fun o d => (o.n d).nl) B.cell
  N.fns.foldl (fun o f => match M.fn? f with | some f => k.func o f | none => o) o

def Numbers.whole (M : Module) : Numbers :=
  let B := M.tab
  ⟨.range B.types.keys.size, (Array.range B.types.keys.size).filter fun t => (B.types.shapes.getD t none).isSome,
    .range B.strs.size, .range B.decls.length, (Array.range M.fns.size).filter fun f => (M.fn? f).isSome⟩

def render (M : Module) : ByteArray := print (.whole M) M

end Ir.Read

import Ptx.Lex

namespace Ptx

namespace Ty

def text : Ty → String
  | .pred => "pred"
  | .b8 => "b8" | .b16 => "b16" | .b32 => "b32" | .b64 => "b64"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
  | .s8 => "s8" | .s16 => "s16" | .s32 => "s32" | .s64 => "s64"
  | .f32 => "f32" | .f64 => "f64"

end Ty

def Cls.text : Cls → String
  | .pred => "pred" | .b16 => "b16" | .b32 => "b32" | .b64 => "b64" | .f32 => "f32" | .f64 => "f64"

def Cls.mark : Cls → List Char
  | .pred => ['%', 'p'] | .b16 => ['%', 'r', 's'] | .b32 => ['%', 'r'] | .b64 => ['%', 'r', 'd']
  | .f32 => ['%', 'f'] | .f64 => ['%', 'f', 'd']

def Space.text : Space → String
  | .glob => "global" | .shared => "shared" | .loc => "local" | .param => "param" | .const => "const"

def Scope.text : Scope → String
  | .gpu => "gpu" | .sys => "sys"

def Sem.text : Sem → String
  | .relaxed => "relaxed" | .acquire => "acquire" | .release => "release" | .acqRel => "acq_rel" | .sc => "sc"

def Cmp.text : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .neu => "neu" | .nan => "nan"

def Rnd.text : Rnd → String
  | .rn => "rn" | .rni => "rni" | .rzi => "rzi" | .rmi => "rmi" | .rpi => "rpi"

def AtomOp.text : AtomOp → String
  | .add => "add" | .and => "and" | .or => "or" | .min => "min" | .max => "max" | .exch => "exch" | .cas => "cas"

def SReg.text : SReg → String
  | .tidX => "%tid.x" | .tidY => "%tid.y" | .tidZ => "%tid.z"
  | .ntidX => "%ntid.x" | .ntidY => "%ntid.y" | .ntidZ => "%ntid.z"
  | .ctaidX => "%ctaid.x" | .ctaidY => "%ctaid.y" | .ctaidZ => "%ctaid.z"
  | .nctaidX => "%nctaid.x" | .nctaidY => "%nctaid.y" | .nctaidZ => "%nctaid.z"
  | .laneid => "%laneid" | .smid => "%smid"
  | .globaltimer => "%globaltimer" | .clock64 => "%clock64"

def Un.parts : Un → List String
  | .neg => ["neg"] | .abs => ["abs"] | .not => ["not"] | .popc => ["popc"] | .clz => ["clz"]
  | .brev => ["brev"] | .sqrtRn => ["sqrt", "rn"]

def Bin.parts : Bin → List String
  | .add => ["add"] | .sub => ["sub"] | .mulLo => ["mul", "lo"] | .mulHi => ["mul", "hi"]
  | .mulWide => ["mul", "wide"] | .div => ["div"] | .rem => ["rem"] | .min => ["min"] | .max => ["max"]
  | .and => ["and"] | .or => ["or"] | .xor => ["xor"] | .shl => ["shl"] | .shr => ["shr"]
  | .addRn => ["add", "rn"] | .subRn => ["sub", "rn"] | .mulRn => ["mul", "rn"] | .divRn => ["div", "rn"]

def Tern.parts : Tern → List String
  | .madLo => ["mad", "lo"] | .fmaRn => ["fma", "rn"] | .shfL => ["shf", "l", "wrap"]
  | .shfR => ["shf", "r", "wrap"] | .prmt => ["prmt"]

inductive Code where
  | mov (t : Ty)
  | un (op : Un) (t : Ty)
  | bin (op : Bin) (t : Ty)
  | tern (op : Tern) (t : Ty)
  | cvt (r : Option Rnd) (dt src : Ty)
  | setp (c : Cmp) (t : Ty)
  | selp (t : Ty)
  | ld (ord : Option Order) (sp : Space) (n : Nat) (t : Ty)
  | st (ord : Option Order) (sp : Space) (n : Nat) (t : Ty)
  | cvta (sp : Space)
  | cvtaTo (sp : Space)
  | isspacep (sp : Space)
  | bra | exit | ret | call
  | barSync | barWarpSync
  | fence (o : Order)
  | atom (ord : Option Order) (sp : Space) (op : AtomOp) (t : Ty)
  | shflIdx | voteBallot | matchAny | activemask | nanosleep | stacksave
  | other (text : String)
  deriving DecidableEq, Repr, Inhabited

def ordParts : Option Order → List String
  | none => []
  | some o => [o.sem.text, o.scope.text]

def vecParts (n : Nat) : List String := if n = 2 then ["v2"] else if n = 4 then ["v4"] else []

def Code.parts : Code → List String
  | .mov t => ["mov", t.text]
  | .un op t => op.parts ++ [t.text]
  | .bin op t => op.parts ++ [t.text]
  | .tern op t => op.parts ++ [t.text]
  | .cvt none dt src => ["cvt", dt.text, src.text]
  | .cvt (some r) dt src => ["cvt", r.text, dt.text, src.text]
  | .setp c t => ["setp", c.text, t.text]
  | .selp t => ["selp", t.text]
  | .ld o sp n t => "ld" :: (ordParts o ++ sp.text :: (vecParts n ++ [t.text]))
  | .st o sp n t => "st" :: (ordParts o ++ sp.text :: (vecParts n ++ [t.text]))
  | .cvta sp => ["cvta", sp.text, "u64"]
  | .cvtaTo sp => ["cvta", "to", sp.text, "u64"]
  | .isspacep sp => ["isspacep", sp.text]
  | .bra => ["bra"]
  | .exit => ["exit"]
  | .ret => ["ret"]
  | .call => ["call"]
  | .barSync => ["bar", "sync"]
  | .barWarpSync => ["bar", "warp", "sync"]
  | .fence o => ["fence", o.sem.text, o.scope.text]
  | .atom o sp op t => "atom" :: (ordParts o ++ [sp.text, op.text, t.text])
  | .shflIdx => ["shfl", "sync", "idx", "b32"]
  | .voteBallot => ["vote", "sync", "ballot", "b32"]
  | .matchAny => ["match", "any", "sync", "b32"]
  | .activemask => ["activemask", "b32"]
  | .nanosleep => ["nanosleep", "u32"]
  | .stacksave => ["stacksave", "u64"]
  | .other s => ["other", s]

def Reg.text (r : Reg) : List Char := r.cls.mark ++ dec r.id

def Imm.text : Imm → List Char
  | .dec (.ofNat n) => Ptx.dec n
  | .dec (.negSucc n) => '-' :: Ptx.dec (n + 1)
  | .hex n v => '0' :: 'x' :: hexes n v
  | .f32 b => '0' :: 'f' :: hexes 8 b.toNat
  | .f64 b => '0' :: 'd' :: hexes 16 b.toNat

def Opnd.text : Opnd → List Char
  | .reg r => r.text
  | .imm i => i.text
  | .sreg s => s.text.toList
  | .sym n => n.toList

def Base.text : Base → List Char
  | .reg r => r.text
  | .sym n => n.toList

inductive Arg where
  | opnd (o : Opnd)
  | addr (a : Addr)
  | brace (os : List Opnd)
  | paren (ns : List String)
  deriving DecidableEq, Repr, Inhabited

def sepBy {α : Type} (f : α → List Piece) : List α → List Piece
  | [] => []
  | [a] => f a
  | a :: as => f a ++ .p ',' :: .sp :: sepBy f as

namespace Arg

def pieces : Arg → List Piece
  | .opnd o => [.w o.text]
  | .addr ⟨b, 0⟩ => [.p '[', .w b.text, .p ']']
  | .addr ⟨b, n + 1⟩ => [.p '[', .w b.text, .p '+', .w (dec (n + 1)), .p ']']
  | .brace os => .p '{' :: (sepBy (fun o => [.w o.text]) os ++ [.p '}'])
  | .paren ns => .p '(' :: (sepBy (fun n => [.w n.toList]) ns ++ [.p ')'])

end Arg

def regs (ds : List Reg) : Arg :=
  match ds with
  | [d] => .opnd (.reg d)
  | ds => .brace (ds.map .reg)

def vals (vs : List Opnd) : Arg :=
  match vs with
  | [v] => .opnd v
  | vs => .brace vs

namespace Instr

def code : Instr → Code
  | .mov t _ _ => .mov t
  | .pack _ _ _ | .unpack _ _ _ => .mov .b64
  | .un op t _ _ => .un op t
  | .bin op t _ _ _ => .bin op t
  | .tern op t _ _ _ _ => .tern op t
  | .cvt r dt src _ _ => .cvt r dt src
  | .setp c t _ _ _ => .setp c t
  | .selp t _ _ _ _ => .selp t
  | .ld o sp t ds _ => .ld o sp ds.length t
  | .st o sp t _ vs => .st o sp vs.length t
  | .cvta sp _ _ => .cvta sp
  | .cvtaTo sp _ _ => .cvtaTo sp
  | .isspacep sp _ _ => .isspacep sp
  | .bra _ => .bra
  | .exit => .exit
  | .ret => .ret
  | .call _ _ _ => .call
  | .barSync _ _ => .barSync
  | .barWarpSync _ => .barWarpSync
  | .fence o => .fence o
  | .atom o sp op t _ _ _ _ => .atom o sp op t
  | .shflIdx _ _ _ _ _ => .shflIdx
  | .voteBallot _ _ _ => .voteBallot
  | .matchAny _ _ _ => .matchAny
  | .activemask _ => .activemask
  | .nanosleep _ => .nanosleep
  | .stacksave _ => .stacksave
  | .other s => .other s

def callArgs (as : List String) : Callee → List Arg
  | .direct f => [.opnd (.sym f), .paren as]
  | .indirect r p => [.opnd (.reg r), .paren as, .opnd (.sym p)]

def args : Instr → List Arg
  | .mov _ d a => [.opnd (.reg d), .opnd a]
  | .pack d lo hi => [.opnd (.reg d), .brace [.reg lo, .reg hi]]
  | .unpack lo hi a => [.brace [.reg lo, .reg hi], .opnd (.reg a)]
  | .un _ _ d a => [.opnd (.reg d), .opnd a]
  | .bin _ _ d a b => [.opnd (.reg d), .opnd a, .opnd b]
  | .tern _ _ d a b c => [.opnd (.reg d), .opnd a, .opnd b, .opnd c]
  | .cvt _ _ _ d a => [.opnd (.reg d), .opnd a]
  | .setp _ _ p a b => [.opnd (.reg p), .opnd a, .opnd b]
  | .selp _ d a b p => [.opnd (.reg d), .opnd a, .opnd b, .opnd (.reg p)]
  | .ld _ _ _ ds a => [regs ds, .addr a]
  | .st _ _ _ a vs => [.addr a, vals vs]
  | .cvta _ d a => [.opnd (.reg d), .opnd a]
  | .cvtaTo _ d a => [.opnd (.reg d), .opnd a]
  | .isspacep _ p a => [.opnd (.reg p), .opnd (.reg a)]
  | .bra l => [.opnd (.sym l)]
  | .exit | .ret => []
  | .call none f as => callArgs as f
  | .call (some r) f as => .paren [r] :: callArgs as f
  | .barSync i none => [.opnd i]
  | .barSync i (some n) => [.opnd i, .opnd n]
  | .barWarpSync m => [.opnd m]
  | .fence _ => []
  | .atom _ _ _ _ d a b none => [.opnd (.reg d), .addr a, .opnd b]
  | .atom _ _ _ _ d a b (some c) => [.opnd (.reg d), .addr a, .opnd b, .opnd c]
  | .shflIdx d a l c m => [.opnd (.reg d), .opnd (.reg a), .opnd l, .opnd c, .opnd m]
  | .voteBallot d p m => [.opnd (.reg d), .opnd (.reg p), .opnd m]
  | .matchAny d a m => [.opnd (.reg d), .opnd (.reg a), .opnd m]
  | .activemask d => [.opnd (.reg d)]
  | .nanosleep a => [.opnd a]
  | .stacksave d => [.opnd (.reg d)]
  | .other _ => []

def argPieces : List Arg → List Piece
  | [] => []
  | as => .sp :: sepBy Arg.pieces as

def pieces (i : Instr) : List Piece :=
  .w (joinDot (i.code.parts.map String.toList)) :: (argPieces i.args ++ [.p ';'])

end Instr

def dotted (s : String) : List Char := '.' :: s.toList

def alignPieces : Option Nat → List Piece
  | none => []
  | some n => [.w (dotted "align"), .sp, .w (dec n), .sp]

def lenPieces : Option Nat → List Piece
  | none => []
  | some n => [.p '[', .w (dec n), .p ']']

def ParamDecl.pieces (d : ParamDecl) : List Piece :=
  .w (dotted "param") :: .sp :: (alignPieces d.align ++ .w (dotted d.ty.text) :: .sp :: .w d.name.toList
    :: lenPieces d.len)

def Init.pieces : Init → List Piece
  | .word v => [.w (dec v)]
  | .generic n 0 => [.w "generic".toList, .p '(', .w n.toList, .p ')']
  | .generic n (k + 1) => [.w "generic".toList, .p '(', .w n.toList, .p ')', .p '+', .w (dec (k + 1))]

def initPieces : List Init → List Piece
  | [] => []
  | is => .sp :: .p '=' :: .sp :: .p '{' :: (sepBy Init.pieces is ++ [.p '}'])

def VarDecl.pieces (d : VarDecl) : List Piece :=
  .w (dotted d.space.text) :: .sp :: (alignPieces d.align ++ .w (dotted d.ty.text) :: .sp :: .w d.name.toList
    :: (lenPieces d.len ++ initPieces d.init))

def paramsPieces (ps : List ParamDecl) : List Piece := .p '(' :: (sepBy ParamDecl.pieces ps ++ [.p ')'])

namespace Stmt

def guardPieces : Option Guard → List Piece
  | none => []
  | some ⟨false, p⟩ => [.p '@', .w p.text, .sp]
  | some ⟨true, p⟩ => [.p '@', .p '!', .w p.text, .sp]

def pieces : Stmt → List Piece
  | .label n => [.w n.toList, .p ':']
  | .instr g i => guardPieces g ++ i.pieces
  | .openScope => [.p '{']
  | .closeScope => [.p '}']
  | .param d => d.pieces ++ [.p ';']
  | .proto l rs ps => .w l.toList :: .p ':' :: .sp :: .w (dotted "callprototype") :: .sp
      :: (paramsPieces rs ++ .sp :: .w ['_'] :: .sp :: (paramsPieces ps ++ [.p ';']))

end Stmt

inductive Ln where
  | version (major minor : Nat)
  | target (name : String)
  | size (n : Nat)
  | var (d : VarDecl)
  | reg (c : Cls) (n : Nat)
  | entry (visible : Bool) (name : String)
  | eparam (d : ParamDecl) (comma : Bool)
  | eclose
  | func (visible : Bool) (name : String) (rets params : List ParamDecl) (semi : Bool)
  | stmt (s : Stmt)
  deriving DecidableEq, Repr, Inhabited

namespace Ln

def visPieces : Bool → List Piece
  | true => [.w (dotted "visible"), .sp]
  | false => []

def retPieces : List ParamDecl → List Piece
  | [] => []
  | rs => paramsPieces rs ++ [.sp]

def pieces : Ln → List Piece
  | .version a b => [.w (dotted "version"), .sp, .w (dec a ++ '.' :: dec b)]
  | .target n => [.w (dotted "target"), .sp, .w n.toList]
  | .size n => [.w (dotted "address_size"), .sp, .w (dec n)]
  | .var d => d.pieces ++ [.p ';']
  | .reg c n => [.w (dotted "reg"), .sp, .w (dotted c.text), .sp, .w c.mark, .p '<', .w (dec n), .p '>', .p ';']
  | .entry v n => visPieces v ++ [.w (dotted "entry"), .sp, .w n.toList, .p '(']
  | .eparam d c => d.pieces ++ if c then [.p ','] else []
  | .eclose => [.p ')']
  | .func v n rs ps semi => visPieces v ++ .w (dotted "func") :: .sp
      :: (retPieces rs ++ .w n.toList :: (paramsPieces ps ++ if semi then [.p ';'] else []))
  | .stmt s => s.pieces

def chars (l : Ln) : List Char := charsOf l.pieces

def tabbed : Ln → Bool
  | .var _ | .reg _ _ | .eparam _ _ => true
  | .stmt (.instr _ _) | .stmt (.param _) | .stmt (.proto _ _ _) => true
  | _ => false

end Ln

def paramLns : List ParamDecl → List Ln
  | [] => []
  | [p] => [.eparam p false]
  | p :: ps => .eparam p true :: paramLns ps

def Head.lns (h : Head) (semi : Bool) : List Ln :=
  match h.kind with
  | .entry => .entry h.visible h.name :: (paramLns h.params ++ [.eclose])
  | .func => [.func h.visible h.name h.rets h.params semi]

namespace Func

def decls (f : Func) : List Ln := f.regs.map (fun (c, n) => .reg c n) ++ f.vars.map .var

def lns (f : Func) : List Ln :=
  f.head.lns false ++ .stmt .openScope :: (f.decls ++ (f.body.toList.map .stmt ++ [.stmt .closeScope]))

end Func

def Item.lns : Item → List Ln
  | .var d => [.var d]
  | .declare h => h.lns true
  | .define f => f.lns

namespace Module

def headLns (m : Module) : List Ln := [.version m.major m.minor, .target m.target, .size m.addressSize]

def lns (m : Module) : List Ln := m.headLns ++ m.items.flatMap Item.lns

end Module

def Ln.text (l : Ln) : List Char := if l.tabbed then '\t' :: l.chars else l.chars

def scopeText (d : Nat) : List Stmt → List (List Char)
  | [] => []
  | .openScope :: r => ('\t' :: (Ln.stmt .openScope).text) :: scopeText (d + 1) r
  | .closeScope :: r => ('\t' :: (Ln.stmt .closeScope).text) :: scopeText (d - 1) r
  | s :: r => (Ln.stmt s).text :: scopeText d r

def Func.rows (f : Func) : List (List Char) :=
  [] :: (f.head.lns false).map Ln.text ++ (Ln.stmt .openScope).text :: f.decls.map Ln.text
    ++ [] :: scopeText 0 f.body.toList ++ [(Ln.stmt .closeScope).text]

def Item.rows : Item → List (List Char)
  | .define f => f.rows
  | i => i.lns.map Ln.text

def Module.rows (m : Module) : List (List Char) :=
  m.headLns.map Ln.text ++ m.items.flatMap Item.rows

def unlines (ls : List (List Char)) : List Char := ls.flatMap (· ++ ['\n'])

def print (m : Module) : String := String.ofList (unlines m.rows)

end Ptx

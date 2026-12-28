import Ptx.Print

namespace Ptx

def readTy (s : String) : Option Ty :=
  match s with
  | "pred" => some .pred
  | "b8" => some .b8 | "b16" => some .b16 | "b32" => some .b32 | "b64" => some .b64
  | "u8" => some .u8 | "u16" => some .u16 | "u32" => some .u32 | "u64" => some .u64
  | "s8" => some .s8 | "s16" => some .s16 | "s32" => some .s32 | "s64" => some .s64
  | "f32" => some .f32 | "f64" => some .f64
  | _ => none

def readCls (s : String) : Option Cls :=
  match s with
  | "pred" => some .pred | "b16" => some .b16 | "b32" => some .b32 | "b64" => some .b64
  | "f32" => some .f32 | "f64" => some .f64
  | _ => none

def readSpace (s : String) : Option Space :=
  match s with
  | "global" => some .glob | "shared" => some .shared | "local" => some .loc
  | "param" => some .param | "const" => some .const
  | _ => none

def readScope (s : String) : Option Scope :=
  match s with
  | "gpu" => some .gpu | "sys" => some .sys
  | _ => none

def readSem (s : String) : Option Sem :=
  match s with
  | "relaxed" => some .relaxed | "acquire" => some .acquire | "release" => some .release
  | "acq_rel" => some .acqRel | "sc" => some .sc
  | _ => none

def readCmp (s : String) : Option Cmp :=
  match s with
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt | "le" => some .le
  | "gt" => some .gt | "ge" => some .ge | "neu" => some .neu | "nan" => some .nan
  | _ => none

def readRnd (s : String) : Option Rnd :=
  match s with
  | "rn" => some .rn | "rni" => some .rni | "rzi" => some .rzi | "rmi" => some .rmi | "rpi" => some .rpi
  | _ => none

def readAtomOp (s : String) : Option AtomOp :=
  match s with
  | "add" => some .add | "and" => some .and | "or" => some .or | "min" => some .min | "max" => some .max
  | "exch" => some .exch | "cas" => some .cas
  | _ => none

def readOp1 (o : String) (t : Ty) : Option Code :=
  match o with
  | "mov" => some (.mov t)
  | "selp" => some (.selp t)
  | "neg" => some (.un .neg t)
  | "abs" => some (.un .abs t)
  | "not" => some (.un .not t)
  | "popc" => some (.un .popc t)
  | "clz" => some (.un .clz t)
  | "brev" => some (.un .brev t)
  | "add" => some (.bin .add t)
  | "sub" => some (.bin .sub t)
  | "div" => some (.bin .div t)
  | "rem" => some (.bin .rem t)
  | "min" => some (.bin .min t)
  | "max" => some (.bin .max t)
  | "and" => some (.bin .and t)
  | "or" => some (.bin .or t)
  | "xor" => some (.bin .xor t)
  | "shl" => some (.bin .shl t)
  | "shr" => some (.bin .shr t)
  | "prmt" => some (.tern .prmt t)
  | _ => none

def readMul (m : String) (t : Ty) : Option Code :=
  match m with
  | "lo" => some (.bin .mulLo t)
  | "hi" => some (.bin .mulHi t)
  | "wide" => some (.bin .mulWide t)
  | "rn" => some (.bin .mulRn t)
  | _ => none

def readOrd (ps : List String) : Option Order × List String :=
  match ps with
  | a :: b :: r => match readSem a, readScope b with
    | some s, some c => (some ⟨s, c⟩, r)
    | _, _ => (none, ps)
  | _ => (none, ps)

def readVec (ps : List String) : Nat × List String :=
  match ps with
  | "v2" :: r => (2, r)
  | "v4" :: r => (4, r)
  | _ => (1, ps)

def readMemCode (load : Bool) (ps : List String) : Option Code :=
  let (o, r) := readOrd ps
  match r with
  | [] => none
  | sp :: r =>
    let (n, r) := readVec r
    match readSpace sp, r with
    | some sp, [t] => (readTy t).map fun t => if load then .ld o sp n t else .st o sp n t
    | _, _ => none

def readAtom (ps : List String) : Option Code :=
  let (o, r) := readOrd ps
  match r with
  | [sp, op, t] => match readSpace sp, readAtomOp op, readTy t with
    | some sp, some op, some t => some (.atom o sp op t)
    | _, _, _ => none
  | _ => none

def readCvta (ps : List String) : Option Code :=
  match ps with
  | ["to", sp, "u64"] => (readSpace sp).map .cvtaTo
  | [sp, "u64"] => (readSpace sp).map .cvta
  | _ => none

def readCvt (ps : List String) : Option Code :=
  match ps with
  | [d, s] => match readTy d, readTy s with
    | some d, some s => some (.cvt none d s)
    | _, _ => none
  | [r, d, s] => match readRnd r, readTy d, readTy s with
    | some r, some d, some s => some (.cvt (some r) d s)
    | _, _, _ => none
  | _ => none

def readTail (o : String) (ps : List String) : Option Code :=
  match o, ps with
  | "add", ["rn", t] => (readTy t).map (.bin .addRn)
  | "sub", ["rn", t] => (readTy t).map (.bin .subRn)
  | "div", ["rn", t] => (readTy t).map (.bin .divRn)
  | "sqrt", ["rn", t] => (readTy t).map (.un .sqrtRn)
  | "mul", [m, t] => (readTy t).bind (readMul m)
  | "mad", ["lo", t] => (readTy t).map (.tern .madLo)
  | "fma", ["rn", t] => (readTy t).map (.tern .fmaRn)
  | "shf", ["l", "wrap", t] => (readTy t).map (.tern .shfL)
  | "shf", ["r", "wrap", t] => (readTy t).map (.tern .shfR)
  | "setp", [c, t] => (readCmp c).bind fun c => (readTy t).map (.setp c)
  | "isspacep", [sp] => (readSpace sp).map .isspacep
  | "fence", [s, c] => (readSem s).bind fun s => (readScope c).map fun c => .fence ⟨s, c⟩
  | "bar", ["sync"] => some .barSync
  | "bar", ["warp", "sync"] => some .barWarpSync
  | "shfl", ["sync", "idx", "b32"] => some .shflIdx
  | "vote", ["sync", "ballot", "b32"] => some .voteBallot
  | "match", ["any", "sync", "b32"] => some .matchAny
  | "activemask", ["b32"] => some .activemask
  | "nanosleep", ["u32"] => some .nanosleep
  | "stacksave", ["u64"] => some .stacksave
  | "bra", [] => some .bra
  | "exit", [] => some .exit
  | "ret", [] => some .ret
  | "call", [] => some .call
  | _, [t] => (readTy t).bind (readOp1 o)
  | _, _ => none

def readCode (ps : List String) : Option Code :=
  match ps with
  | [] => none
  | o :: r =>
    if o = "ld" then readMemCode true r
    else if o = "st" then readMemCode false r
    else if o = "atom" then readAtom r
    else if o = "cvta" then readCvta r
    else if o = "cvt" then readCvt r
    else readTail o r

def readReg (cs : List Char) : Option Reg :=
  let go (c : Cls) (ds : List Char) : Option Reg := (readDec ds).map (⟨c, ·⟩)
  match cs with
  | '%' :: 'p' :: ds => go .pred ds
  | '%' :: 'r' :: 's' :: ds => go .b16 ds
  | '%' :: 'r' :: 'd' :: ds => go .b64 ds
  | '%' :: 'r' :: ds => go .b32 ds
  | '%' :: 'f' :: 'd' :: ds => go .f64 ds
  | '%' :: 'f' :: ds => go .f32 ds
  | _ => none

def allSRegs : List SReg :=
  [.tidX, .tidY, .tidZ, .ntidX, .ntidY, .ntidZ, .ctaidX, .ctaidY, .ctaidZ, .nctaidX, .nctaidY, .nctaidZ,
   .laneid, .smid, .globaltimer, .clock64]

def readSReg (cs : List Char) : Option SReg := allSRegs.find? fun s => s.text.toList == cs

def readImm (cs : List Char) : Option Imm :=
  match cs with
  | '0' :: 'x' :: hs => (digits 16 0 hs).map (.hex hs.length)
  | '0' :: 'f' :: hs => (digits 16 0 hs).map fun v => .f32 (BitVec.ofNat 32 v)
  | '0' :: 'd' :: hs => (digits 16 0 hs).map fun v => .f64 (BitVec.ofNat 64 v)
  | '-' :: ds => (readDec ds).bind fun n => match n with
    | 0 => none
    | n + 1 => some (.dec (.negSucc n))
  | ds => (readDec ds).map fun n => .dec (.ofNat n)

def nameStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'

def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

def goodName (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: _ => nameStart c && cs.all nameChar

def readName (cs : List Char) : Option String := if goodName cs then some (String.ofList cs) else none

def readBase (cs : List Char) : Option Base :=
  match readReg cs with
  | some r => some (.reg r)
  | none => (readName cs).map .sym

def readOpnd (cs : List Char) : Option Opnd :=
  match readReg cs with
  | some r => some (.reg r)
  | none => match readSReg cs with
    | some s => some (.sreg s)
    | none => match readImm cs with
      | some i => some (.imm i)
      | none => (readName cs).map .sym

def readGroup (e : Char) : List Tok → Option (List (List Char) × List Tok)
  | .w a :: .p c :: r =>
    if c = e then some ([a], r)
    else if c = ',' then (readGroup e r).map fun (as, r) => (a :: as, r)
    else none
  | _ => none

def readArg : List Tok → Option (Arg × List Tok)
  | .w a :: r => (readOpnd a).map fun o => (.opnd o, r)
  | .p c :: r =>
    if c = '[' then match r with
      | .w b :: .p d :: r =>
        if d = ']' then (readBase b).map fun b => (.addr ⟨b, 0⟩, r)
        else if d = '+' then match r with
          | .w n :: .p f :: r => if f = ']' then
              (readBase b).bind fun b => (readDec n).map fun n => (.addr ⟨b, n⟩, r) else none
          | _ => none
        else none
      | _ => none
    else if c = '{' then
      (readGroup '}' r).bind fun (ws, r) => (readAll readOpnd ws).map fun os => (.brace os, r)
    else if c = '(' then match r with
      | .p d :: r => if d = ')' then some (.paren [], r) else none
      | r => (readGroup ')' r).bind fun (ws, r) => (readAll readName ws).map fun ns => (.paren ns, r)
    else none
  | [] => none

def readArgs : Nat → List Tok → Option (List Arg)
  | 0, _ => none
  | n + 1, ts => (readArg ts).bind fun (a, r) => match r with
    | [.p c] => if c = ';' then some [a] else none
    | .p c :: r => if c = ',' then (readArgs n r).map (a :: ·) else none
    | _ => none

def buildCall (ret : Option String) (as : List Arg) : Option Instr :=
  match as with
  | [.opnd (.sym f), .paren ps] => some (.call ret (.direct f) ps)
  | [.opnd (.reg r), .paren ps, .opnd (.sym p)] => some (.call ret (.indirect r p) ps)
  | _ => none

def regOf : Opnd → Option Reg
  | .reg r => some r
  | _ => none

def build (c : Code) (as : List Arg) : Option Instr :=
  match c, as with
  | .mov t, [.opnd (.reg d), .opnd a] => some (.mov t d a)
  | .mov .b64, [.opnd (.reg d), .brace [.reg lo, .reg hi]] => some (.pack d lo hi)
  | .mov .b64, [.brace [.reg lo, .reg hi], .opnd (.reg a)] => some (.unpack lo hi a)
  | .un op t, [.opnd (.reg d), .opnd a] => some (.un op t d a)
  | .bin op t, [.opnd (.reg d), .opnd a, .opnd b] => some (.bin op t d a b)
  | .tern op t, [.opnd (.reg d), .opnd a, .opnd b, .opnd c] => some (.tern op t d a b c)
  | .cvt r dt src, [.opnd (.reg d), .opnd a] => some (.cvt r dt src d a)
  | .setp c t, [.opnd (.reg p), .opnd a, .opnd b] => some (.setp c t p a b)
  | .selp t, [.opnd (.reg d), .opnd a, .opnd b, .opnd (.reg p)] => some (.selp t d a b p)
  | .ld o sp n t, [.opnd (.reg d), .addr a] => if n = 1 then some (.ld o sp t [d] a) else none
  | .ld o sp n t, [.brace ds, .addr a] =>
    (readAll regOf ds).bind fun ds =>
      if ds.length = n then some (.ld o sp t ds a) else none
  | .st o sp n t, [.addr a, .opnd v] => if n = 1 then some (.st o sp t a [v]) else none
  | .st o sp n t, [.addr a, .brace vs] => if vs.length = n then some (.st o sp t a vs) else none
  | .cvta sp, [.opnd (.reg d), .opnd a] => some (.cvta sp d a)
  | .cvtaTo sp, [.opnd (.reg d), .opnd a] => some (.cvtaTo sp d a)
  | .isspacep sp, [.opnd (.reg p), .opnd (.reg a)] => some (.isspacep sp p a)
  | .bra, [.opnd (.sym l)] => some (.bra l)
  | .exit, [] => some .exit
  | .ret, [] => some .ret
  | .call, .paren [r] :: as => buildCall (some r) as
  | .call, as => buildCall none as
  | .barSync, [.opnd i] => some (.barSync i none)
  | .barSync, [.opnd i, .opnd n] => some (.barSync i (some n))
  | .barWarpSync, [.opnd m] => some (.barWarpSync m)
  | .fence o, [] => some (.fence o)
  | .atom o sp op t, [.opnd (.reg d), .addr a, .opnd b] => some (.atom o sp op t d a b none)
  | .atom o sp op t, [.opnd (.reg d), .addr a, .opnd b, .opnd c] => some (.atom o sp op t d a b (some c))
  | .shflIdx, [.opnd (.reg d), .opnd (.reg a), .opnd l, .opnd c, .opnd m] => some (.shflIdx d a l c m)
  | .voteBallot, [.opnd (.reg d), .opnd (.reg p), .opnd m] => some (.voteBallot d p m)
  | .matchAny, [.opnd (.reg d), .opnd (.reg a), .opnd m] => some (.matchAny d a m)
  | .activemask, [.opnd (.reg d)] => some (.activemask d)
  | .nanosleep, [.opnd a] => some (.nanosleep a)
  | .stacksave, [.opnd (.reg d)] => some (.stacksave d)
  | _, _ => none

def readInstr (o : List Char) (r : List Tok) : Option Instr :=
  (readCode ((splitDot o).map String.ofList)).bind fun c =>
    match r with
    | [.p e] => if e = ';' then build c [] else none
    | r => (readArgs r.length r).bind (build c)

def readDotted (cs : List Char) : Option String :=
  match cs with
  | '.' :: s => some (String.ofList s)
  | _ => none

def readAlign (ts : List Tok) : Option (Option Nat × List Tok) :=
  match ts with
  | .w a :: .w n :: r => if a = dotted "align" then (readDec n).map fun n => (some n, r) else some (none, ts)
  | _ => some (none, ts)

def readLen (ts : List Tok) : Option (Option Nat × List Tok) :=
  match ts with
  | .p o :: r => if o = '[' then match r with
      | .w n :: .p c :: r => if c = ']' then (readDec n).map fun n => (some n, r) else none
      | _ => none
    else some (none, ts)
  | _ => some (none, ts)

def readTyped (ts : List Tok) : Option (Option Nat × Ty × String × Option Nat × List Tok) :=
  (readAlign ts).bind fun (al, r) => match r with
    | .w t :: .w n :: r =>
      ((readDotted t).bind readTy).bind fun t => (readName n).bind fun n =>
        (readLen r).map fun (len, r) => (al, t, n, len, r)
    | _ => none

def readParam (ts : List Tok) : Option (ParamDecl × List Tok) :=
  match ts with
  | .w p :: r => if p = dotted "param" then
      (readTyped r).map fun (al, t, n, len, r) => (⟨al, t, n, len⟩, r) else none
  | _ => none

def readParamList : Nat → List Tok → Option (List ParamDecl × List Tok)
  | 0, _ => none
  | n + 1, ts => (readParam ts).bind fun (d, r) => match r with
    | .p c :: r =>
      if c = ')' then some ([d], r)
      else if c = ',' then (readParamList n r).map fun (ds, r) => (d :: ds, r)
      else none
    | _ => none

def readParams (ts : List Tok) : Option (List ParamDecl × List Tok) :=
  match ts with
  | .p o :: r => if o = '(' then match r with
      | .p c :: r => if c = ')' then some ([], r) else none
      | r => readParamList r.length r
    else none
  | _ => none

def readInit (ts : List Tok) : Option (Init × List Tok) :=
  match ts with
  | .w a :: .p o :: .w n :: .p c :: r =>
    if o = '(' then
      if a = "generic".toList ∧ c = ')' then
        (readName n).bind fun n => match r with
          | .p s :: .w k :: r' => if s = '+' then (readDec k).map fun k => (.generic n k, r') else some (.generic n 0, r)
          | _ => some (.generic n 0, r)
      else none
    else (readDec a).map fun v => (.word v, .p o :: .w n :: .p c :: r)
  | .w a :: r => (readDec a).map fun v => (.word v, r)
  | _ => none

def readInits : Nat → List Tok → Option (List Init × List Tok)
  | 0, _ => none
  | n + 1, ts => (readInit ts).bind fun (d, r) => match r with
    | .p c :: r =>
      if c = '}' then some ([d], r)
      else if c = ',' then (readInits n r).map fun (ds, r) => (d :: ds, r)
      else none
    | _ => none

def readInitList (ts : List Tok) : Option (List Init × List Tok) :=
  match ts with
  | .p e :: .p o :: r => if e = '=' ∧ o = '{' then readInits r.length r else none
  | _ => some ([], ts)

def isEnd (ts : List Tok) : Bool :=
  match ts with
  | [.p c] => c == ';'
  | _ => false

def readVar (sp : Space) (r : List Tok) : Option VarDecl :=
  (readTyped r).bind fun (al, t, n, len, r) => (readInitList r).bind fun (is, r) =>
    if isEnd r then some ⟨sp, al, t, n, len, is⟩ else none

def readProto (l : List Char) (r : List Tok) : Option Stmt :=
  (readName l).bind fun l => (readParams r).bind fun (rs, r) => match r with
    | .w u :: r => if u = ['_'] then
        (readParams r).bind fun (ps, r) => if isEnd r then some (.proto l rs ps) else none
      else none
    | _ => none

def readParamLn (r : List Tok) : Option Ln :=
  (readParam r).bind fun (d, r) => match r with
    | [] => some (.eparam d false)
    | [.p c] => if c = ',' then some (.eparam d true) else if c = ';' then some (.stmt (.param d)) else none
    | _ => none

def readRegLn (r : List Tok) : Option Ln :=
  match r with
  | [.w c, .w _, .p _, .w n, .p _, .p _] =>
    ((readDotted c).bind readCls).bind fun c => (readDec n).map (.reg c)
  | _ => none

def readFuncLn (vis : Bool) (r : List Tok) : Option Ln :=
  let go (rs : List ParamDecl) (r : List Tok) : Option Ln := match r with
    | .w n :: r => (readName n).bind fun n => (readParams r).bind fun (ps, r) => match r with
      | [] => some (.func vis n rs ps false)
      | r => if isEnd r then some (.func vis n rs ps true) else none
    | _ => none
  match r with
  | .p _ :: _ => (readParams r).bind fun (rs, r) => go rs r
  | r => go [] r

def readDefLn (vis : Bool) (o : List Char) (r : List Tok) : Option Ln :=
  if o = dotted "entry" then match r with
    | [.w n, .p _] => (readName n).map (.entry vis)
    | _ => none
  else if o = dotted "func" then readFuncLn vis r
  else none

def readGuarded (r : List Tok) : Option Stmt :=
  match r with
  | .p _ :: .w g :: .w o :: r =>
    (readReg g).bind fun g => (readInstr o r).map fun i => .instr (some ⟨true, g⟩) i
  | .w g :: .w o :: r =>
    (readReg g).bind fun g => (readInstr o r).map fun i => .instr (some ⟨false, g⟩) i
  | _ => none

def readVersion (cs : List Char) : Option Ln :=
  match splitDot cs with
  | [a, b] => (readDec a).bind fun a => (readDec b).map (.version a)
  | _ => none

def readDirective (o : List Char) (r : List Tok) : Option Ln :=
  if o = dotted "param" then readParamLn (.w o :: r)
  else if o = dotted "reg" then readRegLn r
  else if o = dotted "version" then match r with
    | [.w v] => readVersion v
    | _ => none
  else if o = dotted "target" then match r with
    | [.w v] => (readName v).map .target
    | _ => none
  else if o = dotted "address_size" then match r with
    | [.w v] => (readDec v).map .size
    | _ => none
  else if o = dotted "visible" then match r with
    | .w o :: r => readDefLn true o r
    | _ => none
  else match (readDotted o).bind readSpace with
    | some sp => (readVar sp r).map .var
    | none => readDefLn false o r

def readToks (ts : List Tok) : Option Ln :=
  match ts with
  | [] => none
  | .p c :: r =>
    if c = '@' then (readGuarded r).map .stmt
    else if c = '{' then some (.stmt .openScope)
    else if c = '}' then some (.stmt .closeScope)
    else if c = ')' then some .eclose
    else none
  | .w o :: r =>
    if o.head? = some '.' then readDirective o r
    else match r with
      | .p c :: r' =>
        if c = ':' then match r' with
          | [] => (readName o).map fun n => .stmt (.label n)
          | .w _ :: r => (readProto o r).map .stmt
          | _ => none
        else (readInstr o r).map fun i => .stmt (.instr none i)
      | r => (readInstr o r).map fun i => .stmt (.instr none i)

def readLine (cs : List Char) : Option Ln :=
  match lex cs with
  | none => none
  | some ts => match readToks ts with
    | some l => if l.chars = cs then some l else none
    | none => none

def takeRegs : List Ln → List (Cls × Nat) × List Ln
  | .reg c n :: r => let (a, r) := takeRegs r; ((c, n) :: a, r)
  | r => ([], r)

def takeVars : List Ln → List VarDecl × List Ln
  | .var d :: r => let (a, r) := takeVars r; (d :: a, r)
  | r => ([], r)

def takeBody : Nat → List Ln → Except Nat (List Stmt × List Ln)
  | d, .stmt s :: r => match s, d with
    | .closeScope, 0 => .ok ([], r)
    | s, d =>
      let d := match s with
        | .openScope => d + 1
        | .closeScope => d - 1
        | _ => d
      match takeBody d r with
      | .ok (b, r) => .ok (s :: b, r)
      | .error n => .error n
  | _, r => .error r.length

def takeParams : List Ln → Except Nat (List ParamDecl × List Ln)
  | .eclose :: r => .ok ([], r)
  | .eparam p _ :: r => match takeParams r with
    | .ok (ps, r) => .ok (p :: ps, r)
    | .error n => .error n
  | r => .error r.length

def takeFunc (h : Head) : List Ln → Except Nat (Func × List Ln)
  | .stmt .openScope :: r =>
    let (rs, r) := takeRegs r
    let (vs, r) := takeVars r
    match takeBody 0 r with
    | .ok (b, r) => .ok (⟨h, rs, vs, b.toArray⟩, r)
    | .error n => .error n
  | r => .error r.length

def takeItem : List Ln → Except Nat (Item × List Ln)
  | .var d :: r => .ok (.var d, r)
  | .func v n rs ps true :: r => .ok (.declare ⟨.func, v, n, rs, ps⟩, r)
  | .func v n rs ps false :: r => match takeFunc ⟨.func, v, n, rs, ps⟩ r with
    | .ok (f, r) => .ok (.define f, r)
    | .error n => .error n
  | .entry v n :: r => match takeParams r with
    | .ok (ps, r) => match takeFunc ⟨.entry, v, n, [], ps⟩ r with
      | .ok (f, r) => .ok (.define f, r)
      | .error n => .error n
    | .error n => .error n
  | r => .error r.length

def takeItems : Nat → List Ln → Except Nat (List Item)
  | _, [] => .ok []
  | 0, r => .error r.length
  | n + 1, r => match takeItem r with
    | .ok (i, r) => match takeItems n r with
      | .ok is => .ok (i :: is)
      | .error n => .error n
    | .error n => .error n

def assemble (ls : List Ln) : Except Nat Module :=
  match ls with
  | .version a b :: .target t :: .size n :: r => match takeItems r.length r with
    | .ok is => let m : Module := ⟨a, b, t, n, is⟩
      if m.lns = ls then .ok m else .error 0
    | .error n => .error n
  | r => .error r.length

def splitNl : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '\n' then [] :: splitNl cs
    else match splitNl cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

def splitGo : List Char → List Char → List (List Char) → List (List Char)
  | [], w, out => (w.reverse :: out).reverse
  | c :: cs, w, out => if c = '\n' then splitGo cs [] (w.reverse :: out) else splitGo cs (c :: w) out

theorem splitNl_ne (cs : List Char) : splitNl cs ≠ [] := by
  cases cs with
  | nil => simp [splitNl]
  | cons c cs =>
    simp only [splitNl]
    split
    · simp
    · split <;> simp

theorem splitGo_eq (cs w : List Char) (out : List (List Char)) :
    splitGo cs w out = out.reverse ++ (w.reverse ++ (splitNl cs).headD []) :: (splitNl cs).tail := by
  induction cs generalizing w out with
  | nil => simp [splitGo, splitNl]
  | cons c cs ih =>
    simp only [splitGo, splitNl]
    split
    · rw [ih]
      cases h : splitNl cs with
      | nil => exact absurd h (splitNl_ne cs)
      | cons p ps => simp
    · rw [ih]
      cases h : splitNl cs with
      | nil => exact absurd h (splitNl_ne cs)
      | cons p ps => simp

def splitNlFast (cs : List Char) : List (List Char) := splitGo cs [] []

@[csimp] theorem splitNl_fast : @splitNl = @splitNlFast := by
  funext cs
  rw [splitNlFast, splitGo_eq]
  cases h : splitNl cs with
  | nil => exact absurd h (splitNl_ne cs)
  | cons p ps => simp

def noTabs (cs : List Char) : List Char := cs.dropWhile (· == '\t')

def strips (t : List Char) : List (List Char) := ((splitNl t).map noTabs).filter (!·.isEmpty)

def readStrips (ls : List (List Char)) : Option Module :=
  match readAll readLine ls with
  | some lns => (assemble lns).toOption
  | none => none

def explain (t : List Char) : String :=
  let rows := (((splitNl t).map noTabs).zipIdx 1).filter fun (l, _) => !l.isEmpty
  match rows.find? fun (l, _) => (readLine l).isNone with
  | some (l, n) => s!"line {n}: unknown line: {String.ofList l}"
  | none =>
    let left := match assemble (rows.filterMap fun (l, _) => readLine l) with
      | .error k => k
      | .ok _ => 0
    match rows.drop (rows.length - left) with
    | (l, n) :: _ => s!"line {n}: out of place: {String.ofList l}"
    | [] => "the text ends too early"

def read (t : String) : Except String Module :=
  match readStrips (strips t.toList) with
  | some m => .ok m
  | none => .error (explain t.toList)

end Ptx

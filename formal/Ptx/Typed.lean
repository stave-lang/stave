import Ptx.Eval

namespace Ptx

namespace Cls

def bare : Cls → Bool
  | .b16 | .b32 | .b64 => true
  | _ => false

def real : Cls → Bool
  | .f32 | .f64 => true
  | _ => false

end Cls

namespace Ty

def fits (t : Ty) (c : Cls) : Bool :=
  match t with
  | .pred => c == .pred
  | _ => c != .pred && t.bits == c.bits && (c.bare || t.bit || t.float)

def fitsWide (t : Ty) (c : Cls) : Bool :=
  match t with
  | .pred => false
  | .f32 | .f64 => t.fits c
  | _ => if c.bare then decide (t.bits ≤ c.bits) else t.bit && c.real && decide (t.bits ≤ c.bits)

end Ty

namespace Imm

def fits (t : Ty) : Imm → Bool
  | .dec _ | .hex _ _ => !t.float
  | .f32 _ => t == .f32 || t == .b32
  | .f64 _ => t == .f64 || t == .b64

end Imm

namespace Opnd

def fits (t : Ty) : Opnd → Bool
  | .reg r => t.fits r.cls
  | .imm i => i.fits t
  | _ => false

def fitsWide (t : Ty) : Opnd → Bool
  | .reg r => t.fitsWide r.cls
  | .imm i => i.fits t
  | _ => false

def fitsMov (t : Ty) : Opnd → Bool
  | .reg r => t.fits r.cls
  | .imm i => i.fits t
  | .sreg s => (t.bit || t.int) && t.bits == s.cls.bits
  | .sym _ => t == .u64 || t == .b64

def address : Opnd → Bool
  | .reg r => r.cls == .b64
  | .sym _ => true
  | _ => false

end Opnd

namespace Un

def dst (t : Ty) : Un → Ty
  | .popc | .clz => .u32
  | _ => t

def okTy (t : Ty) : Un → Bool
  | .neg | .abs => (t.int && t.signed) || t.float
  | .not => t.logic
  | .popc | .clz | .brev => t.count
  | .sqrtRn => t.float

end Un

namespace Bin

def dst (t : Ty) : Bin → Ty
  | .mulWide => t.wide
  | _ => t

def right (t : Ty) : Bin → Ty
  | .shl | .shr => .u32
  | _ => t

def okTy (t : Ty) : Bin → Bool
  | .add | .sub | .mulLo | .mulHi | .div | .rem => t.int
  | .mulWide => t.int && t.bits != 64
  | .min | .max => t.int || t.float
  | .and | .or | .xor => t.logic
  | .shl => t.logic && t.bits != 1
  | .shr => (t.int || t.logic) && t.bits != 1
  | .addRn | .subRn | .mulRn | .divRn => t.float

end Bin

namespace Tern

def third (t : Ty) : Tern → Ty
  | .shfL | .shfR => .u32
  | _ => t

def okTy (t : Ty) : Tern → Bool
  | .madLo => t.int
  | .fmaRn => t.float
  | .shfL | .shfR | .prmt => t == .b32

end Tern

namespace Cmp

def okTy (t : Ty) : Cmp → Bool
  | .eq | .ne => t.int || (t.bit && t.bits != 8) || t.float
  | .lt | .le | .gt | .ge => t.int || t.float
  | .neu | .nan => t.float

end Cmp

def cvtOk (r : Option Rnd) (dt st : Ty) : Bool :=
  if dt.conv && st.conv then r == none
  else if dt.float && st.conv then r == some .rn
  else if dt.conv && st.float then r != none && r != some .rn
  else if dt.float && st.float then
    if dt == st then r != none && r != some .rn
    else if dt == .f32 then r == some .rn
    else r == none
  else false

namespace AtomOp

def okTy (t : Ty) : AtomOp → Bool
  | .add | .min | .max => t == .u32 || t == .u64
  | .and | .or | .exch | .cas => t == .b32 || t == .b64

end AtomOp

namespace Space

def order : Space → Option Order → Bool
  | _, none => true
  | .glob, some _ | .shared, some _ => true
  | _, some _ => false

def atoms : Space → Bool
  | .glob | .shared => true
  | _ => false

end Space

def Base.fits : Base → Space → Bool
  | .sym _, _ => true
  | .reg r, sp => r.cls == .b64 && sp != .param

def Reg.isPred (r : Reg) : Bool := r.cls == .pred
def Reg.is32 (r : Reg) : Bool := r.cls == .b32
def Reg.is64 (r : Reg) : Bool := r.cls == .b64

def vecOk (n : Nat) : Bool := n == 1 || n == 2 || n == 4

namespace Instr

def typed : Instr → Bool
  | .mov t d a => (t.logic || t.int || t.float) && t.fits d.cls && a.fitsMov t
  | .pack d lo hi => d.cls.bits == 64 && lo.is32 && hi.is32
  | .unpack lo hi a => a.cls.bits == 64 && lo.is32 && hi.is32 && lo != hi
  | .un op t d a => op.okTy t && (op.dst t).fits d.cls && a.fits t
  | .bin op t d a b => op.okTy t && (op.dst t).fits d.cls && a.fits t && b.fits (op.right t)
  | .tern op t d a b c => op.okTy t && t.fits d.cls && a.fits t && b.fits t && c.fits (op.third t)
  | .cvt r dt src d a => cvtOk r dt src && dt.fitsWide d.cls && a.fitsWide src
  | .setp c t p a b => c.okTy t && p.isPred && a.fits t && b.fits t
  | .selp t d a b p => t != .pred && t.bits != 8 && t.fits d.cls && a.fits t && b.fits t && p.isPred
  | .ld ord sp t ds a => t != .pred && vecOk ds.length && ds.all (fun d => t.fitsWide d.cls)
      && decide ds.Nodup && a.base.fits sp && sp.order ord
      && (ord.map (·.sem)).all (fun s => s == .relaxed || s == .acquire)
  | .st ord sp t a vs => t != .pred && vecOk vs.length && vs.all (·.fitsWide t)
      && a.base.fits sp && sp.order ord && sp != .const
      && (ord.map (·.sem)).all (fun s => s == .relaxed || s == .release)
  | .cvta sp d a => sp != .param && d.is64 && a.address
  | .cvtaTo sp d a => sp != .param && d.is64 && a.address
  | .isspacep sp p a => sp != .param && p.isPred && a.is64
  | .barSync id n => id.fits .u32 && n.all (·.fits .u32)
  | .barWarpSync m => m.fits .b32
  | .atom ord sp op t d a b c => op.okTy t && t.fits d.cls && sp.atoms && a.base.fits sp
      && b.fits t && c.all (·.fits t) && c.isSome == (op == .cas)
      && (ord.map (·.sem)).all (fun s => s != .sc)
  | .shflIdx d a l c m => d.is32 && a.is32 && l.fits .u32 && c.fits .u32 && m.fits .b32
  | .voteBallot d p m => d.is32 && p.isPred && m.fits .b32
  | .matchAny d a m => d.is32 && a.is32 && m.fits .b32
  | .activemask d => d.is32
  | .nanosleep a => a.fits .u32
  | .stacksave d => d.is64
  | .bra _ | .exit | .ret | .call _ (.direct _) _ | .fence _ | .other _ => true
  | .call _ (.indirect r _) _ => r.is64

end Instr

def Guard.typed (g : Guard) : Bool := g.p.isPred

def Stmt.typed : Stmt → Bool
  | .instr g i => g.all Guard.typed && i.typed
  | _ => true

end Ptx

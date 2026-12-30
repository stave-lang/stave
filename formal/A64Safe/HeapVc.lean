import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Heap

open A64 A64Run A64Safe

inductive Cell where
  | link (t : Nat) (null chain : Bool) (g : Option Nat)
  | val (mw : MemWidth) (j : Nat)
  deriving DecidableEq, Repr

def Cell.bytes : Cell → Nat
  | .link _ _ _ _ => 8
  | .val mw _ => mw.bytes

structure Len where
  c : Nat
  ts : List (Nat × Nat) := []
  ps : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

structure Far where
  j : Nat
  null : Bool
  len : Len
  deriving DecidableEq, Repr, Inhabited

inductive Ref where
  | at (e : E)
  | par (j : Nat)
  | gh (i : Nat)
  | cell (j : Nat) (r : Ref)
  deriving DecidableEq, Repr

structure Shape where
  size : Nat
  cells : List (Nat × Cell)
  bufs : List Far
  heap : Bool := false
  loose : Bool := false
  deriving DecidableEq, Repr

def shapeAt (S : List Shape) (t : Nat) : Shape := S.getD t ⟨1, [], [], false, false⟩

structure Env1 where
  B : Bufs
  S : List Shape
  T : Nat → BitVec 64 → Prop
  g : Nat → BitVec 64 → BitVec 64
  rk : BitVec 64 → Nat
  top : Nat
  par : List Nat
  base : List (BitVec 64)

def refAt (E1 : Env1) (Z : List (BitVec 64)) (ρ : Env) : Ref → BitVec 64
  | .at e => e.ev ρ .x
  | .par j => E1.base.getD j 0#64
  | .gh i => Z.getD i 0#64
  | .cell j r => E1.g j (refAt E1 Z ρ r)

abbrev Blocks1 := BitVec 64 → Nat → Prop

def sum : List (Nat × Nat) → Nat → Nat
  | [], c => c
  | (m, x) :: t, c => m * x + sum t c

def sizeOf (par : List Nat) (l : Len) : Nat := sum (l.ps.map fun p => (p.1, par.getD p.2 0)) l.c

def lenAt (g : Nat → BitVec 64 → BitVec 64) (par : List Nat) (b : BitVec 64) (l : Len) : Nat :=
  sum (l.ts.map fun p => (p.1, (g p.2 b).toNat)) (sizeOf par l)

inductive Note where
  | buf (i : Nat)
  | obj (t : Nat) (b : Ref) (c : Option Nat)
  | far (t : Nat) (i : Nat) (b : Ref)
  | new (b : Ref)
  | any (t : Nat) (b : Ref) (u : Nat) (null chain : Bool) (cs : List Nat)
  deriving DecidableEq, Repr

inductive Keep where
  | safe
  | drop
  | put
  deriving DecidableEq, Repr

inductive Tree where
  | nil
  | land (zs : List Ref)
  | one (n : Note) (h : Keep) (t : Tree)
  | two (a b : Tree)
  deriving DecidableEq, Repr

section

variable (E1 : Env1)

def bufAt (i : Nat) : BitVec 64 × Nat := E1.B.getD i (0#64, 0)

def farOf (t i : Nat) : Far := (shapeAt E1.S t).bufs.getD i ⟨0, false, ⟨0, [], []⟩⟩

def farAt (t i : Nat) (b : BitVec 64) : BitVec 64 × Nat :=
  (E1.g (farOf E1 t i).j b, lenAt E1.g E1.par b (farOf E1 t i).len)

def nullOk (null : Bool) (v : BitVec 64) (k : Prop) : Prop :=
  match null with
  | true => k
  | false => ¬ v = 0#64 ∧ k

def there (null : Bool) (v : BitVec 64) (k : Prop) : Prop :=
  match null with
  | true => ¬ v = 0#64 ∧ k
  | false => k

def AtP (A : Nat) (N : Blocks1) (Z : List (BitVec 64)) (ρ : Env) (k : Nat) (a : BitVec 64) : Note → Prop
  | .buf i => (a - (bufAt E1 i).1).toNat + k ≤ (bufAt E1 i).2
  | .obj t b _ => (E1.T t (refAt E1 Z ρ b) ∧ E1.rk (refAt E1 Z ρ b) < A) ∧ (a - refAt E1 Z ρ b).toNat + k ≤ (shapeAt E1.S t).size
  | .far t i b => (E1.T t (refAt E1 Z ρ b) ∧ E1.rk (refAt E1 Z ρ b) < A) ∧ there (farOf E1 t i).null (farAt E1 t i (refAt E1 Z ρ b)).1
      ((a - (farAt E1 t i (refAt E1 Z ρ b)).1).toNat + k ≤ (farAt E1 t i (refAt E1 Z ρ b)).2)
  | .new b => ∃ n, N (refAt E1 Z ρ b) n ∧ (a - refAt E1 Z ρ b).toNat + k ≤ n
  | .any t b _ _ _ _ => (E1.T t (refAt E1 Z ρ b) ∧ E1.rk (refAt E1 Z ρ b) < A) ∧ (a - refAt E1 Z ρ b).toNat + k ≤ (shapeAt E1.S t).size

def anyOff (t u : Nat) (null chain : Bool) (a b : BitVec 64) : List Nat → Prop
  | [] => False
  | c :: cs =>
    match (shapeAt E1.S t).cells[c]? with
    | some (o, .link u' null' chain' _) =>
      match decide (u' = u ∧ null' = null ∧ chain' = chain) with
      | true => a = b + BitVec.ofNat 64 o ∨ anyOff t u null chain a b cs
      | false => False
    | _ => False

def edge (chain : Bool) (b : BitVec 64) : Nat :=
  match chain with
  | true => E1.rk b
  | false => E1.top

def notNull (null : Bool) (v : BitVec 64) (k : Prop) : Prop :=
  match null with
  | true => k
  | false => ¬ v = 0#64 → k

def stays (g : Option Nat) (b v : BitVec 64) (k : Prop) : Prop :=
  match g with
  | none => k
  | some j => v = E1.g j b → k

def linked (null chain : Bool) (g : Option Nat) (t : Nat) (b v : BitVec 64) (k : Prop) : Prop :=
  stays E1 g b v (E1.rk v < edge E1 chain b → (¬ v = 0#64 → E1.T t v) → notNull null v k)

def wideOf (l : Pull) (w : Width) (x : BitVec 64) : BitVec w.bits :=
  match l.sg, l.mw with
  | true, .w => of64 w (State.maskWidth l.wd ((x.setWidth 32).signExtend 64))
  | true, .h => of64 w (State.maskWidth l.wd ((x.setWidth 16).signExtend 64))
  | true, .b => of64 w (State.maskWidth l.wd ((x.setWidth 8).signExtend 64))
  | _, _ => of64 w x

def GotP (L : Nat) (Z : List (BitVec 64)) (ρ : Env) (l : Pull) (a : BitVec 64) {w : Width} (v : BitVec w.bits) (k : Prop) : Note → Prop
  | .obj t b (some c) =>
    match (shapeAt E1.S t).cells[c]?, w, v with
    | some (o, .link u null chain g), .x, v =>
      match l.mw with
      | .x => (E1.rk (refAt E1 Z ρ b) < L ∧ a = refAt E1 Z ρ b + BitVec.ofNat 64 o) ∧ linked E1 null chain g u (refAt E1 Z ρ b) v k
      | _ => False
    | some (o, .val mw j), w, v =>
      match decide (l.mw = mw) with
      | true => (E1.rk (refAt E1 Z ρ b) < L ∧ a = refAt E1 Z ρ b + BitVec.ofNat 64 o) ∧ (v = wideOf l w (E1.g j (refAt E1 Z ρ b)) → (E1.g j (refAt E1 Z ρ b)).toNat < 2 ^ (8 * mw.bytes) → k)
      | false => False
    | _, _, _ => False
  | .any t b u null chain cs =>
    match l.mw, w, v with
    | .x, .x, v => (E1.rk (refAt E1 Z ρ b) < L ∧ anyOff E1 t u null chain a (refAt E1 Z ρ b) cs) ∧ linked E1 null chain none u (refAt E1 Z ρ b) v k
    | _, _, _ => False
  | _ => k

def clearP : List (Nat × Cell) → Nat → Nat → Prop → Prop
  | [], _, _, k => k
  | (o, c) :: t, d, n, k => (d + n ≤ o ∨ o + c.bytes ≤ d) ∧ clearP t d n k

def PutP (L : Nat) (Z : List (BitVec 64)) (ρ : Env) (mw : MemWidth) (a v : BitVec 64) (k : Nat → Prop) : Note → Keep → Prop
  | .obj t b _, .safe => clearP (shapeAt E1.S t).cells (a - refAt E1 Z ρ b).toNat mw.bytes (k L)
  | .any _ _ _ _ _ _, _ => False
  | _, .safe => k L
  | .obj _ b _, .drop => ∀ L', (L' = L ∨ L' = E1.rk (refAt E1 Z ρ b)) → L' ≤ L → L' ≤ E1.rk (refAt E1 Z ρ b) → k L'
  | .obj t b (some c), .put =>
    match (shapeAt E1.S t).cells[c]?, mw with
    | some (o, .link u null chain none), .x =>
      a = refAt E1 Z ρ b + BitVec.ofNat 64 o ∧ nullOk null v (E1.rk v < edge E1 chain (refAt E1 Z ρ b) ∧ (¬ v = 0#64 → E1.T u v) ∧ k L)
    | _, _ => False
  | _, _ => False

end

def wipeP (E1 : Env1) (L : Nat) (Z : List (BitVec 64)) (ρ : Env) (vs : List Got) (p : Span) (k : Nat → Prop) : Note → Keep → Prop
  | .obj t b _, .safe => AskP vs [] p (fun a n => clearP (shapeAt E1.S t).cells (a - refAt E1 Z ρ b).toNat n True) ∧ k L
  | .any _ _ _ _ _ _, _ => False
  | _, .safe => k L
  | .obj _ b _, .drop => ∀ L', (L' = L ∨ L' = E1.rk (refAt E1 Z ρ b)) → L' ≤ L → L' ≤ E1.rk (refAt E1 Z ρ b) → k L'
  | _, _ => False

def SpansH (E1 : Env1) (A : Nat) (N : Blocks1) (Z : List (BitVec 64)) (ρ : Env) (vs : List Got) (k : List (Note × Keep) → Nat → Prop) :
    List Span → List (Note × Keep) → Nat → Prop
  | [], hs, L => k hs L
  | p :: t, (nt, how) :: hs, L => AskP vs [] p (fun a n => AtP E1 A N Z ρ n a nt) ∧
    match p.wr with
    | false => SpansH E1 A N Z ρ vs k t hs L
    | true => wipeP E1 L Z ρ vs p (fun L' => SpansH E1 A N Z ρ vs k t hs L') nt how
  | _ :: _, [], _ => False

def parted : Note → Note → Bool
  | .new _, .buf _ | .buf _, .new _ | .new _, .obj _ _ _ | .obj _ _ _, .new _ | .new _, .far _ _ _ | .far _ _ _, .new _ => true
  | .buf _, .obj _ _ _ | .obj _ _ _, .buf _ | .far _ _ _, .obj _ _ _ | .obj _ _ _, .far _ _ _ => true
  | .obj t _ _, .obj u _ _ => t != u
  | _, _ => false

def partedAt (hs : List (Note × Keep)) (i j : Nat) : Bool := match hs[i]?, hs[j]? with
  | some (a, _), some (b, _) => parted a b
  | _, _ => false

def PairH (vs : List Got) (ps : List Span) (i j : Nat) : Prop := match ps[i]?, ps[j]? with
  | some p, some q => match argAt vs p.at_, argAt vs q.at_ with
    | .val (.x _), .val (.x _) => AskP vs [] p fun a n => AskP vs [] q fun b m => m ≤ (a - b).toNat ∧ n ≤ (b - a).toNat
    | _, _ => True
  | _, _ => True

def ApartH (vs : List Got) (ps : List Span) (hs : List (Note × Keep)) : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: t => (match partedAt hs i j with
    | true => True
    | false => PairH vs ps i j) ∧ ApartH vs ps hs t

def noHeap (S : List Shape) : Bool := S.all fun s => !s.heap

def still (S : List Shape) : Bool := S.all fun s => !s.heap && !s.loose

def FreeH (E1 : Env1) (L A : Nat) (N : Blocks1) (D : Deal) (vs : List Got)
    (k : List (Note × Keep) → Nat → Nat → Blocks1 → Prop) (hs : List (Note × Keep)) : Prop :=
  match D.frees with
  | none => k hs L A N
  | some i => match hs, argAt vs i with
    | (.obj t _ _, _) :: hs, .val (.x p) =>
      ((shapeAt E1.S t).heap = true ∧ (¬ p = 0#64 → E1.T t p ∧ E1.rk p < A)) ∧
      ∀ L' : Nat, (L' = L ∨ L' = E1.rk p) → L' ≤ L → L' ≤ E1.rk p → ∀ N' : Blocks1, (∀ b n, 0 < n → N b n → N' b n) → k hs L' (E1.rk p) N'
    | (.new _, _) :: hs, .val (.x p) =>
      (match noHeap E1.S with
        | true => ¬ p = 0#64 → ∃ n, N p n
        | false => ¬ p = 0#64 → ∃ n, N p n ∧ 0 < n) ∧ ∀ N' : Blocks1, (∀ b n, ¬ b = p → N b n → N' b n) → k hs L A N'
    | _, _ => False

def BackH (D : Deal) (vs : List Got) (N : Blocks1) (k : BitVec 64 → BitVec 64 → Blocks1 → Prop) : Prop :=
  match D.back with
  | .fresh s => match D.frees with
    | some _ => False
    | none => ∀ v d : BitVec 64, ∀ N' : Blocks1, (∀ b n, 0 < n → N b n → N' b n) → (¬ v = 0#64 → N' v (sizeN vs [] s)) →
      (¬ v = 0#64 → v.toNat + sizeN vs [] s < 2 ^ 64) → (∀ b n, N b n → 0 < n → 0 < sizeN vs [] s → ¬ b = v) → k v d N'
  | b => ∀ v d : BitVec 64, BackP vs [] v (k v d N) b

def DealH (E1 : Env1) (L A : Nat) (N : Blocks1) (Z : List (BitVec 64)) (ρ : Env) (D : Deal) (vs : List Got) (hs : List (Note × Keep))
    (k : BitVec 64 → BitVec 64 → Nat → Nat → Blocks1 → List (Note × Keep) → Prop) : Prop :=
  match fitD D vs, D.strs, D.cells with
  | true, [], [] => SpansH E1 A N Z ρ vs (fun hs' L => ApartH vs D.spans hs D.apart ∧
      FreeH E1 L A N D vs (fun hs L A N => match D.gone with
        | true => True
        | false => match D.tidy with
          | true => BackH D vs N fun v d N => k v d L A N hs
          | false => BackH D vs N fun v d N => k v d 0 A N hs) hs') D.spans hs L
  | _, _, _ => False

def trapB {n : Nat} (o : Bin) (a b : BitVec n) (k : Prop) : Prop :=
  match o with
  | .udiv => ¬ b = 0#n ∧ k
  | .sdiv => ¬ b = 0#n ∧ ¬ (a = BitVec.ofNat n (2 ^ (n - 1)) ∧ b = BitVec.ofNat n (2 ^ n - 1)) ∧ k
  | .shl | .shr | .sar => b.toNat < n ∧ k
  | _ => k

def trapE (ρ : Env) : E → Width → Prop → Prop
  | .lit _, _, k | .var _ _, _, k => k
  | .bin o a b, w, k => trapE ρ a w (trapE ρ b w (trapB o (a.ev ρ w) (b.ev ρ w) k))
  | .shi _ a _, w, k | .not a, w, k | .bit _ a, w, k => trapE ρ a w k
  | .low a, _, k | .sx a, _, k => trapE ρ a .w k
  | .mulh _ a b, _, k => trapE ρ a .x (trapE ρ b .x k)

def trapC (ρ : Env) : Cnd → Prop → Prop
  | .tt, k | .ff, k => k
  | .cmp _ w a b, k | .carry w a b, k | .addOv w a b, k | .subOv w a b, k => trapE ρ a w (trapE ρ b w k)
  | .bit w a _, k => trapE ρ a w k
  | .not c, k => trapC ρ c k
  | .and a b, k | .or a b, k => trapC ρ a (trapC ρ b k)

def trapR (ρ : Env) (w : Width) : Rhs → Prop → Prop
  | .val e, k => trapE ρ e w k
  | .sel c a b, k => trapC ρ c (trapE ρ a w (trapE ρ b w k))

def trapL (ρ : Env) : List (Width × E) → Prop → Prop
  | [], k => k
  | (w, e) :: t, k => trapE ρ e w (trapL ρ t k)

def trapG (ρ : Env) : List Given → Prop → Prop
  | [], k => k
  | .val w e :: t, k => trapE ρ e w (trapG ρ t k)
  | .own _ e :: t, k => trapE ρ e .x (trapG ρ t k)

def asked (s : Bool) (t : Prop → Prop) (k : Prop) : Prop :=
  match s with
  | true => t k
  | false => k

def Lx : Nat → List Nat → List Nat → Prop
  | 0, _, _ => False
  | d + 1, xs, ys => xs.headD 0 < ys.headD 0 ∨ xs.headD 0 = ys.headD 0 ∧ Lx d xs.tail ys.tail

structure Plan where
  E1 : Env1
  I : Nat → List Val → List (BitVec 64) → Nat → Nat → Blocks1 → Prop
  strict : Bool
  ret : Width
  d : Nat
  mes : Nat → List Val → List (BitVec 64) → List Nat
  many : Bool := false
  cap : Nat := 0

def Small (cap : Nat) : Nat → List Nat → Prop
  | 0, _ => True
  | d + 1, xs => xs.headD 0 < cap ∧ Small cap d xs.tail

def lands (P : Plan) (cur : List Nat) (h : Nat) (as : List Val) (zs : List (BitVec 64)) (k : Prop) : Prop :=
  match P.d with
  | 0 => k
  | d + 1 => k ∧ Lx (d + 1) (P.mes h as zs) cur ∧ match P.many with
    | true => Small P.cap (d + 1) (P.mes h as zs)
    | false => True

def MovesH (P : Plan) (Z : List (BitVec 64)) (K : Nat → Env → Nat → Nat → Blocks1 → Prop) : List Move → Nat → Env → Nat → Nat → Blocks1 → List (Note × Keep) → Prop
  | [], n, ρ, L, A, N, _ => K n ρ L A N
  | .bind w r :: t, n, ρ, L, A, N, hs =>
    asked P.strict (trapR ρ w r) (∀ v : BitVec w.bits, RhsP ρ w v (MovesH P Z K t (n + 1) (ρ.set n (Val.mk w v)) L A N hs) r)
  | .load _ l a :: t, n, ρ, L, A, N, (h, _) :: hs =>
    asked P.strict (trapE ρ a .x) (AtP P.E1 A N Z ρ l.mw.bytes (a.ev ρ .x) h ∧
      ∀ v : BitVec l.wd.bits, GotP P.E1 L Z ρ l (a.ev ρ .x) v (FitsP l v.toNat (MovesH P Z K t (n + 1) (ρ.set n (Val.mk l.wd v)) L A N hs)) h)
  | .store _ mw a w v :: t, n, ρ, L, A, N, (h, how) :: hs =>
    asked P.strict (fun k => trapE ρ a .x (trapE ρ v w k)) (AtP P.E1 A N Z ρ mw.bytes (a.ev ρ .x) h ∧
      PutP P.E1 L Z ρ mw (a.ev ρ .x) (zx w (v.ev ρ w)) (fun L' => MovesH P Z K t n ρ L' A N hs) h how)
  | .ask _ _ :: t, n, ρ, _, A, N, hs => ∀ v d : BitVec 64, ∀ N' : Blocks1, match still P.E1.S with
    | true => MovesH P Z K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d)) 0 A N' hs
    | false => ∀ A' : Nat, A' ≤ A → MovesH P Z K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d)) 0 A' N' hs
  | .deal _ _ D _ as :: t, n, ρ, L, A, N, hs => asked P.strict (trapG ρ as) (DealH P.E1 L A N Z ρ D (as.map (Given.ev ρ)) hs
      fun v d L A N hs => MovesH P Z K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d)) L A N hs)
  | .live _ a :: t, n, ρ, L, A, N, hs => asked P.strict (trapE ρ a .x) (¬ a.ev ρ .x = 0#64 ∧ MovesH P Z K t n ρ L A N hs)
  | .fop w _ as :: t, n, ρ, L, A, N, hs => asked P.strict (trapL ρ as) (∀ v : BitVec w.bits, MovesH P Z K t (n + 1) (ρ.set n (Val.mk w v)) L A N hs)
  | .free :: t, n, ρ, L, A, N, hs => ∀ v : BitVec 64, MovesH P Z K t (n + 1) (ρ.set n (.x v)) L A N hs
  | _ :: _, _, _, _, _, _, [] => False

def BodyH (P : Plan) (Z : List (BitVec 64)) (cur : List Nat) : Prog → Nat → Env → Nat → Nat → Blocks1 → Tree → Prop
  | .ret e, _, ρ, _, _, _, _ => asked P.strict (trapE ρ e P.ret) True
  | .bind w r k, n, ρ, L, A, N, h =>
    asked P.strict (trapR ρ w r) (∀ v : BitVec w.bits, RhsP ρ w v (BodyH P Z cur k (n + 1) (ρ.set n (Val.mk w v)) L A N h) r)
  | .ite c t f, n, ρ, L, A, N, .two ht hf =>
    asked P.strict (trapC ρ c) ((CndP ρ c → BodyH P Z cur t n ρ L A N ht) ∧ (¬ CndP ρ c → BodyH P Z cur f n ρ L A N hf))
  | .jump h as, _, ρ, L, A, N, .land zs =>
    asked P.strict (trapL ρ as) (lands P cur h (argVals ρ as) (zs.map (refAt P.E1 Z ρ)) (P.I h (argVals ρ as) (zs.map (refAt P.E1 Z ρ)) L A N))
  | .callT w _ as k, n, ρ, L, A, N, h => asked P.strict (trapL ρ as) (∀ v : BitVec w.bits, BodyH P Z cur k (n + 1) (ρ.set n (Val.mk w v)) L A N h)
  | .callP w g as k, n, ρ, L, A, N, h =>
    match Nat.blt g outBase, as, h with
    | false, (.x, a) :: _, .one nt _ h =>
      asked P.strict (trapE ρ a .x) (AtP P.E1 A N Z ρ (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) nt ∧
        ∀ v : BitVec w.bits, GotP P.E1 L Z ρ (pullOf w (g - outBase)) (a.ev ρ .x) v
          (FitsP (pullOf w (g - outBase)) v.toNat (BodyH P Z cur k (n + 1) (ρ.set n (Val.mk w v)) L A N h)) nt)
    | _, _, _ => False
  | .load w _ k, n, ρ, L, A, N, h => ∀ v : BitVec w.bits, BodyH P Z cur k (n + 1) (ρ.set n (Val.mk w v)) L A N h
  | .store _ _ _ _ k, n, ρ, L, A, N, h => BodyH P Z cur k n ρ L A N h
  | .loadN h1 _ k, n, ρ, L, A, N, h => ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h1) → BodyH P Z cur k (n + 1) (ρ.set n (Val.mk .w v)) L A N h
  | .storeN _ _ _ _ k, n, ρ, L, A, N, h => BodyH P Z cur k n ρ L A N h
  | _, _, _, _, _, _, _ => False

def BlkH (P : Plan) (b : Blk) (hint : List (Note × Keep) × Tree) (h : Nat) (as : List Val) (Z : List (BitVec 64)) (L A : Nat) (N : Blocks1) : Prop :=
  MovesH P Z (fun n ρ L A N => BodyH P Z (P.mes h as Z) b.body n ρ L A N hint.2) b.moves as.length (envOf as) L A N hint.1

end A64Safe.Heap

import A64Safe.Quest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Hunt

open A64 A64Run A64Safe

inductive Went where
  | ret (r : Nat)
  | jump (h : Nat) (as : List Val) (m : Mem)
  | stop (y : Why) (pc : Nat)

def bad (ρ : Env) : Note → Bool
  | .wrap .add w a b => (a.ev ρ w).toNat + (b.ev ρ w).toNat ≥ 2 ^ w.bits
  | .wrap .sub w a b => (a.ev ρ w).toNat < (b.ev ρ w).toNat
  | .wrap .mul w a b => (a.ev ρ w).toNat * (b.ev ρ w).toNat ≥ 2 ^ w.bits
  | c => !c.ok ρ

def turned (on : Bool) (w : Width) (v : BitVec w.bits) : BitVec w.bits := if on then ~~~v else v

def exec (C : Calls) (rw : Width) (tw : Nat) : Q → Nat → Env → Mem → List Nat → Went × List Nat
  | .ret e, _, ρ, _, l => (.ret (e.ev ρ rw).toNat, l)
  | .bind w r k, n, ρ, m, l => let on := l.contains (2 ^ 50); let l := if on then l.erase (2 ^ 50) else l
                               let v := Val.mk w (turned on w (r.ev ρ w)); exec C rw tw k (n + 1) (ρ.set n v) m l
  | .ite c t f, n, ρ, m, l => if c.ev ρ then exec C rw tw t n ρ m l else exec C rw tw f n ρ m l
  | .jump h as, _, ρ, m, l => (.jump h (argVals ρ as) m, l)
  | .callT w g as k, n, ρ, m, l => let v := Val.mk w (C.t w g (argVals ρ as)); exec C rw tw k (n + 1) (ρ.set n v) m l
  | .callP pc w g as k, n, ρ, m, l => match C.p w g (argVals ρ as) with
    | some v => exec C rw tw k (n + 1) (ρ.set n (Val.mk w v)) m l
    | none => (.stop .callee pc, l)
  | .load pc w size o k, n, ρ, m, l => match ldW m (o.ev ρ .x) w with
    | some v => exec C rw tw k (n + 1) (ρ.set n (Val.mk w v)) m l
    | none => (.stop (missed size w (o.ev ρ .x)) pc, l)
  | .store pc w size o v k, n, ρ, m, l =>
    let a := o.ev ρ .x
    let x := v.ev ρ w
    match stW size m a w x with
    | some m' => exec C rw tw k n ρ m' l
    | none => (.stop .wild pc, l)
  | .note pc c k, n, ρ, m, l =>
    let x := code c.why pc
    let b := bad ρ c; let l := if !l.contains x && b then x :: l else l
    exec C rw tw k n ρ m (if b && x == tw then 2 ^ 50 :: l else l)

def varsE : E → List Nat
  | .lit _ => []
  | .var _ i => [i]
  | .bin _ a b => varsE a ++ varsE b
  | .shi _ a _ => varsE a
  | .not a => varsE a
  | .low a => varsE a
  | .sx a => varsE a
  | .mulh _ a b => varsE a ++ varsE b

def varsC : Cnd → List Nat
  | .tt => []
  | .ff => []
  | .cmp _ _ a b => varsE a ++ varsE b
  | .bit _ a _ => varsE a
  | .carry _ a b => varsE a ++ varsE b
  | .addOv _ a b => varsE a ++ varsE b
  | .subOv _ a b => varsE a ++ varsE b
  | .not c => varsC c
  | .and a b => varsC a ++ varsC b
  | .or a b => varsC a ++ varsC b

def varsR : Rhs → List Nat
  | .val e => varsE e
  | .sel c a b => varsC c ++ varsE a ++ varsE b

def dark : Nat := 10 ^ 6

def steer (keep : Nat → List Nat) : Nat → Q → List Nat
  | _, .ret _ => []
  | n, .bind _ r k => let s := steer keep (n + 1) k; if s.contains n then varsR r ++ s.filter (· != n) else s
  | n, .ite c t f => varsC c ++ steer keep n t ++ steer keep n f
  | _, .jump h as => (keep h).flatMap fun j => if j == dark then [dark] else match as[j]? with
    | some a => varsE a.2
    | none => [dark]
  | n, .callT _ _ as k => let s := steer keep (n + 1) k; if s.contains n then as.flatMap (fun a => varsE a.2) ++ s.filter (· != n) else s
  | n, .callP _ _ _ as k => as.flatMap (fun a => varsE a.2) ++ (steer keep (n + 1) k).filter (· != n)
  | n, .load _ _ _ o k => let s := steer keep (n + 1) k; varsE o ++ (if s.contains n then [dark] else []) ++ s.filter (· != n)
  | n, .store _ _ _ o _ k => varsE o ++ steer keep n k
  | n, .note _ _ k => steer keep n k

def steers (qs : List Q) (ns : List Nat) : Array (List Nat) :=
  let rec go : Nat → List (List Nat) → List (List Nat)
    | 0, _ => qs.map fun _ => [dark]
    | f + 1, l =>
      let l' := (qs.zip (ns.zip l)).map fun (q, n, old) => (old ++ steer (fun h => l.getD h [dark]) n q).eraseDups
      if l'.map List.length == l.map List.length then l else go f l'
  (go (ns.foldl (· + ·) (2 * ns.length + 2)) (qs.map fun _ => [])).toArray

inductive End where
  | ret (r : Nat)
  | stop (y : Why) (pc : Nat)
  | long
  | round

def brkCode (pc : Nat) : Nat := 2 ^ 40 + pc

def run (C : Calls) (rw : Width) (tw : Nat) (qs : Array Q) (keep : Array (List Nat)) (brks : List (Nat × Nat)) : Nat → Nat → Nat → List Val → Mem → List Nat → Nat × List Val → End × List Nat × Nat
  | 0, n, _, _, _, l, _ => (.long, l, n)
  | f + 1, n, h, as, m, l, old =>
    match brks.lookup h with
    | some pc => (.long, brkCode pc :: l, n)
    | none =>
    match exec C rw tw (qs.getD h (.ret (.lit 0))) as.length (envOf as) m l with
    | (.ret r, l) => (.ret r, l, n + 1)
    | (.stop y pc, l) => (.stop y pc, l, n + 1)
    | (.jump h' as' m', l) =>
      let ks := keep.getD h' [dark]
      if h' == old.1 && !ks.contains dark && ks.all (fun j => as'[j]? == old.2[j]?) then (.round, l, n + 1)
      else run C rw tw qs keep brks f (n + 1) h' as' m' l (if n.isPowerOfTwo then (h', as') else old)

def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

def rnd (seed i j : Nat) : Nat := (mix (UInt64.ofNat (seed * 1000003 + i * 257 + j) * 0x9e3779b97f4a7c15)).toNat

def edges (w : Width) : List Nat :=
  let B := 2 ^ w.bits
  [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 1000, B / 2 - 1, B / 2, B / 2 + 1, B - 1, B - 2, B - 3, B - 8, B - 16] ++
    (if w == .x then [2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 64 - 2 ^ 31] else [])

def pool (w : Width) (ks : List Nat) : Array Nat :=
  let B := 2 ^ w.bits
  ((edges w ++ ks.flatMap fun k => [k % B, (k + 1) % B, (k + B - 1) % B, (B - k % B) % B]).eraseDups).toArray

def input (ps : Array (Array Nat)) (ws : List Width) (seed i : Nat) : List Val :=
  ws.zipIdx.map fun (w, j) =>
    let p := ps.getD j #[0]
    let r := rnd seed i (2 * j)
    let s := rnd seed i (2 * j + 1)
    let v := match r % 8 with
      | 0 | 1 | 2 | 3 => p.getD (s % p.size) 0
      | 4 => s % 64
      | 5 => s % 2 ^ (s % 65)
      | _ => s
    Val.mk w (BitVec.ofNat w.bits v)

def pairs (ps : Array (Array Nat)) (ws : List Width) : List (List Val) :=
  let n := ws.length
  let small (a : Array Nat) := (a.toList.take 34)
  let mid (w : Width) (v : Nat) := Val.mk w (BitVec.ofNat w.bits v)
  if n == 0 then [[]]
  else if n == 1 then (ps.getD 0 #[]).toList.map fun v => [mid (ws.headD .x) v]
  else (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if i < j then (small (ps.getD i #[])).flatMap fun a => (small (ps.getD j #[])).map fun b =>
      ws.zipIdx.map fun (w, k) => mid w (if k == i then a else if k == j then b else 5)
    else []

def mulE : E → Bool
  | .lit _ => false
  | .var _ _ => false
  | .bin o a b => decide (o = .mul) || mulE a || mulE b
  | .shi _ a _ => mulE a
  | .not a => mulE a
  | .low a => mulE a
  | .sx a => mulE a
  | .mulh _ _ _ => true

def mulC : Cnd → Bool
  | .cmp _ _ a b => mulE a || mulE b
  | .bit _ a _ => mulE a
  | .carry _ a b => mulE a || mulE b
  | .addOv _ a b => mulE a || mulE b
  | .subOv _ a b => mulE a || mulE b
  | .not c => mulC c
  | .and a b => mulC a || mulC b
  | .or a b => mulC a || mulC b
  | _ => false

def multiplies : Prog → Bool
  | .bind _ (.val e) k => mulE e || multiplies k
  | .bind _ (.sel c a b) k => mulC c || mulE a || mulE b || multiplies k
  | .ite c t f => mulC c || multiplies t || multiplies f
  | .callT _ _ _ _ => true
  | .callP _ _ _ _ => true
  | .load _ o k => mulE o || multiplies k
  | .store _ _ o v k => mulE o || mulE v || multiplies k
  | .ret e => mulE e
  | .jump _ as => as.any fun a => mulE a.2

structure Hit where
  code : Nat
  as : List Val
  visits : Nat
  used : Bool := true

structure Hunted where
  hits : List Hit := []
  long : Option (List Val) := none
  round : Option (List Val × Nat) := none
  tried : Nat := 0

def same : End → End → Bool
  | .ret a, .ret b => a == b
  | _, _ => false

def hunt (C : Calls) (u : Fn) (ps : List Prog) (ks : List Nat) (brks : List (Nat × Nat)) (n fuel : Nat) : Hunted := Id.run do
  let qs := (quests u ps).toArray
  let ws := u.sig.args
  let pools := (ws.map fun w => pool w ks).toArray
  let mut out : Hunted := {}
  let some_ := pairs pools ws
  let total := some_.length + (if ws.isEmpty then 0 else n)
  let front := some_.toArray
  let mut slow := 0
  let keep := steers qs.toList (u.heads.map fun h => h.params.length)
  let usedAt (x : Nat) (as : List Val) (e : End) : Bool :=
    if numOf x < 3 || 5 < numOf x || 2 ^ 40 ≤ x || (numOf x == 3 && ps.any multiplies) then true
    else let (e', _, _) := run C u.sig.ret x qs keep brks fuel 0 0 as noMem [] (0, []); !same e e'
  for i in [0:total] do
    if slow < 12 then
      let as := if h : i < front.size then front[i] else input pools ws 7 i
      let (e, l, v) := run C u.sig.ret 0 qs keep brks fuel 0 0 as noMem [] (0, [])
      out := { out with tried := out.tried + 1 }
      let all : List Nat := match e with
        | .stop y pc => code y pc :: l
        | _ => l
      for x in all do
        match out.hits.find? (·.code == x) with
        | none => out := { out with hits := ⟨x, as, v, usedAt x as e⟩ :: out.hits }
        | some old => if !old.used && usedAt x as e then
            out := { out with hits := out.hits.map fun o => if o.code == x then ⟨x, as, v, true⟩ else o }
      match e with
      | .long => if !all.any (· ≥ 2 ^ 40) then slow := slow + 1; if out.long.isNone && !all.any (· ≥ 2 ^ 40) then out := { out with long := some as }
      | .round => slow := slow + 1; if out.round.isNone then out := { out with round := some (as, v) }
      | _ => pure ()
  return out

end A64Safe.Hunt

import A64Safe.Quest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Hunt

open A64 A64Run A64Safe

abbrev Ram := Array Nat

def Ram.byte (m : Ram) (a : Nat) : Nat := m.getD a 256

def Ram.get (m : Ram) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => let b := m.byte a; if b < 256 then (Ram.get m (a + 1) n).map (· * 256 + b) else none

def Ram.put (m : Ram) (a v : Nat) : Nat → Ram
  | 0 => m
  | n + 1 => Ram.put (m.setIfInBounds a (v % 256)) (a + 1) (v / 256) n

def Ram.load (m : Ram) (o : BitVec 64) (w : Width) : Option (BitVec w.bits) := (m.get o.toNat (widthBytes w)).map (BitVec.ofNat w.bits)

def Ram.store (m : Ram) (size : Nat) (o : BitVec 64) (w : Width) (v : BitVec w.bits) : Option Ram :=
  let e := o.toNat + widthBytes w
  if e ≤ size then some ((if m.size < e then m ++ Array.replicate (e - m.size) 256 else m).put o.toNat v.toNat (widthBytes w)) else none

def Ram.loadN (m : Ram) (o : BitVec 64) (h : Bool) : Option (BitVec 32) := (m.get o.toNat (nBytes h)).map (BitVec.ofNat 32)

def Ram.storeN (m : Ram) (size : Nat) (o : BitVec 64) (h : Bool) (v : BitVec 32) : Option Ram :=
  let e := o.toNat + nBytes h
  if e ≤ size then some ((if m.size < e then m ++ Array.replicate (e - m.size) 256 else m).put o.toNat v.toNat (nBytes h)) else none

inductive Reply (w : Width) where
  | val (v : BitVec w.bits)
  | stop
  | late

structure Asked where
  t : (w : Width) → Nat → List Val → BitVec w.bits
  p : (w : Width) → Nat → List Val → Reply w

def Asked.of (C : Calls) : Asked := ⟨C.t, fun w g as => match C.p w g as with
  | some v => .val v
  | none => .stop⟩

inductive Went where
  | ret (r : Nat)
  | jump (h : Nat) (as : List Val) (m : Ram)
  | stop (y : Why) (pc : Nat)
  | late (pc : Nat)

def bad (ρ : Env) : Note → Bool
  | .wrap .add w a b => (a.ev ρ w).toNat + (b.ev ρ w).toNat ≥ 2 ^ w.bits
  | .wrap .sub w a b => (a.ev ρ w).toNat < (b.ev ρ w).toNat
  | .wrap .mul w a b => (a.ev ρ w).toNat * (b.ev ρ w).toNat ≥ 2 ^ w.bits
  | c => !c.ok ρ

def turned (on : Bool) (w : Width) (v : BitVec w.bits) : BitVec w.bits := if on then ~~~v else v

abbrev Touch := Nat → List Val → List Nat

def join (a b : List Nat) : List Nat := a.foldl (fun l x => if l.contains x then l else x :: l) b

def exec (C : Asked) (T : Touch) (rw : Width) (tw : Nat) : Q → Nat → Env → Ram → List Nat → Went × List Nat
  | .ret e, _, ρ, _, l => (.ret (e.ev ρ rw).toNat, l)
  | .bind w r k, n, ρ, m, l => let on := l.contains (2 ^ 50); let l := if on then l.erase (2 ^ 50) else l
                               let v := Val.mk w (turned on w (r.ev ρ w)); exec C T rw tw k (n + 1) (ρ.set n v) m l
  | .ite c t f, n, ρ, m, l => if c.ev ρ then exec C T rw tw t n ρ m l else exec C T rw tw f n ρ m l
  | .jump h as, _, ρ, m, l => (.jump h (argVals ρ as) m, l)
  | .callT w g as k, n, ρ, m, l => let vs := argVals ρ as; exec C T rw tw k (n + 1) (ρ.set n (Val.mk w (C.t w g vs))) m (if g < 1000 then join (T g vs) l else l)
  | .callP pc w g as k, n, ρ, m, l =>
    let vs := argVals ρ as
    let l := join (T g vs) l
    match C.p w g vs with
    | .val v => exec C T rw tw k (n + 1) (ρ.set n (Val.mk w v)) m l
    | .stop => (.stop .callee pc, l)
    | .late => (.late pc, l)
  | .load pc w size o k, n, ρ, m, l => match m.load (o.ev ρ .x) w with
    | some v => exec C T rw tw k (n + 1) (ρ.set n (Val.mk w v)) m l
    | none => (.stop (missed size w (o.ev ρ .x)) pc, l)
  | .store pc w size o v k, n, ρ, m, l =>
    let a := o.ev ρ .x
    let x := v.ev ρ w
    match m.store size a w x with
    | some m' => exec C T rw tw k n ρ m' l
    | none => (.stop .wild pc, l)
  | .loadN pc h size o k, n, ρ, m, l => match m.loadN (o.ev ρ .x) h with
    | some v => exec C T rw tw k (n + 1) (ρ.set n (Val.mk .w v)) m l
    | none => (.stop (missedN size h (o.ev ρ .x)) pc, l)
  | .storeN pc h size o v k, n, ρ, m, l => match m.storeN size (o.ev ρ .x) h (v.ev ρ .w) with
    | some m' => exec C T rw tw k n ρ m' l
    | none => (.stop .wild pc, l)
  | .note pc c k, n, ρ, m, l =>
    let x := code c.why pc
    let b := bad ρ c; let l := if !l.contains x && b then x :: l else l
    exec C T rw tw k n ρ m (if b && x == tw then 2 ^ 50 :: l else l)

def varsE : E → List Nat
  | .lit _ => []
  | .var _ i => [i]
  | .bin _ a b => varsE a ++ varsE b
  | .shi _ a _ => varsE a
  | .not a => varsE a
  | .low a => varsE a
  | .sx a => varsE a
  | .mulh _ a b => varsE a ++ varsE b
  | .bit _ a => varsE a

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
  | n, .loadN _ _ _ o k => let s := steer keep (n + 1) k; varsE o ++ (if s.contains n then [dark] else []) ++ s.filter (· != n)
  | n, .storeN _ _ _ o _ k => varsE o ++ steer keep n k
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
  | late (pc : Nat)

def brkCode (pc : Nat) : Nat := 2 ^ 40 + pc

def calleeRounds : Nat := 4000

def run (C : Asked) (T : Touch) (rw : Width) (tw : Nat) (qs : Array Q) (keep : Array (List Nat)) (brks : List (Nat × Nat)) : Nat → Nat → Nat → List Val → Ram → List Nat → Nat × List Val → End × List Nat × Nat
  | 0, n, _, _, _, l, _ => (.long, l, n)
  | f + 1, n, h, as, m, l, old =>
    match brks.lookup h with
    | some pc => (.long, brkCode pc :: l, n)
    | none =>
    match exec C T rw tw (qs.getD h (.ret (.lit 0))) as.length (envOf as) m l with
    | (.ret r, l) => (.ret r, l, n + 1)
    | (.stop y pc, l) => (.stop y pc, l, n + 1)
    | (.late pc, l) => (.late pc, l, n + 1)
    | (.jump h' as' m', l) =>
      let ks := keep.getD h' [dark]
      if h' == old.1 && !ks.contains dark && ks.all (fun j => as'[j]? == old.2[j]?) then (.round, l, n + 1)
      else run C T rw tw qs keep brks f (n + 1) h' as' m' l (if n.isPowerOfTwo then (h', as') else old)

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

def floats (ks : List Nat) : List Nat :=
  let own := ks.filterMap fun k => if 0x3f00000000000000 ≤ k && k < 0x4400000000000000 then some (Float.ofBits (UInt64.ofNat k)) else none
  let base := [0.0, 1.0, 0.5, 2.0, 7.0, 31.0, 32.0, 33.0, 40.0, 63.0, 64.0, 65.0, 100.0, 1000.0, 1e6, 3e9, 1e10, 1e15, 1e20, 1e-3, 1e-9, 1e300]
  let near := own.flatMap fun f => [f, f + 1.0, f - 1.0, f * 2.0, f / 2.0, f + 0.25]
  let all := base ++ near
  ((all ++ all.map fun f => -f).map fun f => f.toBits.toNat) ++ [0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000]

def usesFloat : Prog → Bool
  | .callT _ g _ k => 1000 ≤ g || usesFloat k
  | .callP _ _ _ k | .bind _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => usesFloat k
  | .ite _ t f => usesFloat t || usesFloat f
  | _ => false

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
  | .bit _ a => mulE a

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
  | .loadN _ o k => mulE o || multiplies k
  | .storeN _ _ o v k => mulE o || mulE v || multiplies k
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
  late : List (Nat × List Val) := []
  tried : Nat := 0
  cut : Bool := false

def same : End → End → Bool
  | .ret a, .ret b => a == b
  | _, _ => false

structure Way where
  level : Nat := 0
  path : Nat := 0

def Way.turn (l : Way) (t forced : Bool) : Way :=
  if forced then { l with level := l.level + 1 } else { l with path := (l.path * 2 + (if t then 1 else 2)) % 1000000007 }

structure Miss where
  way : Way
  w : Width
  d : Nat
  ts : List Nat
  band : Option (Nat × Nat) := none

inductive Seen where
  | hit
  | miss (m : Miss)
  | lost

structure Goal where
  code : Nat
  gs : List Nat := []
  deep : Nat → Nat → Way → List Val → Seen := fun _ _ _ _ => .hit

def nowhere : Q := .jump (10 ^ 9) []

def isNowhere : Q → Bool
  | .jump h _ => h == 10 ^ 9
  | _ => false

def isGoal (x : Goal) : Q → Bool
  | .callT _ g _ _ => x.gs.contains g
  | .callP pc _ g _ _ => x.gs.contains g || code .callee pc == x.code
  | .load pc _ _ _ _ => code .wild pc == x.code || code .raw pc == x.code
  | .store pc _ _ _ _ _ => code .wild pc == x.code
  | .loadN pc _ _ _ _ => code .wild pc == x.code || code .raw pc == x.code
  | .storeN pc _ _ _ _ _ => code .wild pc == x.code
  | .note pc c _ => code c.why pc == x.code
  | _ => false

def aim (x : Goal) (R : List Nat) : Q → Q × Bool
  | .ret _ => (nowhere, false)
  | .jump h as => if R.contains h then (.jump h as, true) else (nowhere, false)
  | .bind w r k => let (k, b) := aim x R k; if b then (.bind w r k, true) else (nowhere, false)
  | .ite c t f =>
    let (t, a) := aim x R t
    let (f, b) := aim x R f
    if a || b then (.ite c t f, true) else (nowhere, false)
  | q@(.callT w g as k) => let (k, b) := aim x R k; if b || isGoal x q then (.callT w g as k, true) else (nowhere, false)
  | q@(.callP pc w g as k) => let (k, b) := aim x R k; if b || isGoal x q then (.callP pc w g as k, true) else (nowhere, false)
  | q@(.load pc w s o k) => let (k, b) := aim x R k; if b || isGoal x q then (.load pc w s o k, true) else (nowhere, false)
  | q@(.store pc w s o v k) => let (k, b) := aim x R k; if b || isGoal x q then (.store pc w s o v k, true) else (nowhere, false)
  | q@(.loadN pc h s o k) => let (k, b) := aim x R k; if b || isGoal x q then (.loadN pc h s o k, true) else (nowhere, false)
  | q@(.storeN pc h s o v k) => let (k, b) := aim x R k; if b || isGoal x q then (.storeN pc h s o v k, true) else (nowhere, false)
  | q@(.note pc c k) => let (k, b) := aim x R k; if b || isGoal x q then (.note pc c k, true) else (nowhere, false)

def aims (x : Goal) (qs : List Q) : Array Q :=
  let rec go : Nat → List Nat → List Nat
    | 0, R => R
    | f + 1, R =>
      let R' := qs.zipIdx.filterMap fun (q, i) => if (aim x R q).2 then some i else none
      if R'.length == R.length then R else go f R'
  let R := go (qs.length + 1) []
  (qs.map fun q => (aim x R q).1).toArray

def wantCmp (w : Width) (o : Nat) (x y seed : Nat) (level : Way) : Miss :=
  let B := 2 ^ w.bits
  let d := (x + B - y) % B
  let r := rnd seed level.level 3
  let r2 := rnd seed level.level 4
  match o with
  | 0 => ⟨level, w, d, [0], none⟩
  | 1 => ⟨level, w, d, [1, B - 1, r % B], none⟩
  | 2 => ⟨level, w, d, ([r, r2, r / 3, r2 / 3].map (· % (y + 1)) ++ [y, 1]).map (fun t => (B - t) % B), some (B - 1, Nat.log2 (y + 1))⟩
  | _ => ⟨level, w, d, [r, r2, r / 3, r2 / 3].map (· % (B - y)) ++ [1, 0], some (0, Nat.log2 (B - y))⟩

def wants (ρ : Env) (seed : Nat) (level : Way) : Cnd → Bool → Option Miss
  | .cmp o w a b, t =>
    let x := (a.ev ρ w).toNat
    let y := (b.ev ρ w).toNat
    let k := match o, t with
      | .eq, true | .ne, false => 0
      | .eq, false | .ne, true => 1
      | .ult, true | .ule, true | .slt, true | .sle, true => 2
      | _, _ => 3
    let fixed := match a with
      | .lit _ => true
      | _ => false
    some (if fixed then wantCmp w (if k == 2 then 3 else if k == 3 then 2 else k) y x seed level else wantCmp w k x y seed level)
  | .bit w a k, _ => let x := (a.ev ρ w).toNat; some ⟨level, w, x, [x ^^^ 2 ^ k], none⟩
  | .not c, t => wants ρ seed level c (!t)
  | .and a b, true => if a.ev ρ then wants ρ seed level b true else wants ρ seed level a true
  | .and a b, false => if seed % 2 == 0 then wants ρ seed level a false else wants ρ seed level b false
  | .or a b, false => if a.ev ρ then wants ρ seed level a false else wants ρ seed level b false
  | .or a b, true => if seed % 2 == 0 then wants ρ seed level a true else wants ρ seed level b true
  | _, _ => none

def noteWants (ρ : Env) (seed : Nat) (level : Way) : Note → Option Miss
  | .shift w b => some (wantCmp w 3 (b.ev ρ w).toNat w.bits seed level)
  | .div w b => some (wantCmp w 0 (b.ev ρ w).toNat 0 seed level)
  | .sdiv w a b =>
    if (b.ev ρ w).toNat == 2 ^ w.bits - 1 then some (wantCmp w 0 (a.ev ρ w).toNat (2 ^ (w.bits - 1)) seed level)
    else some (wantCmp w 0 (b.ev ρ w).toNat (2 ^ w.bits - 1) seed level)
  | .near o _ hi | .cross o _ hi => some (wantCmp .x 3 (o.ev ρ .x).toNat hi seed level)
  | .wrap _ _ _ _ | .args _ _ => none

def refloat (z : List (Width × Nat)) (seed : Nat) (l : Way) (m : Option Miss) : Seen :=
  match (if seed % 3 == 2 || m.isNone then z[seed / 3 % max z.length 1]? else none) with
  | some (w, v) =>
    let B := 2 ^ w.bits
    .miss ⟨l, w, v, [rnd seed l.level 11 % 64, 0, 1, rnd seed l.level 12 % 2 ^ (rnd seed l.level 13 % w.bits), (B - 1 - rnd seed l.level 14 % 64), B / 2 - 1 - rnd seed l.level 15 % 64], none⟩
  | none => match m with
    | some m => .miss m
    | none => .lost

def trail (C : Asked) (x : Goal) (seed : Nat) : Q → Nat → Env → Ram → Way → List (Width × Nat) → Seen ⊕ (Nat × List Val × Ram × Way × List (Width × Nat))
  | .ret _, _, _, _, _, _ => .inl .lost
  | .bind w r k, n, ρ, m, l, z => trail C x seed k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m l z
  | .ite c t f, n, ρ, m, l, z =>
    if c.ev ρ then
      if isNowhere t then .inl (refloat z seed l (wants ρ seed l c false))
      else trail C x seed t n ρ m (l.turn true (isNowhere f)) z
    else
      if isNowhere f then .inl (refloat z seed l (wants ρ seed l c true))
      else trail C x seed f n ρ m (l.turn false (isNowhere t)) z
  | .jump h as, _, ρ, m, l, z => if h == 10 ^ 9 then .inl .lost else .inr (h, argVals ρ as, m, l, z)
  | .callT w g as k, n, ρ, m, l, z =>
    let vs := argVals ρ as
    let z := match g, as, vs with
      | 1006, [p], [v] | 1007, [p], [v] | 1008, [p], [v] | 1009, [p], [v] => (p.1, v.at64.toNat) :: z
      | _, _, _ => z
    let next (_ : Unit) := trail C x seed k (n + 1) (ρ.set n (Val.mk w (C.t w g vs))) m l z
    if x.gs.contains g then match x.deep g seed l vs with
      | .lost => if isNowhere k then .inl .lost else next ()
      | s => .inl s
    else next ()
  | .callP _ w g as k, n, ρ, m, l, z =>
    let vs := argVals ρ as
    let next (_ : Unit) := match C.p w g vs with
      | .val v => trail C x seed k (n + 1) (ρ.set n (Val.mk w v)) m l z
      | _ => .inl .lost
    if x.gs.contains g then match x.deep g seed l vs with
      | .lost => if isNowhere k then .inl .lost else next ()
      | s => .inl s
    else next ()
  | .load pc w _ o k, n, ρ, m, l, z => match m.load (o.ev ρ .x) w with
    | some v => trail C x seed k (n + 1) (ρ.set n (Val.mk w v)) m l z
    | none => .inl (if code .wild pc == x.code || code .raw pc == x.code then .hit else .lost)
  | .store pc w size o v k, n, ρ, m, l, z => match m.store size (o.ev ρ .x) w (v.ev ρ w) with
    | some m' => trail C x seed k n ρ m' l z
    | none => .inl (if code .wild pc == x.code then .hit else .lost)
  | .loadN pc h _ o k, n, ρ, m, l, z => match m.loadN (o.ev ρ .x) h with
    | some v => trail C x seed k (n + 1) (ρ.set n (Val.mk .w v)) m l z
    | none => .inl (if code .wild pc == x.code || code .raw pc == x.code then .hit else .lost)
  | .storeN pc h size o v k, n, ρ, m, l, z => match m.storeN size (o.ev ρ .x) h (v.ev ρ .w) with
    | some m' => trail C x seed k n ρ m' l z
    | none => .inl (if code .wild pc == x.code then .hit else .lost)
  | .note pc c k, n, ρ, m, l, z =>
    if code c.why pc == x.code then
      if bad ρ c then .inl .hit
      else if isNowhere k then .inl (match noteWants ρ seed l c with | some m => .miss m | none => .lost)
      else trail C x seed k n ρ m l z
    else trail C x seed k n ρ m l z

def follow (C : Asked) (x : Goal) (seed : Nat) (qs : Array Q) : Nat → Nat → List Val → Ram → Way → List (Width × Nat) → Seen × Nat
  | 0, _, _, _, _, _ => (.lost, 0)
  | f + 1, h, as, m, l, z => match trail C x seed (qs.getD h nowhere) as.length (envOf as) m l z with
    | .inl s => (s, f)
    | .inr (h', as', m', l', z') => follow C x seed qs f h' as' m' l' z'

def bitsOf (v : Val) : Nat := match v with
  | .w _ => 32
  | .x _ => 64

def natOf (v : Val) : Nat := match v with
  | .w v => v.toNat
  | .x v => v.toNat

def withBits (v : Val) (n : Nat) : Val := match v with
  | .w _ => .w (BitVec.ofNat 32 n)
  | .x _ => .x (BitVec.ofNat 64 n)

inductive Climb where
  | done (as : List Val)
  | higher (as : List Val) (m : Miss)
  | stuck

def climb (look : List Val → Seen × Nat) (as : List Val) (j : Nat) (level t : Nat) (blind : Nat := 5) (free : Nat := 0) (fails : Nat := 700) : Climb × Nat × Nat := Id.run do
  let v := as.getD j (.w 0)
  let n := bitsOf v
  let mut stack : List (Nat × Nat) := [(0, natOf v)]
  let mut left := 700
  let mut fails := fails
  let mut cost := 0
  for _ in [0:2000] do
    match stack with
    | [] => return (.stuck, 700 - left, cost)
    | (k, x) :: rest =>
      stack := rest
      if n ≤ k then continue
      if left == 0 || fails == 0 then return (.stuck, 700 - left, cost)
      for x in [x ^^^ 2 ^ k, x] do
        if k < blind then stack := (k + 1, x) :: stack
        else
          left := left - 1
          let as' := as.set j (withBits v x)
          let (seen, k') := look as'
          cost := cost + k'
          match seen with
          | .hit => return (.done as', 700 - left, cost)
          | .lost => fails := fails - 1
          | .miss m =>
            if level < m.way.level then return (.higher as' m, 700 - left, cost)
            if m.way.level == level && (m.d % 2 ^ (min (k + 1) m.w.bits)) >>> free == (t % 2 ^ (min (k + 1) m.w.bits)) >>> free then stack := (k + 1, x) :: stack
            else fails := fails - 1
  return (.stuck, 700 - left, cost)

def topOf (l : Array (List Val × Miss)) : Nat := l.foldl (fun a p => max a p.2.way.level) 0

def keepWay (cap : Nat) (l : Array (List Val × Miss)) (seed : Nat) (as : List Val) (m : Miss) : Array (List Val × Miss) :=
  match l.findIdx? fun p => p.2.way.path == m.way.path with
  | some i => if (l.getD i (as, m)).2.way.level < m.way.level then l.setIfInBounds i (as, m) else l
  | none =>
    if l.size < cap then l.push (as, m) else
    let low := l.foldl (fun a p => min a p.2.way.level) m.way.level
    if low < m.way.level || (1 < cap && seed % 4 == 0) then match l.findIdx? fun p => p.2.way.level == low with
      | some i => l.setIfInBounds i (as, m)
      | none => l
    else l

def rounds : Nat := 400

def chaseWith (cap : Nat) (C : Asked) (x : Goal) (qs : List Q) (first : Nat → List Val) (budget steps : Nat) : Option (List Val) × Nat := Id.run do
  let ps := aims x qs
  let look (seed : Nat) (as : List Val) := let (s, f) := follow C x seed ps rounds 0 as #[] {} []; (s, rounds - f)
  let mut ways : Array (List Val × Miss) := #[]
  let mut cost := 0
  for i in [0:200] do
    if steps ≤ cost then return (none, cost)
    let as := first i
    let (s, k) := look i as
    cost := cost + k
    match s with
    | .hit => return (some as, cost)
    | .lost => pure ()
    | .miss m => ways := keepWay cap ways i as m
  let mut left := budget
  for i in [0:100000] do
    if left == 0 || steps ≤ cost then return (none, cost)
    let other := first (200 + i)
    if i % 48 == 47 then
      let (s, k) := look i other
      cost := cost + k
      match s with
      | .hit => return (some other, cost)
      | .miss m => ways := #[(other, m)]
      | .lost => pure ()
    if ways.isEmpty then return (none, cost)
    let high := ways.filter fun p => p.2.way.level == topOf ways
    let from_ := if i / 4 % 3 == 2 then ways else high
    let (as, m) := from_.getD (rnd (i / 4) 5 1 % max from_.size 1) (other, ⟨{}, .w, 0, [], none⟩)
    if 0 < m.way.level then
      for q in [0:24] do
        let as' := as.zipIdx.map fun (v, j) => withBits v (natOf v ^^^ rnd (i + 1000 * q) j 7 <<< (rnd (i + 1000 * q) j 8 % bitsOf v))
        left := left - 1
        let (s, k) := look i as'
        cost := cost + k
        match s with
        | .hit => return (some as', cost)
        | .miss m' => if m.way.level < m'.way.level then ways := keepWay cap ways i as' m'
        | .lost => pure ()
    let as := if i % 4 == 3 then other else if i % 4 == 0 then as
      else if i % 4 == 1 then as.zipIdx.map fun (v, j) => withBits v (natOf v ^^^ rnd i j 5 <<< (rnd i j 6 % bitsOf v))
      else as.zipIdx.map fun (v, j) => if rnd i j 9 % 2 == 0 then other.getD j v else v
    left := left - 1
    let (s, k) := look i as
    cost := cost + k
    match s with
    | .hit => return (some as, cost)
    | .lost => pure ()
    | .miss m' =>
      ways := keepWay cap ways i as m'
      if m.way.level ≤ m'.way.level then
        let j := rnd i 6 1 % max as.length 1
        let wide := m'.ts.getD (rnd i 7 1 % max m'.ts.length 1) 0
        for (t, blind, free, fails) in (m'.band.toList.map fun (t, f) => (t, f, f, 80)) ++ (m'.ts.map (·, 0, 0, 80)) ++ [(wide, 5, 0, 700)] do
          let (r, used, k) := climb (look i) as j m'.way.level t blind free fails
          left := left - min left used
          cost := cost + k
          match r with
          | .done as => return (some as, cost)
          | .higher as m =>
            ways := keepWay cap ways i as m
            break
          | .stuck => pure ()
  return (none, cost)

def chase (C : Asked) (x : Goal) (qs : List Q) (first : Nat → List Val) (budget steps : Nat) : Option (List Val) × Bool :=
  let (a, k) := chaseWith 1 C x qs first (budget / 2) (steps / 2)
  if a.isSome then (a, false) else
  let (b, l) := chaseWith 8 C x qs (fun i => first (i + 5000)) (budget / 2) (steps / 2)
  (b, b.isNone && (steps / 2 ≤ k || steps / 2 ≤ l))

structure Task where
  goals : List Goal := []
  ending : Bool := false
  touch : Touch := fun _ _ => []
  chased : Nat := 0
  own : Nat := 0
  steps : Nat := 0

def hunt (C : Asked) (u : Fn) (ps : List Prog) (ks : List Nat) (brks : List (Nat × Nat)) (n fuel : Nat) (task : Task := {}) (asm : Asm := {}) : Hunted := Id.run do
  let ql := quests u ps asm
  let qs := ql.toArray
  let ws := u.sig.args
  let extra := if ps.any usesFloat then floats ks else []
  let pools := (ws.map fun w => if w == .x then pool w ks ++ extra.toArray else pool w ks).toArray
  let mut out : Hunted := {}
  let some_ := pairs pools ws
  let single := if ws.length < 2 then [] else [0, 1].flatMap fun r => ws.zipIdx.flatMap fun (_, j) => (pools.getD j #[]).toList.map fun v =>
    ws.zipIdx.map fun (w, k) => Val.mk w (BitVec.ofNat w.bits (if k == j then v else r))
  let more := if ws.isEmpty || n == 0 then #[] else single.toArray
  let total := some_.length + (if ws.isEmpty then 0 else n)
  let front := some_.toArray
  let mut slow := 0
  let mut walked := 0
  let keep := steers qs.toList (u.heads.map fun h => h.params.length)
  let usedAt (x : Nat) (as : List Val) (e : End) : Bool :=
    if numOf x < 3 || 5 < numOf x || 2 ^ 40 ≤ x || (numOf x == 3 && ps.any multiplies) then true
    else let (e', _, _) := run C (fun _ _ => []) u.sig.ret x qs keep brks fuel 0 0 as #[] [] (0, []); !same e e'
  let mut open_ := task.goals.map (·.code)
  let mut opened := task.ending
  for i in [0:total + more.size] do
    if front.size ≤ i && open_.isEmpty && !opened then break
    if task.steps != 0 && task.steps ≤ walked then out := { out with cut := true }; break
    if slow < 12 then
      let as := if h : i < front.size then front[i] else if i < front.size + more.size then more.getD (i - front.size) [] else input pools ws 7 (i - more.size)
      let (e, l, v) := run C task.touch u.sig.ret 0 qs keep brks fuel 0 0 as #[] [] (0, [])
      out := { out with tried := out.tried + 1 }
      walked := walked + v
      let all : List Nat := match e with
        | .stop y pc => code y pc :: l
        | _ => l
      for x in all do
        match out.hits.find? (·.code == x) with
        | none =>
          let used := usedAt x as e
          out := { out with hits := ⟨x, as, v, used⟩ :: out.hits }
          if used then open_ := open_.filter (· != x)
        | some old => if !old.used && usedAt x as e then
            open_ := open_.filter (· != x)
            out := { out with hits := out.hits.map fun o => if o.code == x then ⟨x, as, v, true⟩ else o }
      match e with
      | .long => if !all.any (fun x => 2 ^ 40 ≤ x && x < 2 ^ 41) then slow := slow + 1; if out.long.isNone && !all.any (fun x => 2 ^ 40 ≤ x && x < 2 ^ 41) then out := { out with long := some as }
      | .round => slow := slow + 1; opened := false; if out.round.isNone then out := { out with round := some (as, v) }
      | .late pc => if (out.late.lookup pc).isNone then out := { out with late := out.late ++ [(pc, as)] }
      | _ => pure ()
  if n != 0 && !ws.isEmpty then
    let hits := out.hits
    let late := out.late
    let missing := task.goals.filter fun x => !hits.any (·.code == x.code) && !late.any fun p => code .callee p.1 == x.code
    for x in missing do
      if !out.hits.any (·.code == x.code) then
        let (found, short) := chase C x ql (fun i => input pools ws 11 i) (if x.gs.isEmpty then task.own else task.chased) (task.steps / max 1 missing.length)
        if short then out := { out with cut := true }
        if let some as := found then
          let (e, l, v) := run C task.touch u.sig.ret 0 qs keep brks fuel 0 0 as #[] [] (0, [])
          let all : List Nat := match e with
            | .stop y pc => code y pc :: l
            | _ => l
          for x in all do
            if !out.hits.any (·.code == x) then out := { out with hits := ⟨x, as, v, usedAt x as e⟩ :: out.hits }
  return out

end A64Safe.Hunt

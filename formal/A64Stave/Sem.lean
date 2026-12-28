import A64Stave.FloatVal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width ShiftKind)
open A64Run (E Cnd Rhs Prog Bin Cmp Env)
open Ir (Val IT)

def rd (V : Env) : Width → Nat → Val
  | .w, i => U (V i).at32
  | .x, i => U (V i).at64

def O.run (o : O) (k : Ir.Key) (a b : Val) : Val :=
  match o with
  | .eq => .bool (a.same b)
  | .ne => .bool (!a.same b)
  | o => k.val (o.tot.int k.it a.toInt b.toInt)

def prod (a b : Val) : Int := a.toInt * b.toInt

structure VE where
  env : Env
  F : Ir.Fixed

instance : CoeFun VE fun _ => Nat → A64Run.Val := ⟨VE.env⟩

def unF : Val → BitVec 64
  | .bits bs => BitVec.ofNat 64 (Ir.nat bs)
  | _ => 0#64

def readK (k : Ir.Key) (r : Ir.Raw) : Val :=
  match k with
  | .float _ => .bits (r.at 0 8)
  | .bool => .bool (r 0 != 0)
  | .int s w => .int ((IT.mk s w.bits).wrap (r.nat 0 (w.bits / 8)))
  | _ => .int 0

def laneKey (k : Bool) : Ir.Key := bif k then kF else kI

def T.den (V : VE) : T → Val
  | .lit k z => k.key.val z
  | .var w i => rd V.env w i
  | .tot o k a b => o.run k.key (a.den V) (b.den V)
  | .cast k a => k.key.val (k.key.it.wrap (a.den V).toInt)
  | .div k a b => match Ir.Arith.run k.key.it .div (a.den V).toInt (b.den V).toInt with
    | .ok z => k.key.val z
    | .trap _ => .int 0
  | .sel c a b => if (c.den V).isTrue then a.den V else b.den V
  | .wide k l a b => .agg [.int (k.key.it.wrap (prod (a.den V) (b.den V) / 2 ^ k.key.it.bits)), .int (l.key.it.wrap (prod (a.den V) (b.den V)))]
  | .hi k a b => .int (k.key.it.wrap (prod (a.den V) (b.den V) / 2 ^ k.key.it.bits))
  | .flit n => Ir.bytesF .f64 n
  | .dbl i => F64 (V.env i).at64
  | .raw a => U (unF (a.den V))
  | .ofB a => F64 (BitVec.ofInt 64 (a.den V).toInt)
  | .fop i a b c => readK i.out (FI.raw V.F i ([a.den V, b.den V, c.den V].take i.arity))
  | .vs t k a => .bits ((V.F.pure (.lane .vecSplat) [.vec t 2, laneKey k] [a.den V]).at 0 16)
  | .vb t u k a =>
    .bits ((V.F.pure (.lane .vecBitcast) [.vec u 2, .vec t 2] [.bits ((V.F.pure (.lane .vecSplat) [.vec t 2, laneKey k] [a.den V]).at 0 16)]).at 0 16)

theorem K.id_inj {a b : K} (h : Nat.beq a.id b.id = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem FI.id_inj {a b : FI} (h : Nat.beq a.id b.id = true) : a = b := by
  have key : ∀ i : FI, FI.ofId i.id = i := by
    intro i
    cases i <;> try rfl
    rename_i s w
    cases s <;> cases w <;> rfl
  rw [← key a, ← key b, Nat.eq_of_beq_eq_true h]

theorem O.id_inj {a b : O} (h : Nat.beq a.id b.id = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem wid_inj {a b : Width} (h : Nat.beq (wid a) (wid b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem intBeq_eq {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [intBeq, Bool.false_eq_true] at h
  · exact congrArg _ (Nat.eq_of_beq_eq_true h)
  · exact congrArg _ (Nat.eq_of_beq_eq_true h)

theorem T.beq_eq {a : T} : ∀ {b : T}, T.beq a b = true → a = b := by
  induction a with
  | lit k z => intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [K.id_inj h.1, intBeq_eq h.2]
  | var w i => intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [Nat.eq_of_beq_eq_true h.1, wid_inj h.2]
  | tot o k x y hx hy =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [O.id_inj h.1, K.id_inj h.2.1, hx h.2.2.1, hy h.2.2.2]
  | cast k x hx => intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h; rw [K.id_inj h.1, hx h.2]
  | div k x y hx hy =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [K.id_inj h.1, hx h.2.1, hy h.2.2]
  | sel c x y hc hx hy =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hc h.1, hx h.2.1, hy h.2.2]
  | wide k l x y hx hy =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [K.id_inj h.1, K.id_inj h.2.1, hx h.2.2.1, hy h.2.2.2]
  | hi k x y hx hy =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [K.id_inj h.1, hx h.2.1, hy h.2.2]
  | flit n => intro b h; cases b <;> simp only [T.beq, Bool.false_eq_true] at h; rw [Nat.eq_of_beq_eq_true h]
  | dbl i => intro b h; cases b <;> simp only [T.beq, Bool.false_eq_true] at h; rw [Nat.eq_of_beq_eq_true h]
  | raw x hx => intro b h; cases b <;> simp only [T.beq, Bool.false_eq_true] at h; rw [hx h]
  | ofB x hx => intro b h; cases b <;> simp only [T.beq, Bool.false_eq_true] at h; rw [hx h]
  | fop i x y z hx hy hz =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [FI.id_inj h.1, hx h.2.1, hy h.2.2.1, hz h.2.2.2]
  | vs t k x hx =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
    rw [Nat.eq_of_beq_eq_true h.1, h.2.1, hx h.2.2]
  | vb t u k x hx =>
    intro b h; cases b <;> simp only [T.beq, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, h.2.2.1, hx h.2.2.2]

theorem Tr.at_push_self {α : Type} : ∀ (d : Nat) (t : Tr α) (i : Nat) (x : α), Tr.at d (Tr.push d t i x) i = x :: Tr.at d t i
  | 0, t, i, x => by cases t <;> rfl
  | d + 1, t, i, x => by
    cases t <;> unfold Tr.push <;> cases hb : Nat.beq (i % 2) 0 <;>
      simp only [Bool.cond_true, Bool.cond_false, Tr.at, hb, Tr.at_push_self d] <;> cases d <;> rfl

theorem Tr.at_push {α : Type} : ∀ (d : Nat) (t : Tr α) (i j : Nat) (x : α),
    Tr.at d (Tr.push d t i x) j = Tr.at d t j ∨ Tr.at d (Tr.push d t i x) j = x :: Tr.at d t j
  | 0, t, i, j, x => by cases t <;> exact .inr rfl
  | d + 1, t, i, j, x => by
    have e : ∀ k, Tr.at d (Tr.nil : Tr α) k = [] := fun k => by cases d <;> rfl
    cases t <;> unfold Tr.push <;> cases Nat.beq (i % 2) 0 <;> cases hc : Nat.beq (j % 2) 0 <;>
      simp only [Bool.cond_true, Bool.cond_false, Tr.at, hc, e, true_or] <;>
      first
        | exact Tr.at_push d _ (i / 2) (j / 2) x
        | exact (Tr.at_push d .nil (i / 2) (j / 2) x).imp (fun h => h.trans (e _)) fun h => h.trans (congrArg _ (e _))

theorem Tr.mem_push {α : Type} {d : Nat} {t : Tr α} {i j : Nat} {x y : α} (h : y ∈ Tr.at d (Tr.push d t i x) j) : y = x ∨ y ∈ Tr.at d t j := by
  rcases Tr.at_push d t i j x with e | e <;> rw [e] at h
  · exact .inr h
  · exact List.mem_cons.1 h

theorem IEnv.get_nil (i : Nat) : IEnv.get .nil i = none := rfl

theorem IEnv.get_self (I : IEnv) (i : Nat) (t : Option T) : (I.put i t).get i = t := by
  unfold IEnv.get IEnv.put
  rw [Tr.at_push_self]
  unfold IEnv.look
  rw [show Nat.beq i i = true from Nat.beq_refl i]
  rfl

theorem IEnv.get_ne (I : IEnv) {i j : Nat} (t : Option T) (h : i ≠ j) : (I.put i t).get j = I.get j := by
  unfold IEnv.get IEnv.put
  rcases Tr.at_push depth I i j (i, t) with e | e <;> rw [e]
  conv => lhs; unfold IEnv.look
  cases hb : Nat.beq i j with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem MEnv.get_nil (i : Nat) : MEnv.get .nil i = none := rfl

theorem MEnv.get_self (S : MEnv) (s : Slot) : (S.put s).get s.i = some s := by
  unfold MEnv.get MEnv.put
  rw [Tr.at_push_self]
  unfold MEnv.look
  rw [show Nat.beq s.i s.i = true from Nat.beq_refl _]
  rfl

theorem MEnv.get_ne (S : MEnv) (s : Slot) {j : Nat} (h : s.i ≠ j) : (S.put s).get j = S.get j := by
  unfold MEnv.get MEnv.put
  rcases Tr.at_push depth S s.i j s with e | e <;> rw [e]
  conv => lhs; unfold MEnv.look
  cases hb : Nat.beq s.i j with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

def DefsOk (V : VE) (D : Defs) : Prop := ∀ h, ∀ d ∈ Tr.at depth D h, d.1.den V = d.2.den V

theorem defs_nil {V : VE} : DefsOk V .nil := fun _ _ h => by cases h

theorem DefsOk.put {V : VE} {D : Defs} (h : DefsOk V D) {t v : T} (e : t.den V = v.den V) : DefsOk V (D.put t v) := by
  intro k d hd
  rcases Tr.mem_push hd with rfl | hd
  · exact e
  · exact h k d hd

theorem foldL_ok {V : VE} {D : List (T × T)} (h : ∀ d ∈ D, d.1.den V = d.2.den V) (t : T) : (foldL D t).den V = t.den V := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨d, v⟩ := d
    unfold foldL
    cases hb : T.beq d t with
    | true => exact (h (d, v) List.mem_cons_self).symm.trans (congrArg _ (T.beq_eq hb))
    | false => exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem fold_ok {V : VE} {D : Defs} (h : DefsOk V D) (t : T) : (fold D t).den V = t.den V := foldL_ok (h _) t

theorem foldA_ok {V : VE} {D : Defs} (h : DefsOk V D) (t : T) : (foldA D t).den V = t.den V := by
  unfold foldA
  cases T.atom t
  · exact fold_ok h t
  · rfl

theorem foldC_ok {V : VE} {D : Defs} (h : DefsOk V D) (t : T) : (foldC D t).den V = t.den V := by
  unfold foldC
  split
  · rfl
  · rfl
  · exact foldA_ok h _

theorem un_key (w : Width) : (un w).key.it = IT.mk false w.bits := by cases w <;> rfl
theorem sg_key (w : Width) : (sg w).key.it = IT.mk true w.bits := by cases w <;> rfl
theorem un_val (w : Width) (z : Int) : (un w).key.val z = .int z := by cases w <;> rfl
theorem sg_val (w : Width) (z : Int) : (sg w).key.val z = .int z := by cases w <;> rfl

theorem quot_aux (a b : Int) (B : Nat) (h1 : -(B : Int) ≤ a) (h2 : a < B) (b0 : b ≠ 0) (b1 : b ≠ -1) :
    -(B : Int) ≤ a.tdiv b ∧ a.tdiv b < B := by
  by_cases e : b = 1
  · rw [e, Int.tdiv_one]
    exact ⟨h1, h2⟩
  · have h : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
    have h3 : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by omega)
    rw [← h] at h3
    omega

section
variable {V : VE} {D : Defs} (hD : DefsOk V D) {w : Width} {a b : T} {x y : BitVec w.bits}
include hD

omit hD in
theorem foldEq_ok (t : T) : (foldEq t).den V = t.den V := by
  unfold foldEq
  split
  · rename_i a b
    show _ = Val.bool ((a : Int) == (b : Int))
    cases h : Nat.beq a b with
    | true => cases Nat.eq_of_beq_eq_true h; simp [T.den, K.key, Ir.Key.val]
    | false =>
      have : (a : Int) ≠ b := fun e => Nat.ne_of_beq_eq_false h (by omega)
      rw [beq_eq_false_iff_ne.mpr this]
      rfl
  · rfl

theorem bin_den (o : O) (k : K) : (bin D o k a b).den V = o.run k.key (a.den V) (b.den V) := (fold_ok hD _).trans (foldEq_ok _)

theorem bin_un {o : O} {z : Int} (ha : a.den V = U x) (hb : b.den V = U y) (h1 : o ≠ .eq) (h2 : o ≠ .ne)
    (h : o.tot.int (IT.mk false w.bits) (x.toNat : Int) (y.toNat : Int) = z) : (bin D o (un w) a b).den V = .int z := by
  rw [bin_den hD, ha, hb]
  unfold O.run
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rw [un_val, un_key]
    exact congrArg _ h

theorem add_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .add (un w) a b).den V = U (x + y) :=
  bin_un hD ha hb nofun nofun (int_add x y)
theorem sub_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .sub (un w) a b).den V = U (x - y) :=
  bin_un hD ha hb nofun nofun (int_sub x y)
theorem mul_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .mul (un w) a b).den V = U (x * y) :=
  bin_un hD ha hb nofun nofun (int_mul x y)
theorem and_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .and (un w) a b).den V = U (x &&& y) :=
  bin_un hD ha hb nofun nofun (int_and x y)
theorem or_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .or (un w) a b).den V = U (x ||| y) :=
  bin_un hD ha hb nofun nofun (int_or x y)
theorem xor_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .xor (un w) a b).den V = U (x ^^^ y) :=
  bin_un hD ha hb nofun nofun (int_xor x y)
theorem shl_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .shl (un w) a b).den V = U (x <<< (y.toNat % w.bits)) :=
  bin_un hD ha hb nofun nofun (by
    show (IT.mk false w.bits).wrap (_ * 2 ^ _) = _
    rw [maskedU]; exact int_shl x _)
theorem shr_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .shr (un w) a b).den V = U (x >>> (y.toNat % w.bits)) :=
  bin_un hD ha hb nofun nofun (by
    show _ / 2 ^ (IT.mk false w.bits).masked _ = _
    rw [maskedU]; exact int_shr x _)

theorem not_ok (ha : a.den V = U x) : (bin D .not (un w) a (zero .u64)).den V = U (~~~x) := by
  rw [bin_den hD, ha]
  show (un w).key.val _ = _
  rw [un_val, un_key]
  exact congrArg _ (int_not x)

omit hD in
theorem lit_den (k : K) (z : Int) : (lit k z).den V = k.key.val z := by cases k <;> rfl

omit hD in
theorem lit_ok (w : Width) (k : Nat) : (lit (un w) (Int.ofNat k)).den V = .int (k : Int) := (lit_den _ _).trans (un_val w _)
omit hD in
theorem litS_ok (w : Width) (k : Nat) : (lit (sg w) (Int.ofNat k)).den V = .int (k : Int) := (lit_den _ _).trans (sg_val w _)

omit hD in
theorem bits_small (w : Width) {k : Nat} (h : k < w.bits) : (BitVec.ofNat w.bits k).toNat = k := by
  rw [BitVec.toNat_ofNat]
  cases w <;> simp only [Width.bits] at * <;> omega

omit hD in
theorem litU (w : Width) {k : Nat} (h : k < w.bits) : (lit (un w) (Int.ofNat k)).den V = U (BitVec.ofNat w.bits k) := by
  rw [lit_ok, U, bits_small w h]

theorem shlN_ok (ha : a.den V = U x) {k : Nat} (h : k < w.bits) :
    (bin D .shl (un w) a (lit (un w) (Int.ofNat k))).den V = U (x <<< k) := by
  rw [shl_ok hD ha (litU w h), bits_small w h, Nat.mod_eq_of_lt h]

theorem shrN_ok (ha : a.den V = U x) {k : Nat} (h : k < w.bits) :
    (bin D .shr (un w) a (lit (un w) (Int.ofNat k))).den V = U (x >>> k) := by
  rw [shr_ok hD ha (litU w h), bits_small w h, Nat.mod_eq_of_lt h]

theorem castU_int {k : Width} {v : Int} (ha : a.den V = .int v) : (fold D (.cast (un k) a)).den V = U (BitVec.ofInt k.bits v) := by
  rw [fold_ok hD]
  show (un k).key.val ((un k).key.it.wrap (a.den V).toInt) = _
  rw [un_val, un_key, ha, wrapU]
  rfl

theorem castS_int {k : Width} {v : Int} (ha : a.den V = .int v) : (fold D (.cast (sg k) a)).den V = I (BitVec.ofInt k.bits v) := by
  rw [fold_ok hD]
  show (sg k).key.val ((sg k).key.it.wrap (a.den V).toInt) = _
  rw [sg_val, sg_key, ha, wrapS]
  rfl

theorem signed_ok (ha : a.den V = U x) : (signed D w a).den V = I x := by
  unfold signed
  rw [castS_int hD ha, ofInt_toNat]

theorem unsigned_ok (ha : a.den V = I x) : (fold D (.cast (un w) a)).den V = U x := by
  rw [castU_int hD ha, ofInt_toInt']

theorem conv_ok {k : Width} {v : BitVec k.bits} (ha : a.den V = U v) : (conv D k w a).den V = U (v.setWidth w.bits) := by
  unfold conv
  cases hb : Nat.beq (wid k) (wid w) with
  | true =>
    cases wid_inj hb
    rw [BitVec.setWidth_eq]
    exact ha
  | false =>
    show (fold D (.cast (un w) a)).den V = _
    rw [castU_int hD ha, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem sarS_ok (ha : a.den V = U x) {b : T} {k : Nat} (hb : (IT.mk true w.bits).masked (b.den V).toInt = k) :
    (fold D (.cast (un w) (bin D .shr (sg w) (signed D w a) b))).den V = U (x.sshiftRight k) := by
  refine unsigned_ok hD ?_
  rw [bin_den hD, signed_ok hD ha]
  show (sg w).key.val (_ / 2 ^ (sg w).key.it.masked _) = _
  rw [sg_val, sg_key, hb]
  exact congrArg Val.int (int_sar x k)

omit hD in
theorem isTrue_bool (b : Bool) : (Val.bool b).isTrue = b := rfl

theorem sel_ok {c : T} {p : Bool} {u v : Val} (hc : c.den V = .bool p) (ha : a.den V = u) (hb : b.den V = v) :
    (fold D (.sel c a b)).den V = if p then u else v := by
  rw [fold_ok hD]
  show (if (c.den V).isTrue then a.den V else b.den V) = _
  rw [hc, ha, hb]
  rfl

theorem eq_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .eq .bool a b).den V = .bool (x == y) := by
  rw [bin_den hD, ha, hb]
  show Val.bool ((x.toNat : Int) == (y.toNat : Int)) = _
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

theorem ne_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .ne .bool a b).den V = .bool (x != y) := by
  rw [bin_den hD, ha, hb]
  show Val.bool (!((x.toNat : Int) == (y.toNat : Int))) = _
  congr 2
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

omit hD in
theorem ofIf (c : Prop) [Decidable c] : K.bool.key.val (if c then 1 else 0) = .bool (decide c) := by
  by_cases h : c
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem lt_int {u v : Int} (ha : a.den V = .int u) (hb : b.den V = .int v) : (bin D .lt .bool a b).den V = .bool (decide (u < v)) := by
  rw [bin_den hD, ha, hb]
  exact ofIf _

theorem le_int {u v : Int} (ha : a.den V = .int u) (hb : b.den V = .int v) : (bin D .le .bool a b).den V = .bool (decide (u ≤ v)) := by
  rw [bin_den hD, ha, hb]
  exact ofIf _

theorem ult_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .lt .bool a b).den V = .bool (x.ult y) := by
  rw [lt_int hD ha hb, BitVec.ult]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem ule_ok (ha : a.den V = U x) (hb : b.den V = U y) : (bin D .le .bool a b).den V = .bool (x.ule y) := by
  rw [le_int hD ha hb, BitVec.ule]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem slt_ok (ha : a.den V = I x) (hb : b.den V = I y) : (bin D .lt .bool a b).den V = .bool (x.slt y) := lt_int hD ha hb
theorem sle_ok (ha : a.den V = I x) (hb : b.den V = I y) : (bin D .le .bool a b).den V = .bool (x.sle y) := le_int hD ha hb

omit hD in
theorem zeroU (w : Width) : (zero (un w)).den V = U (0#w.bits) := by
  rw [zero, lit_den]
  rw [un_val, U]
  simp

omit hD in
theorem oneU (w : Width) : (one (un w)).den V = U (1#w.bits) := by
  rw [one, lit_den]
  rw [un_val, U]
  cases w <;> rfl

omit hD in
theorem oneS (w : Width) : (one (sg w)).den V = I (1#w.bits) := by
  rw [one, lit_den]
  rw [sg_val, I]
  cases w <;> rfl

theorem isZ_ok (hb : b.den V = U y) : (isZ D w b).den V = .bool (y == 0#w.bits) := eq_ok hD hb (zeroU w)

theorem isM_ok (hb : b.den V = U y) : (isM D w b).den V = .bool (y == BitVec.allOnes w.bits) := by
  refine eq_ok hD hb ?_
  rw [lit_ok, U, BitVec.toNat_allOnes]

omit hD in
theorem runU (x y : BitVec w.bits) (h : y ≠ 0#w.bits) :
    Ir.Arith.run (IT.mk false w.bits) .div (x.toNat : Int) (y.toNat : Int) = .ok ((x / y).toNat : Int) := by
  have h0 : y.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; simp))
  have hk : x.toNat / y.toNat < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  show (if (y.toNat : Int) = 0 then _ else (IT.mk false w.bits).keep _) = _
  rw [ite_eq_right (by omega), ← Int.ofNat_tdiv, BitVec.toNat_udiv]
  unfold IT.keep
  rw [ite_eq_left]
  unfold IT.fits IT.lo IT.hi
  have : ((2 ^ w.bits : Nat) : Int) = (2 : Int) ^ w.bits := by simp
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  generalize x.toNat / y.toNat = q at *
  omega

theorem divU (ha : a.den V = U x) (hb : b.den V = U y) (h : y ≠ 0#w.bits) : (fold D (.div (un w) a b)).den V = U (x / y) := by
  rw [fold_ok hD]
  show (match Ir.Arith.run (un w).key.it .div (a.den V).toInt (b.den V).toInt with | .ok z => (un w).key.val z | .trap _ => .int 0) = _
  rw [ha, hb, un_key]
  show (match Ir.Arith.run (IT.mk false w.bits) .div (x.toNat : Int) (y.toNat : Int) with | .ok z => (un w).key.val z | .trap _ => .int 0) = _
  rw [runU x y h]
  exact un_val w _

omit hD in
theorem fitsS (w : Width) (z : Int) (h1 : -(2 ^ (w.bits - 1) : Nat) ≤ z) (h2 : z < (2 ^ (w.bits - 1) : Nat)) : (IT.mk true w.bits).fits z = true := by
  unfold IT.fits IT.lo IT.hi
  cases w <;> simp only [Width.bits, ite_true, Bool.and_eq_true, decide_eq_true_eq] at * <;> omega

omit hD in
theorem quot_small (w : Width) (x y : BitVec w.bits) (h0 : y ≠ 0#w.bits) (h1 : y ≠ BitVec.allOnes w.bits) :
    -(2 ^ (w.bits - 1) : Nat) ≤ x.toInt.tdiv y.toInt ∧ x.toInt.tdiv y.toInt < (2 ^ (w.bits - 1) : Nat) := by
  have hx1 := BitVec.le_toInt x
  have hx2 := BitVec.toInt_lt (x := x)
  have e0 : y.toInt ≠ 0 := fun e => h0 (BitVec.eq_of_toInt_eq (by rw [e, BitVec.toInt_zero]))
  have e1 : y.toInt ≠ -1 := fun e => h1 (BitVec.eq_of_toInt_eq (by rw [e]; cases w <;> decide))
  have c : ((2 ^ (w.bits - 1) : Nat) : Int) = (2 : Int) ^ (w.bits - 1) := by simp
  exact quot_aux _ _ _ (by omega) (by omega) e0 e1

omit hD in
theorem runS (x y : BitVec w.bits) (h0 : y ≠ 0#w.bits) (h1 : y ≠ BitVec.allOnes w.bits) :
    Ir.Arith.run (IT.mk true w.bits) .div x.toInt y.toInt = .ok (x.toInt.tdiv y.toInt) := by
  have e0 : y.toInt ≠ 0 := fun e => h0 (BitVec.eq_of_toInt_eq (by rw [e, BitVec.toInt_zero]))
  show (if y.toInt = 0 then _ else (IT.mk true w.bits).keep _) = _
  rw [ite_eq_right e0]
  unfold IT.keep
  have h := quot_small w x y h0 h1
  rw [ite_eq_left (fitsS w _ h.1 h.2)]

theorem divS (ha : a.den V = I x) (hb : b.den V = I y) (h0 : y ≠ 0#w.bits) (h1 : y ≠ BitVec.allOnes w.bits) :
    (fold D (.div (sg w) a b)).den V = .int (x.toInt.tdiv y.toInt) := by
  rw [fold_ok hD]
  show (match Ir.Arith.run (sg w).key.it .div (a.den V).toInt (b.den V).toInt with | .ok z => (sg w).key.val z | .trap _ => .int 0) = _
  rw [ha, hb, sg_key]
  show (match Ir.Arith.run (IT.mk true w.bits) .div x.toInt y.toInt with | .ok z => (sg w).key.val z | .trap _ => .int 0) = _
  rw [runS x y h0 h1]
  exact sg_val w _

omit hD in
theorem lit_pos {k : K} {j : Nat} (hb : (T.lit k (.ofNat (j + 1))).den V = U y) : y.toNat = j + 1 := by
  cases k <;> simp [T.den, K.key, Ir.Key.val, U] at hb <;> omega

omit hD in
theorem lit_zero {k : K} (hb : (T.lit k (.ofNat 0)).den V = U y) : y = 0#w.bits := by
  apply BitVec.eq_of_toNat_eq
  cases k <;> simp [T.den, K.key, Ir.Key.val, U] at hb <;> simp <;> omega

theorem udivT_ok (ha : a.den V = U x) (hb : b.den V = U y) : (udivT D w a b).den V = U (x / y) := by
  unfold udivT
  split
  · refine divU hD ha hb ?_
    rintro rfl
    have := lit_pos hb
    simp at this
  · rw [lit_zero hb, BitVec.udiv_zero]
    exact zeroU w
  · have hz := isZ_ok hD hb
    refine (sel_ok hD hz (zeroU w) rfl).trans ?_
    by_cases h : y = 0#w.bits
    · subst h
      simp only [BEq.rfl, ite_true, BitVec.udiv_zero]
    · have hb' := beq_eq_false_iff_ne.mpr h
      rw [hb', ite_eq_right Bool.false_ne_true]
      refine divU hD ha ?_ h
      refine (sel_ok hD hz (oneU w) hb).trans ?_
      rw [hb']
      rfl

omit hD in
theorem small_ok {c : T} (h : small w b = some c) (hb : b.den V = U y) : c.den V = I y ∧ y ≠ 0#w.bits ∧ y ≠ BitVec.allOnes w.bits := by
  unfold small at h
  split at h
  · rename_i k j
    have hy : y.toNat = j + 1 := lit_pos hb
    have h0 : y ≠ 0#w.bits := by
      rintro rfl
      simp at hy
    cases hj : lt (j + 1) (2 ^ (w.bits - 1)) <;> rw [hj] at h
    · cases hq : lt (j + 1) (2 ^ w.bits - 1) <;> rw [hq] at h <;> cases h
      have hq := Nat.le_of_ble_eq_true hq
      have hj : ¬ j + 1 + 1 ≤ 2 ^ (w.bits - 1) := fun e => by
        unfold lt at hj
        rw [Nat.ble_eq_true_of_le e] at hj
        cases hj
      refine ⟨?_, h0, ?_⟩
      · rw [lit_den, sg_val, I, BitVec.toInt_eq_toNat_cond, hy, ite_eq_right (by cases w <;> simp only [Width.bits] at * <;> omega)]
        congr 1
        rw [Int.negSucc_eq]
        cases w <;> simp only [Width.bits] at * <;> omega
      · rintro rfl
        rw [BitVec.toNat_allOnes] at hy
        omega
    · cases h
      have hj := Nat.le_of_ble_eq_true hj
      refine ⟨?_, h0, ?_⟩
      · have h2 : 2 * (j + 1) < 2 ^ w.bits := by cases w <;> simp only [Width.bits] at * <;> omega
        rw [litS_ok, I, BitVec.toInt_eq_toNat_cond, hy, ite_eq_left h2]
      · rintro rfl
        rw [BitVec.toNat_allOnes] at hy
        cases w <;> simp only [Width.bits] at * <;> omega
  · cases h

omit hD in
theorem litDen_ok (hb : b.den V = U y) : (litDen w b = .zero → y = 0#w.bits) ∧ (litDen w b = .ones → y = BitVec.allOnes w.bits) := by
  unfold litDen
  split
  · rename_i k j
    cases h0 : Nat.beq j 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true h0
      exact ⟨fun _ => lit_zero hb, nofun⟩
    | false =>
      cases h1 : Nat.beq j (2 ^ w.bits - 1) with
      | false => exact ⟨nofun, nofun⟩
      | true =>
        refine ⟨nofun, fun _ => ?_⟩
        cases j with
        | zero => cases h0
        | succ j =>
          have h2 := lit_pos hb
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_allOnes, h2]
          exact Nat.eq_of_beq_eq_true h1
  · exact ⟨nofun, nofun⟩

theorem sdivV_ok (ha : a.den V = U x) (hb : b.den V = U y) : (sdivV D w a b).den V = U (A64Run.sdiv x y) := by
  unfold sdivV
  split
  · rename_i c hc
    obtain ⟨h1, h2, h3⟩ := small_ok hc hb
    refine (castU_int hD (divS hD (signed_ok hD ha) h1 h2 h3)).trans ?_
    unfold A64Run.sdiv
    have e0 : (y.toInt == 0) = false := beq_eq_false_iff_ne.mpr fun e => h2 (BitVec.eq_of_toInt_eq (by rw [e, BitVec.toInt_zero]))
    rw [e0, ite_eq_right Bool.false_ne_true]
  have hz := isZ_ok hD hb
  have hn := isM_ok hD hb
  refine (sel_ok hD hz (zeroU w) (sel_ok hD hn (sub_ok hD (zeroU w) ha) rfl)).trans ?_
  unfold A64Run.sdiv
  by_cases h0 : y = 0#w.bits
  · subst h0
    simp
  · have hb0 := beq_eq_false_iff_ne.mpr h0
    have e0 : (y.toInt == 0) = false := beq_eq_false_iff_ne.mpr fun e => h0 (BitVec.eq_of_toInt_eq (by rw [e, BitVec.toInt_zero]))
    rw [hb0, ite_eq_right Bool.false_ne_true, e0, ite_eq_right Bool.false_ne_true]
    by_cases h1 : y = BitVec.allOnes w.bits
    · subst h1
      rw [ite_eq_left (beq_self_eq_true _)]
      have : (BitVec.allOnes w.bits).toInt = -1 := by cases w <;> decide
      rw [this, Int.tdiv_neg, Int.tdiv_one, BitVec.ofInt_neg, ofInt_toInt', BitVec.zero_sub]
    · have hb1 := beq_eq_false_iff_ne.mpr h1
      rw [hb1, ite_eq_right Bool.false_ne_true]
      refine castU_int hD (divS hD (signed_ok hD ha) ?_ h0 h1)
      have hor : (bin D .or .bool (isZ D w b) (isM D w b)).den V = .bool false := by
        rw [bin_den hD, hz, hn, hb0, hb1]; rfl
      exact sel_ok hD hor (oneS w) (signed_ok hD hb)

theorem sdivT_ok (ha : a.den V = U x) (hb : b.den V = U y) : (sdivT D w a b).den V = U (A64Run.sdiv x y) := by
  obtain ⟨h0, h1⟩ := litDen_ok hb
  unfold sdivT
  cases h : litDen w b with
  | zero =>
    rw [h0 h]
    refine (zeroU w).trans (congrArg U ?_)
    unfold A64Run.sdiv
    simp
  | ones =>
    rw [h1 h]
    refine (sub_ok hD (zeroU w) ha).trans (congrArg U ?_)
    unfold A64Run.sdiv
    have h2 : (BitVec.allOnes w.bits).toInt = -1 := by cases w <;> decide
    rw [h2, Int.tdiv_neg, Int.tdiv_one, BitVec.ofInt_neg, ofInt_toInt', BitVec.zero_sub]
    rfl
  | other => exact sdivV_ok hD ha hb

theorem shiT_ok (ha : a.den V = U x) {k : Nat} {o : ShiftKind} {t : T} (h : shiT D w a k o = some t) : t.den V = U (A64Run.evShi o x k) := by
  cases o <;> simp only [shiT] at h
  case lsl =>
    cases hk : lt k w.bits <;> rw [hk] at h <;> cases h
    exact shlN_ok hD ha (Nat.le_of_ble_eq_true hk)
  case lsr =>
    cases hk : lt k w.bits <;> rw [hk] at h <;> cases h
    exact shrN_ok hD ha (Nat.le_of_ble_eq_true hk)
  case asr =>
    cases hk : lt k w.bits <;> rw [hk] at h <;> cases h
    refine sarS_ok hD ha ?_
    rw [litS_ok]
    exact maskedN w k (Nat.le_of_ble_eq_true hk) true
  case ror =>
    cases hk : (lt k w.bits && lt 0 k) <;> rw [hk] at h <;> cases h
    rw [Bool.and_eq_true] at hk
    have h1 : k < w.bits := Nat.le_of_ble_eq_true hk.1
    have h2 : 0 < k := Nat.le_of_ble_eq_true hk.2
    exact or_ok hD (shrN_ok hD ha h1) (shlN_ok hD ha (by omega))

theorem binT_ok {t : T} (ha : a.den V = U x) (hb : b.den V = U y) {o : Bin} (ht : binT D w a b o = some t) :
    t.den V = U (A64Run.evBin o x y) := by
  cases o <;> simp only [binT, Option.some.injEq, reduceCtorEq] at ht
  all_goals subst ht
  · exact add_ok hD ha hb
  · exact sub_ok hD ha hb
  · exact mul_ok hD ha hb
  · exact and_ok hD ha hb
  · exact or_ok hD ha hb
  · exact xor_ok hD ha hb
  · exact udivT_ok hD ha hb
  · exact sdivT_ok hD ha hb
  · exact shl_ok hD ha hb
  · exact shr_ok hD ha hb
  · refine sarS_ok hD ha ?_
    rw [signed_ok hD hb]
    exact maskedS w y true

theorem hiU {a b : T} {x y : BitVec 64} (ha : a.den V = U x) (hb : b.den V = U y) :
    (fold D (.hi .u64 a b)).den V = U (A64Run.umulh x y) := by
  rw [fold_ok hD]
  show Val.int ((IT.mk false 64).wrap (((a.den V).toInt * (b.den V).toInt) / 2 ^ 64)) = _
  rw [ha, hb, wrapU]
  unfold A64Run.umulh U
  congr 3

theorem hiS {a b : T} {x y : BitVec 64} (ha : a.den V = I x) (hb : b.den V = I y) :
    (fold D (.hi .i64 a b)).den V = I (A64Run.smulh x y) := by
  rw [fold_ok hD]
  show Val.int ((IT.mk true 64).wrap (((a.den V).toInt * (b.den V).toInt) / 2 ^ 64)) = _
  rw [ha, hb, show IT.mk true 64 = IT.mk true Width.x.bits from rfl, wrapS .x]
  unfold A64Run.smulh I
  congr 2
  show BitVec.ofInt 64 ((x.toInt * y.toInt) / 2 ^ 64) = _
  generalize x.toInt * y.toInt = z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

def MEnvOk (V : VE) (ρ : Env) (S : MEnv) : Prop := ∀ i s, MEnv.get S i = some s → s.t.den V = rd ρ s.w i ∧ Low s.z (ρ i).at64.toNat

theorem xE_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (e : E) : ∀ (w : Width) (t : T), xE S D e w = some t → t.den V = U (e.ev ρ w) := by
  induction e with
  | lit n =>
    intro w t h
    cases h
    rw [lit_ok]
    show _ = U (BitVec.ofNat w.bits n)
    rw [U, BitVec.toNat_ofNat]
  | var k i =>
    intro w t h
    simp only [xE, Option.bind_eq_some_iff] at h
    obtain ⟨s, h1, h2⟩ := h
    cases hk : Nat.beq (wid s.w) (wid k) <;> rw [hk] at h2 <;> cases h2
    have h3 := (hS i s h1).1
    cases wid_inj hk
    have hw : ∀ k : Width, ∀ v : BitVec k.bits, U (v.setWidth k.bits) = U v := fun k v => by rw [BitVec.setWidth_eq]
    cases hs : s.w <;> rw [hs] at h3 <;> rw [← foldC_ok hD s.t] at h3
    · refine (conv_ok hD (k := .w) h3).trans ?_
      cases w
      · exact hw .w _
      · rfl
    · refine (conv_ok hD (k := .x) h3).trans ?_
      cases w
      · rfl
      · exact hw .x _
  | bin o a b iha ihb =>
    intro w t h
    simp only [xE, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, ht⟩ := h
    exact binT_ok hD (iha w p h1) (ihb w q h2) ht
  | shi o a k ih =>
    intro w t h
    simp only [xE, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    exact shiT_ok hD (ih w p h1) h2
  | not a ih =>
    intro w t h
    simp only [xE, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, rfl⟩ := h
    exact not_ok hD (ih w p h1)
  | low a ih =>
    intro w t h
    simp only [xE, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, rfl⟩ := h
    refine (conv_ok hD (k := .w) (ih .w p h1)).trans ?_
    cases w
    · exact congrArg U (BitVec.setWidth_eq (n := 32) _)
    · rfl
  | sx a ih =>
    intro w t h
    cases w
    · refine (ih .w t h).trans (congrArg U ?_)
      exact (BitVec.signExtend_eq (w := 32) _).symm
    · simp only [xE, Option.map_eq_some_iff] at h
      obtain ⟨p, h1, rfl⟩ := h
      have h2 := signed_ok hD (ih .w p h1)
      have h3 := castS_int hD (k := .x) h2
      have h4 := unsigned_ok hD (w := .x) h3
      exact h4
  | mulh s a b iha ihb =>
    intro w t h
    cases s <;> simp only [xE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;> obtain ⟨p, h1, q, h2, rfl⟩ := h
    · refine (conv_ok hD (k := .x) (hiU hD (iha .x p h1) (ihb .x q h2))).trans ?_
      cases w
      · rfl
      · exact congrArg U (BitVec.setWidth_eq (n := 64) _)
    · have h3 := hiS hD (signed_ok hD (w := .x) (iha .x p h1)) (signed_ok hD (w := .x) (ihb .x q h2))
      refine (conv_ok hD (k := .x) (unsigned_ok hD (w := .x) h3)).trans ?_
      cases w
      · rfl
      · exact congrArg U (BitVec.setWidth_eq (n := 64) _)
  | bit _ _ =>
    intro w t h
    cases h

theorem neg_ok (ha : a.den V = U x) : (neg D w a).den V = .bool (x.slt 0#w.bits) := by
  refine slt_ok hD (signed_ok hD ha) ?_
  rw [zero, lit_den]
  rw [sg_val, I, BitVec.toInt_zero]

theorem bit_ok (ha : a.den V = U x) {k : Nat} (h : k < w.bits) :
    (bin D .ne .bool (bin D .and (un w) (bin D .shr (un w) a (lit (un w) (Int.ofNat k))) (one (un w))) (zero (un w))).den V =
      .bool (x.getLsbD k) := by
  rw [ne_ok hD (and_ok hD (shrN_ok hD ha h) (oneU w)) (zeroU w)]
  congr 1
  have h1 : 1 < 2 ^ w.bits := by cases w <;> decide
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h1, bne_iff_ne, ne_eq, Nat.and_comm]

theorem carry_ok (ha : a.den V = U x) (hb : b.den V = U y) :
    (bin D .lt .bool (bin D .add (un w) a b) a).den V = .bool (BitVec.uaddOverflow x y) := by
  rw [ult_ok hD (add_ok hD ha hb) ha]
  congr 1
  unfold BitVec.uaddOverflow BitVec.ult
  have hx := x.isLt
  have hy := y.isLt
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_add]
  by_cases c : x.toNat + y.toNat < 2 ^ w.bits
  · rw [Nat.mod_eq_of_lt c]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

omit hD in
theorem slt_zero (x : BitVec w.bits) : x.slt 0#w.bits = x.msb := by
  rw [BitVec.slt, BitVec.toInt_zero, BitVec.msb_eq_toInt]

theorem addOv_ok (ha : a.den V = U x) (hb : b.den V = U y) :
    (neg D w (bin D .and (un w) (bin D .xor (un w) a (bin D .add (un w) a b)) (bin D .xor (un w) b (bin D .add (un w) a b)))).den V =
      .bool (BitVec.saddOverflow x y) := by
  have hr := add_ok hD ha hb
  rw [neg_ok hD (and_ok hD (xor_ok hD ha hr) (xor_ok hD hb hr)), slt_zero, BitVec.saddOverflow_eq]
  congr 1
  simp only [BitVec.msb_and, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> rfl

theorem subOv_ok (ha : a.den V = U x) (hb : b.den V = U y) :
    (neg D w (bin D .and (un w) (bin D .xor (un w) a b) (bin D .xor (un w) a (bin D .sub (un w) a b)))).den V =
      .bool (BitVec.ssubOverflow x y) := by
  have hr := sub_ok hD ha hb
  rw [neg_ok hD (and_ok hD (xor_ok hD ha hb) (xor_ok hD ha hr)), slt_zero, BitVec.ssubOverflow_eq]
  congr 1
  simp only [BitVec.msb_and, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> rfl

theorem cmpT_ok (ha : a.den V = U x) (hb : b.den V = U y) (o : Cmp) : (cmpT D w a b o).den V = .bool (A64Run.evCmp o x y) := by
  cases o
  · exact eq_ok hD ha hb
  · exact ne_ok hD ha hb
  · exact ult_ok hD ha hb
  · exact ule_ok hD ha hb
  · exact slt_ok hD (signed_ok hD ha) (signed_ok hD hb)
  · exact sle_ok hD (signed_ok hD ha) (signed_ok hD hb)

theorem xC_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (c : Cnd) : ∀ t : T, xC S D c = some t → t.den V = .bool (c.ev ρ) := by
  induction c with
  | tt => intro t h; cases h; rfl
  | ff => intro t h; cases h; rfl
  | cmp o w a b =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    exact cmpT_ok hD (xE_ok hD hS a w p h1) (xE_ok hD hS b w q h2) o
  | bit w a k =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    cases hk : lt k w.bits <;> rw [hk] at h2 <;> cases h2
    exact bit_ok hD (xE_ok hD hS a w p h1) (Nat.le_of_ble_eq_true hk)
  | carry w a b =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    exact carry_ok hD (xE_ok hD hS a w p h1) (xE_ok hD hS b w q h2)
  | addOv w a b =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    exact addOv_ok hD (xE_ok hD hS a w p h1) (xE_ok hD hS b w q h2)
  | subOv w a b =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    exact subOv_ok hD (xE_ok hD hS a w p h1) (xE_ok hD hS b w q h2)
  | not c ih =>
    intro t h
    simp only [xC, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, rfl⟩ := h
    rw [bin_den hD, ih p h1]
    show _ = Val.bool (!c.ev ρ)
    cases c.ev ρ <;> rfl
  | and a b iha ihb =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    rw [bin_den hD, iha p h1, ihb q h2]
    show _ = Val.bool (a.ev ρ && b.ev ρ)
    cases a.ev ρ <;> cases b.ev ρ <;> rfl
  | or a b iha ihb =>
    intro t h
    simp only [xC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    rw [bin_den hD, iha p h1, ihb q h2]
    show _ = Val.bool (a.ev ρ || b.ev ρ)
    cases a.ev ρ <;> cases b.ev ρ <;> rfl

theorem xR_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (r : Rhs) (w : Width) (t : T) (h : xR S D r w = some t) :
    t.den V = U (r.ev ρ w) := by
  cases r with
  | val e => exact xE_ok hD hS e w t h
  | sel c a b =>
    simp only [xR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, r, h3, rfl⟩ := h
    rw [sel_ok hD (xC_ok hD hS c p h1) (xE_ok hD hS a w q h2) (xE_ok hD hS b w r h3)]
    show _ = U (if c.ev ρ then a.ev ρ w else b.ev ρ w)
    cases c.ev ρ <;> rfl

omit hD in
theorem low_of64 {z : Nat} {v : BitVec 64} (h : Low z v.toNat) : ∀ w : Width, Low z (A64Run.of64 w v).toNat
  | .w => by
    show Low z (v.setWidth 32).toNat
    rw [BitVec.toNat_setWidth]
    exact h.mod .w
  | .x => h

omit hD in
theorem low_at32 {z : Nat} {v : A64Run.Val} (h : Low z v.at64.toNat) : Low z v.at32.toNat := by
  cases v with
  | w v =>
    have h1 : (v.setWidth 64).toNat = v.toNat := by rw [BitVec.toNat_setWidth]; have := v.isLt; omega
    have h : Low z (v.setWidth 64).toNat := h
    rw [h1] at h
    exact h
  | x v => exact low_of64 h .w

omit hD in
theorem low_of32 {z : Nat} {v : BitVec 32} (h : Low z v.toNat) : ∀ w : Width, Low z (A64Run.of32 w v).toNat
  | .w => h
  | .x => by
    show Low z (v.setWidth 64).toNat
    rw [BitVec.toNat_setWidth]
    exact h.mod .x

omit hD in
theorem zG_ok {ρ : Env} {f : Nat → Nat} (hf : ∀ i, Low (f i) (ρ i).at64.toNat) (e : E) : ∀ w : Width, Low (zG f e) (e.ev ρ w).toNat := by
  induction e with
  | lit n =>
    intro w
    show Low (litZ n) (BitVec.ofNat w.bits n).toNat
    rw [BitVec.toNat_ofNat]
    exact (litZ_ok n).mod w
  | var k i =>
    intro w
    show Low (f i) _
    have h := hf i
    cases k
    · exact low_of32 (low_at32 h) w
    · exact low_of64 h w
  | bin o a b iha ihb =>
    intro w
    have ha := iha w
    have hb := ihb w
    cases o
    case add => exact low_add (ha.of_le (least_le _ _).1) (hb.of_le (least_le _ _).2)
    case sub => exact low_sub (ha.of_le (least_le _ _).1) (hb.of_le (least_le _ _).2)
    case or => exact low_or (ha.of_le (least_le _ _).1) (hb.of_le (least_le _ _).2)
    case xor => exact low_xor (ha.of_le (least_le _ _).1) (hb.of_le (least_le _ _).2)
    case and =>
      show Low (most (zG f a) (zG f b)) (a.ev ρ w &&& b.ev ρ w).toNat
      rcases most_is (zG f a) (zG f b) with h | h <;> rw [h]
      · exact low_and (.inl ha)
      · exact low_and (.inr hb)
    all_goals exact low0 _
  | shi o a k ih =>
    intro w
    cases o
    case lsl => exact low_shl (ih w)
    all_goals exact low0 _
  | low a ih => exact fun w => low_of32 (ih .w) w
  | not a ih => exact fun w => low0 _
  | sx a ih => exact fun w => low0 _
  | mulh s a b iha ihb => exact fun w => low0 _
  | bit op a ih => exact fun w => low0 _

omit hD in
theorem zGR_ok {ρ : Env} {f : Nat → Nat} (hf : ∀ i, Low (f i) (ρ i).at64.toNat) (r : Rhs) (w : Width) : Low (zGR f r) (r.ev ρ w).toNat := by
  cases r with
  | val e => exact zG_ok hf e w
  | sel c a b =>
    show Low (least (zG f a) (zG f b)) (if c.ev ρ then a.ev ρ w else b.ev ρ w).toNat
    cases c.ev ρ
    · exact (zG_ok hf b w).of_le (least_le _ _).2
    · exact (zG_ok hf a w).of_le (least_le _ _).1

omit hD in
theorem zS_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (i : Nat) : Low (zS S i) (ρ i).at64.toNat := by
  unfold zS
  split
  · rename_i s hs
    exact (hS i s hs).2
  · exact low0 _

omit hD in
theorem zE_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (e : E) (w : Width) : Low (zE S e) (e.ev ρ w).toNat := zG_ok (zS_ok hS) e w

omit hD in
theorem zR_ok {ρ : Env} {S : MEnv} (hS : MEnvOk V ρ S) (r : Rhs) (w : Width) : Low (zR S r) (r.ev ρ w).toNat := zGR_ok (zS_ok hS) r w

omit hD in
theorem cst_ok (t : T) : ∀ n, cst t = some n → n < 2 ^ 64 ∧ t.den V = .int (n : Int) := by
  induction t with
  | lit k z =>
    intro n h
    unfold cst at h
    split at h
    · rename_i m e
      cases e
      cases h1 : Nat.blt m 0x10000000000000000 <;> rw [h1] at h <;> cases h
      exact ⟨Nat.blt_eq.mp h1, rfl⟩
    all_goals simp_all
  | cast k a ih =>
    intro n h
    cases k with
    | u32 =>
      obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (cst a).map _ = some n from h)
      obtain ⟨h2, h3⟩ := ih m h1
      refine ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) h2, (castU_int (D := .nil) (V := V) defs_nil (k := .w) h3).trans ?_⟩
      rw [BitVec.ofInt_natCast, U, BitVec.toNat_ofNat]
      rfl
    | _ => cases h
  | tot o k a b iha _ =>
    intro n h
    unfold cst at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e
    rotate_left
    · cases h
    rename_i a' e
    cases e
    obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, h3⟩ := iha m h1
    refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h2, ?_⟩
    have h4 : a.den V = U (BitVec.ofNat 64 m) := by rw [h3, U, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    refine (shrN_ok (D := .nil) (V := V) defs_nil (w := .x) h4 (k := 32) (by decide)).trans ?_
    show Val.int (((BitVec.ofNat 64 m >>> 32 : BitVec 64).toNat : Nat) : Int) = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    rfl
  | _ => intro n h; cases h

theorem eqF_ok {a b : T} (e : eqF D a b = true) : a.den V = b.den V := by
  unfold eqF at e
  rw [Bool.or_eq_true, Bool.or_eq_true] at e
  rcases e with e | e | e
  · rw [T.beq_eq e]
  · rw [← foldC_ok hD a, T.beq_eq e, foldC_ok hD b]
  · unfold eqN at e
    split at e
    · rename_i n m h1 h2
      cases Nat.eq_of_beq_eq_true e
      rw [(cst_ok a n h1).2, (cst_ok b n h2).2]
    · cases e

end

end A64Stave

import A64Stave.Sem
import IrCode.Trace

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (argX argW fbase)
open Ir (Val IT Types)

theorem bif_some {α : Type} {c : Bool} {x : Option α} {y : α} (h : (bif c then x else none) = some y) : c = true ∧ x = some y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

theorem bytes_nat : ∀ bs : List UInt8, Ir.bytes bs.length (Ir.nat bs) = bs
  | [] => rfl
  | b :: bs => by
    have e : Ir.nat (b :: bs) = b.toNat + 256 * Ir.nat bs := rfl
    have hb : b.toNat < 256 := b.toNat_lt
    show UInt8.ofNat (Ir.nat (b :: bs)) :: Ir.bytes bs.length (Ir.nat (b :: bs) / 256) = _
    have h1 : Ir.nat (b :: bs) / 256 = Ir.nat bs := by rw [e]; omega
    have h2 : UInt8.ofNat (Ir.nat (b :: bs)) = b := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', e]
      omega
    rw [h1, h2, bytes_nat bs]

theorem nat_lt (bs : List UInt8) : Ir.nat bs < 256 ^ bs.length := by
  have h := Ir.Code.nat_bytes bs.length (Ir.nat bs)
  rw [bytes_nat] at h
  rw [h]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem at_length (r : Ir.Raw) (o n : Nat) : (r.at o n).length = n := by
  unfold Ir.Raw.at
  rw [List.length_map, List.length_range]

theorem bits_F64 (r : Ir.Raw) : Val.bits (r.at 0 8) = F64 (dOut r) := by
  have h1 := bytes_nat (r.at 0 8)
  have h2 := nat_lt (r.at 0 8)
  rw [at_length] at h1 h2
  show _ = Val.bits (Ir.bytes 8 (BitVec.ofNat 64 (Ir.nat (r.at 0 8))).toNat)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, h1]

theorem unF_F64 (x : BitVec 64) : unF (F64 x) = x := by
  show BitVec.ofNat 64 (Ir.nat (Ir.bytes 8 x.toNat)) = x
  rw [Ir.Code.nat_bytes]
  refine BitVec.eq_of_toNat_eq ?_
  have := x.isLt
  rw [BitVec.toNat_ofNat]
  omega

theorem F64_ofNat {n : Nat} (h : n < 0x10000000000000000) : Ir.bytesF .f64 n = F64 (BitVec.ofNat 64 n) := by
  unfold F64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem U_inj64 {n : Nat} {x y : BitVec n} (h : U x = U y) : x = y := by
  have h1 : (x.toNat : Int) = y.toNat := Val.int.inj h
  exact BitVec.eq_of_toNat_eq (by omega)

theorem U_int (x : BitVec 64) : BitVec.ofInt 64 (U x).toInt = x := ofInt_toNat x

theorem isF64_eq {k : Ir.Key} (h : isF64 k = true) : k = kF := by
  unfold isF64 at h
  split at h
  · rfl
  · cases h

theorem out_f64 {i : FI} (h : i.out = kF) (r : Ir.Raw) : readK i.out r = F64 (dOut r) := by
  rw [h]
  exact bits_F64 r

section
variable {V : VE}

theorem isF_ok {a : T} : isF a = true → ∃ x, a.den V = F64 x := by
  induction a with
  | dbl i => exact fun _ => ⟨_, rfl⟩
  | flit n => exact fun h => ⟨_, F64_ofNat (Nat.blt_eq.mp h)⟩
  | ofB a => exact fun _ => ⟨_, rfl⟩
  | fop i a b c => exact fun h => ⟨_, out_f64 (isF64_eq h) _⟩
  | sel c a b hc ha hb =>
    intro h
    unfold isF at h
    rw [Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := ha h.1
    obtain ⟨y, hy⟩ := hb h.2
    show ∃ z, (if (c.den V).isTrue then a.den V else b.den V) = F64 z
    cases (c.den V).isTrue
    · exact ⟨y, hy⟩
    · exact ⟨x, hx⟩
  | _ => exact fun h => by cases h

theorem litF_ok {t f : T} (h : litF t = some f) : ∃ x : BitVec 64, t.den V = U x ∧ f.den V = F64 x := by
  unfold litF at h
  split at h
  · rename_i n
    cases hn : Nat.blt n 0x10000000000000000 <;> rw [hn] at h <;> cases h
    have hn := Nat.blt_eq.mp hn
    refine ⟨BitVec.ofNat 64 n, ?_, F64_ofNat hn⟩
    show Val.int (n : Int) = Val.int _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · cases h

variable {D : Defs} (hD : DefsOk V D)
include hD

theorem f1_ok (i : FI) (a : T) (h : i.arity = 1) : (f1 D i a).den V = readK i.out (FI.raw V.F i [a.den V]) := by
  unfold f1
  rw [fold_ok hD]
  show readK i.out (FI.raw V.F i (List.take i.arity _)) = _
  rw [h]
  rfl

theorem f2_ok (i : FI) (a b : T) (h : i.arity = 2) : (f2 D i a b).den V = readK i.out (FI.raw V.F i [a.den V, b.den V]) := by
  unfold f2
  rw [fold_ok hD]
  show readK i.out (FI.raw V.F i (List.take i.arity _)) = _
  rw [h]
  rfl

theorem f3_ok (i : FI) (a b c : T) (h : i.arity = 3) : (f3 D i a b c).den V = readK i.out (FI.raw V.F i [a.den V, b.den V, c.den V]) := by
  unfold f3
  rw [fold_ok hD]
  show readK i.out (FI.raw V.F i (List.take i.arity _)) = _
  rw [h]
  rfl

theorem f1_d {i : FI} {a : T} {x : BitVec 64} (ha : a.den V = F64 x) (h : i.arity = 1) (ho : i.out = kF) : (f1 D i a).den V = F64 (iD1 V.F i x) := by
  rw [f1_ok hD i a h, out_f64 ho, ha]
  rfl

theorem f2_d {i : FI} {a b : T} {x y : BitVec 64} (ha : a.den V = F64 x) (hb : b.den V = F64 y) (h : i.arity = 2) (ho : i.out = kF) :
    (f2 D i a b).den V = F64 (iD2 V.F i x y) := by
  rw [f2_ok hD i a b h, out_f64 ho, ha, hb]
  rfl

theorem f2_b {i : FI} {a b : T} {x y : BitVec 64} (ha : a.den V = F64 x) (hb : b.den V = F64 y) (h : i.arity = 2) (ho : i.out = .bool) :
    (f2 D i a b).den V = .bool (iB V.F i x y) := by
  rw [f2_ok hD i a b h, ho, ha, hb]
  rfl

omit hD in
theorem coreF_ok {t f : T} (h : coreF t = some f) : ∃ x : BitVec 64, t.den V = U x ∧ f.den V = F64 x := by
  unfold coreF at h
  split at h
  · rename_i a
    cases ha : isF a <;> rw [ha] at h <;> cases h
    obtain ⟨x, hx⟩ := isF_ok (V := V) ha
    exact ⟨x, by show U (unF (T.den V _)) = _; rw [hx, unF_F64], hx⟩
  · exact litF_ok h
  · cases h

omit hD in
theorem halfF_ok : ∀ (a b : T) {f : T}, halfF a b = some f →
    ∃ x : BitVec 64, a.den V = U (x.setWidth 32) ∧ b.den V = U ((x >>> 32).setWidth 32) ∧ f.den V = F64 x := by
  have low {t : T} {v : BitVec 64} (h : t.den V = U v) : (T.cast .u32 t).den V = U (v.setWidth 32) := by
    refine (show T.den V (T.cast .u32 t) = _ from castU_int (D := .nil) (V := V) defs_nil (k := .w) h).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rfl
  intro a
  induction a with
  | cast k x _ =>
    intro b f h
    unfold halfF at h
    split at h
    · rename_i h1
      cases h1
      split at h
      · rename_i y
        cases hb : T.beq x y <;> rw [hb] at h
        · cases h
        cases T.beq_eq hb
        obtain ⟨v, h1, h2⟩ := coreF_ok h
        refine ⟨v, low h1, low ?_, h2⟩
        exact shrN_ok (D := .nil) (V := V) defs_nil (w := .x) h1 (k := 32) (by decide)
      · cases h
    all_goals first | (rename_i h1; cases h1) | cases h
  | lit k z =>
    intro b f h
    unfold halfF at h
    split at h
    · rename_i h1; cases h1
    · rename_i n h1
      cases h1
      split at h
      · rename_i m
        obtain ⟨h1, h2⟩ := bif_some h
        cases h2
        rw [Bool.and_eq_true] at h1
        have h3 := Nat.blt_eq.mp h1.1
        have h4 := Nat.blt_eq.mp h1.2
        refine ⟨BitVec.ofNat 64 (m * 0x100000000 + n), ?_, ?_, F64_ofNat (by omega)⟩
        · show Val.int (n : Int) = Val.int _
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          congr 2
          omega
        · show Val.int (m : Int) = Val.int _
          rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          congr 2
          omega
      · cases h
    · rename_i h1; cases h1
    · cases h
  | sel c a b _ ha hb =>
    intro t f h
    unfold halfF at h
    split at h
    · rename_i d p q
      cases hc : T.beq c d <;> rw [hc] at h
      · cases h
      cases T.beq_eq hc
      obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      obtain ⟨v, h4, h5, h6⟩ := ha p h1
      obtain ⟨u, h7, h8, h9⟩ := hb q h3
      show ∃ z : BitVec 64, (if (c.den V).isTrue then a.den V else b.den V) = _ ∧ (if (c.den V).isTrue then p.den V else q.den V) = _ ∧
        (if (c.den V).isTrue then x.den V else y.den V) = _
      cases (c.den V).isTrue
      · exact ⟨u, h7, h8, h9⟩
      · exact ⟨v, h4, h5, h6⟩
    · cases h
  | _ => exact fun b f h => by cases h

omit hD in
theorem pairF_ok {t f : T} (h : pairF t = some f) : ∃ x : BitVec 64, t.den V = U x ∧ f.den V = F64 x := by
  unfold pairF at h
  split at h
  · rename_i a b
    obtain ⟨x, h1, h2, h3⟩ := halfF_ok (V := V) a b h
    refine ⟨x, ?_, h3⟩
    have wide {t : T} {b : BitVec 32} (ht : t.den V = U b) : (T.cast .u64 t).den V = U (b.setWidth 64) := by
      refine (show T.den V (T.cast .u64 t) = _ from castU_int (D := .nil) (V := V) defs_nil (k := .x) ht).trans ?_
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
      rfl
    refine (show T.den V _ = _ from or_ok (D := .nil) (V := V) defs_nil (w := .x) (wide h1)
      (shlN_ok (D := .nil) (V := V) defs_nil (w := .x) (wide h2) (k := 32) (by decide))).trans ?_
    exact congrArg U ((BitVec.or_comm ((x.setWidth 32).setWidth 64) (((x >>> 32).setWidth 32).setWidth 64 <<< 32)).trans (A64Run.glue64 x))
  · cases h

theorem asF_ok {T' : Types} (hO : FloatsOk T' V.F) (t : T) : ∀ f, asF D t = some f → ∃ x : BitVec 64, t.den V = U x ∧ f.den V = F64 x := by
  induction t with
  | raw a _ =>
    intro f h
    unfold asF at h
    cases ha : isF a <;> rw [ha] at h <;> cases h
    obtain ⟨x, hx⟩ := isF_ok (V := V) ha
    refine ⟨x, ?_, (foldA_ok hD a).trans hx⟩
    show U (unF (a.den V)) = _
    rw [hx, unF_F64]
  | tot o k a b ha _ =>
    intro f h
    unfold asF at h
    cases h1 : signOf o k b with
    | none =>
      rw [h1] at h
      obtain ⟨g, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x, h3, h4⟩ := pairF_ok (V := V) h2
      exact ⟨x, h3, (fold_ok hD g).trans h4⟩
    | some i =>
    rw [h1] at h
    obtain ⟨g, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x, h3, h4⟩ := ha g h2
    unfold signOf at h1
    split at h1
    · rename_i n _
      have hb (n : Nat) (hn : n < 0x10000000000000000) : (T.lit .u64 (.ofNat n)).den V = U (BitVec.ofNat 64 n) := by
        show Val.int (n : Int) = Val.int _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      cases c1 : (Nat.beq o.id O.xor.id && (Nat.beq k.id K.u64.id && Nat.beq n 0x8000000000000000)) <;> rw [c1] at h1
      · cases c2 : (Nat.beq o.id O.and.id && (Nat.beq k.id K.u64.id && Nat.beq n 0x7fffffffffffffff)) <;> rw [c2] at h1 <;> cases h1
        simp only [Bool.and_eq_true] at c2
        cases O.id_inj c2.1
        cases K.id_inj c2.2.1
        cases Nat.eq_of_beq_eq_true c2.2.2
        refine ⟨x &&& 0x7fffffffffffffff#64, ?_, ?_⟩
        · exact (foldEq_ok _).symm.trans (and_ok (V := V) (D := .nil) defs_nil (w := .x) h3 (hb _ (by decide)))
        · rw [f1_d hD h4 rfl rfl, hO.abs]
      · cases h1
        simp only [Bool.and_eq_true] at c1
        cases O.id_inj c1.1
        cases K.id_inj c1.2.1
        cases Nat.eq_of_beq_eq_true c1.2.2
        refine ⟨x ^^^ 0x8000000000000000#64, ?_, ?_⟩
        · exact (foldEq_ok _).symm.trans (xor_ok (V := V) (D := .nil) defs_nil (w := .x) h3 (hb _ (by decide)))
        · rw [f1_d hD h4 rfl rfl, hO.neg]
    · cases h1
  | sel c a b _ ha hb =>
    intro f h
    have both {x y : T} (h1 : ∃ v : BitVec 64, a.den V = U v ∧ x.den V = F64 v) (h2 : ∃ v : BitVec 64, b.den V = U v ∧ y.den V = F64 v) :
        ∃ v : BitVec 64, (T.sel c a b).den V = U v ∧ (fold D (.sel c x y)).den V = F64 v := by
      obtain ⟨v, h3, h4⟩ := h1
      obtain ⟨u, h5, h6⟩ := h2
      rw [fold_ok hD]
      show ∃ z : BitVec 64, (if (c.den V).isTrue then a.den V else b.den V) = U z ∧ (if (c.den V).isTrue then x.den V else y.den V) = F64 z
      cases (c.den V).isTrue
      · exact ⟨u, h5, h6⟩
      · exact ⟨v, h3, h4⟩
    unfold asF at h
    split at h
    · rename_i x y h1 h2
      cases h
      exact both (ha _ h1) (hb _ h2)
    · rename_i x h1 h2
      obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact both (ha _ h1) (litF_ok h3)
    · rename_i y h1 h2
      obtain ⟨x, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact both (litF_ok h3) (hb _ h2)
    · cases h
  | _ => exact fun f h => by cases h

theorem argF_ok {T' : Types} (hO : FloatsOk T' V.F) {t : T} {x : BitVec 64} (ht : t.den V = U x) : (argF D t).den V = F64 x := by
  unfold argF
  split
  · rename_i f h
    obtain ⟨y, h1, h2⟩ := asF_ok hD hO t f h
    rw [h2, U_inj64 (h1.symm.trans ht)]
  · split
    · rename_i f h
      obtain ⟨y, h1, h2⟩ := litF_ok (V := V) h
      rw [h2, U_inj64 (h1.symm.trans ht)]
    · rw [fold_ok hD]
      show F64 (BitVec.ofInt 64 (t.den V).toInt) = _
      rw [ht, U_int]

omit hD in
theorem infT_ok {T' : Types} (hO : FloatsOk T' V.F) (t : T) : (infT t).den V = t.den V := by
  have key (a r : Nat) (h : A64Run.fdiv64 (BitVec.ofNat 64 a) 0#64 = BitVec.ofNat 64 r) (hq : quiet64 (BitVec.ofNat 64 r) = false) (hr : r < 0x10000000000000000)
      (ha : a < 0x10000000000000000) (c : T) : (T.flit r).den V = (T.fop .div (.flit a) (.flit 0) c).den V := by
    have h1 := hO.div (BitVec.ofNat 64 a) 0#64
    rw [h] at h1
    have h2 : BitVec.ofNat 64 r = iD2 V.F .div (BitVec.ofNat 64 a) 0#64 := h1.resolve_right fun h => by rw [hq] at h; cases h.1
    refine (F64_ofNat hr).trans ?_
    rw [h2]
    have h3 := f2_d (V := V) (D := .nil) defs_nil (i := .div) (a := .flit a) (b := .flit 0) (F64_ofNat ha) (F64_ofNat (n := 0) (by decide)) rfl rfl
    exact h3.symm
  unfold infT
  split
  · rename_i a b c
    cases h1 : Nat.beq b 0
    · rfl
    cases Nat.eq_of_beq_eq_true h1
    cases h2 : Nat.beq a 0x3ff0000000000000
    · cases h3 : Nat.beq a 0xbff0000000000000
      · rfl
      cases Nat.eq_of_beq_eq_true h3
      exact key _ _ (by decide +kernel) (by decide) (by decide) (by decide) c
    · cases Nat.eq_of_beq_eq_true h2
      exact key _ _ (by decide +kernel) (by decide) (by decide) (by decide) c
  · rfl

omit hD in
theorem rawT_ok (t : T) (h : isF t = true) : (rawT t).den V = (T.raw t).den V := by
  unfold rawT
  split
  · rename_i n
    have hn := Nat.blt_eq.mp h
    show Val.int (n : Int) = U (unF ((T.flit n).den V))
    rw [show (T.flit n).den V = F64 (BitVec.ofNat 64 n) from F64_ofNat hn, unF_F64]
    show _ = Val.int _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · rfl

theorem cmpE_ok {a b : T} {x y : BitVec 64} (ha : a.den V = F64 x) (hb : b.den V = F64 y) : (cmpE D a b).den V = U (irCmp V.F x y) := by
  unfold cmpE irCmp
  have l0 : (lit .u32 0).den V = U 0#32 := (lit_den .u32 0).trans rfl
  have l1 : (lit .u32 1).den V = U 1#32 := (lit_den .u32 1).trans rfl
  have l2 : (lit .u32 2).den V = U 2#32 := (lit_den .u32 2).trans rfl
  have l3 : (lit .u32 3).den V = U 3#32 := (lit_den .u32 3).trans rfl
  refine (sel_ok hD (f2_b hD ha hb rfl rfl) l0 (sel_ok hD (f2_b hD ha hb rfl rfl) l1 (sel_ok hD (f2_b hD ha hb rfl rfl) l2 l3))).trans ?_
  cases iB V.F .lt x y <;> cases iB V.F .eq x y <;> cases iB V.F .gt x y <;> rfl

end

theorem nat_int (r : Ir.Raw) (n : Nat) (w : Nat) : BitVec.ofInt w (r.nat 0 n : Int) = BitVec.ofNat w (r.nat 0 n) := by
  rw [BitVec.ofInt_natCast]

theorem read_sx (r : Ir.Raw) : readK (.int true .w64) r = I (dOut r) := by
  show Val.int ((IT.mk true Width.x.bits).wrap (r.nat 0 8 : Int)) = _
  rw [wrapS, nat_int]; rfl

theorem read_ux (r : Ir.Raw) : readK (.int false .w64) r = U (dOut r) := by
  show Val.int ((IT.mk false Width.x.bits).wrap (r.nat 0 8 : Int)) = _
  rw [wrapU, nat_int]; rfl

theorem read_sw (r : Ir.Raw) : readK (.int true .w32) r = I (wOut r) := by
  show Val.int ((IT.mk true Width.w.bits).wrap (r.nat 0 4 : Int)) = _
  rw [wrapS, nat_int]; rfl

theorem read_uw (r : Ir.Raw) : readK (.int false .w32) r = U (wOut r) := by
  show Val.int ((IT.mk false Width.w.bits).wrap (r.nat 0 4 : Int)) = _
  rw [wrapU, nat_int]; rfl

def encV : A64Run.Val → Val
  | .w v => U v
  | .x v => U v

theorem encV_mk (w : Width) (v : BitVec w.bits) : encV (A64Run.Val.mk w v) = U v := by cases w <;> rfl

theorem encV_64 (v : A64Run.Val) : encV v = U v.at64 := by
  cases v with
  | w v =>
    show Val.int (v.toNat : Int) = Val.int ((v.setWidth 64).toNat : Int)
    have := v.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  | x v => rfl

def encC : Cls → A64Run.Val → Val
  | .bits, v => encV v
  | .dbl, v => F64 v.at64

theorem encC_mk {q : Cls} {w : Width} {v : BitVec w.bits} (h : q = .dbl → w = .x) : encC q (A64Run.Val.mk w v) = outC q w v := by
  cases q with
  | bits => cases w <;> rfl
  | dbl => cases h rfl; rfl

def encL (qs : List Cls) (as : List A64Run.Val) : List Val := List.zipWith encC qs as

section
variable {V : VE} {D : Defs} (hD : DefsOk V D)
include hD

theorem toC_ok {T' : Types} {fl : Bool} (hO : fl = true → FloatsOk T' V.F) {q : Cls} (hq : fl = false → q = .bits) {t : T} {v : A64Run.Val}
    (ht : t.den V = encV v) : (toC fl D q t).den V = encC q v := by
  cases fl with
  | false => cases hq rfl; exact ht
  | true =>
    cases q with
    | bits => exact ht
    | dbl => exact argF_ok hD (hO rfl) (ht.trans (encV_64 v))

theorem fopE_ok {T' : Types} (hO : FloatsOk T' V.F) {w : Width} {g : Nat} {ts : List (Width × T)} {vs : List A64Run.Val} {q : Cls} {t : T}
    (h1 : ts.map (fun a => a.2.den V) = vs.map encV) (h2 : ts.map (·.1) = vs.map A64Run.Val.wd) (h : fopE D w (g - fbase) ts = some (q, t)) :
    t.den V = outC q w (irFop V.F w g vs) := by
  rw [irFop_eq]
  generalize g - fbase = g at h ⊢
  have one {a : Width × T} (e : ts = [a]) : ∃ v, vs = [v] ∧ a.2.den V = U v.at64 ∧ a.1 = v.wd ∧ a.2.den V = encV v := by
    subst e
    match vs, h1, h2 with
    | [], h1, _ => cases h1
    | _ :: u :: vs, h1, _ => exact nomatch (show ([] : List Val) = encV u :: vs.map encV from (List.cons.inj h1).2)
    | [v], h1, h2 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
      exact ⟨v, rfl, h1.trans (encV_64 v), h2, h1⟩
  have two {a b : Width × T} (e : ts = [a, b]) : ∃ v u, vs = [v, u] ∧ a.2.den V = U v.at64 ∧ b.2.den V = U u.at64 := by
    subst e
    match vs, h1, h2 with
    | [], h1, _ => cases h1
    | [_], h1, _ => exact nomatch (show _ :: _ = ([] : List Val) from (List.cons.inj h1).2)
    | _ :: _ :: u :: vs, h1, _ => exact nomatch (show ([] : List Val) = encV u :: vs.map encV from (List.cons.inj (List.cons.inj h1).2).2)
    | [v, u], h1, h2 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
      exact ⟨v, u, rfl, h1.1.trans (encV_64 v), h1.2.trans (encV_64 u)⟩
  have three {a b c : Width × T} (e : ts = [a, b, c]) :
      ∃ v u z, vs = [v, u, z] ∧ a.2.den V = U v.at64 ∧ b.2.den V = U u.at64 ∧ c.2.den V = U z.at64 := by
    subst e
    match vs, h1, h2 with
    | [], h1, _ => cases h1
    | [_], h1, _ => exact nomatch (show _ :: _ = ([] : List Val) from (List.cons.inj h1).2)
    | [_, _], h1, _ => exact nomatch (show _ :: _ = ([] : List Val) from (List.cons.inj (List.cons.inj h1).2).2)
    | _ :: _ :: _ :: u :: vs, h1, _ =>
      exact nomatch (show ([] : List Val) = encV u :: vs.map encV from (List.cons.inj (List.cons.inj (List.cons.inj h1).2).2).2)
    | [v, u, z], h1, h2 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
      exact ⟨v, u, z, rfl, h1.1.trans (encV_64 v), h1.2.1.trans (encV_64 u), h1.2.2.trans (encV_64 z)⟩
  have arg {a : T} {x : BitVec 64} (ha : a.den V = U x) := argF_ok hD hO ha
  have small {a : Width × T} {r : Cls × T} (hw : onW a r = some (q, t)) : a.1 = .w ∧ r = (q, t) := by
    unfold onW at hw
    split at hw
    · rename_i e; exact ⟨e, Option.some.inj hw⟩
    · cases hw
  have wide {v : A64Run.Val} (e : v.wd = .w) : ∃ x, v = .w x := by
    cases v with
    | w x => exact ⟨x, rfl⟩
    | x x => cases e
  unfold fopE at h
  split at h
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h; exact f2_d hD (arg ha) (arg hb) rfl rfl
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h; exact f2_d hD (arg ha) (arg hb) rfl rfl
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h; exact f2_d hD (arg ha) (arg hb) rfl rfl
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h; exact f2_d hD (arg ha) (arg hb) rfl rfl
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h; exact f1_d hD (f2_d hD (arg ha) (arg hb) rfl rfl) rfl rfl
  · obtain ⟨v, u, z, rfl, ha, hb, hc⟩ := three rfl
    cases h
    rw [f3_ok hD _ _ _ _ rfl, out_f64 rfl, arg ha, arg hb, arg hc]
    rfl
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    obtain ⟨h3, h4⟩ := small h
    cases h4
    obtain ⟨x, rfl⟩ := wide (hw.symm.trans h3)
    rw [f1_ok hD _ _ rfl, out_f64 rfl, signed_ok hD (w := .w) he]
    rfl
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    obtain ⟨h3, h4⟩ := small h
    cases h4
    obtain ⟨x, rfl⟩ := wide (hw.symm.trans h3)
    rw [f1_ok hD _ _ rfl, out_f64 rfl, he]
    rfl
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    rw [f1_ok hD _ _ rfl, out_f64 rfl, signed_ok hD (w := .x) ha]
    rfl
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    rw [f1_ok hD _ _ rfl, out_f64 rfl, ha]
    rfl
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    refine unsigned_ok hD (w := .x) ?_
    rw [f1_ok hD _ _ rfl, arg ha]
    exact read_sx _
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    rw [f1_ok hD _ _ rfl, arg ha]
    exact read_ux _
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    refine unsigned_ok hD (w := .w) ?_
    rw [f1_ok hD _ _ rfl, arg ha]
    exact read_sw _
  · obtain ⟨v, rfl, ha, hw, he⟩ := one rfl
    cases h
    rw [f1_ok hD _ _ rfl, arg ha]
    exact read_uw _
  · obtain ⟨v, u, rfl, ha, hb⟩ := two rfl
    cases h
    exact cmpE_ok hD (arg ha) (arg hb)
  · cases h

end

end A64Stave

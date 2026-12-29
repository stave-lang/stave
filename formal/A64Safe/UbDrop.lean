import A64Safe.UbFit

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace A64Safe.Ub

open A64 A64Run
open Arm64 (FpPrec fpToIntTrunc fpCompare)

def withR (s : State) (d : Reg) (v : BitVec 64) : State := { s with gprs := fun i => if i.val = d.toNat then v else s.gprs i }

def convDst (w : BitVec 32) : Option Reg :=
  match decodeFp w with
  | some (.fcvtzs _ _ d _) => some d
  | some (.fcvtzu _ _ d _) => some d
  | _ => none

def Unread (t : State) : Prop :=
  ∃ w d u k z, t.readU32 t.pc = some w ∧ convDst w = some d ∧ next1 t = some u ∧
    ((∀ v, runN k (withR u d v) = some z) ∨ (8 ≤ d.toNat ∧ d.toNat < 18 ∧ z.pc = gpr t 30 ∧ ∀ v, runN k (withR u d v) = some (withR z d v)))

inductive Rl where
  | nan | lt | eq | gt
  deriving DecidableEq, Repr

def Rl.flags : Rl → Nzcv
  | .nan => ⟨false, false, true, true⟩
  | .lt => ⟨true, false, false, false⟩
  | .eq => ⟨false, true, true, false⟩
  | .gt => ⟨false, false, true, false⟩

def rel (p : FpPrec) (x : BitVec 64) (k : Int) : Rl := if nanF p x then .nan else if ordF p x < k then .lt else if ordF p x = k then .eq else .gt

def lowK (k : Int) : Rl → Int
  | .eq => k
  | .gt => k + 1
  | _ => lowest

def highK (k : Int) : Rl → Int
  | .eq => k
  | .lt => k - 1
  | _ => -lowest

theorem rel_nan (p : FpPrec) (x : BitVec 64) (k : Int) : (rel p x k == .nan) = nanF p x := by
  unfold rel
  cases nanF p x with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · split <;> rfl

theorem rel_ok (p : FpPrec) (x : BitVec 64) (k : Int) : lowK k (rel p x k) ≤ ordF p x ∧ ordF p x ≤ highK k (rel p x k) := by
  have := ord_range p x
  unfold rel
  split
  · exact this
  · split
    · exact ⟨this.1, by show _ ≤ k - 1; omega⟩
    · split
      · exact ⟨by show k ≤ _; omega, by show _ ≤ k; omega⟩
      · exact ⟨by show k + 1 ≤ _; omega, this.2⟩

def flagsF (p : FpPrec) (sig : Bool) (a b : BitVec 64) : Nzcv := let f := (fpCompare p sig a b false).1; ⟨f.n, f.z, f.c, f.v⟩

theorem four_rel {p : FpPrec} {a : BitVec 64} {k : Int} {n z c v : Bool} (h : Cmp4 p a k n z c v) : (⟨n, z, c, v⟩ : Nzcv) = (rel p a k).flags := by
  unfold rel
  rcases h with ⟨c0, c1, c2, c3, c4⟩ | ⟨c0, c1, c2, c3, c4⟩
  · rw [c0, c1, c2, c3, c4]
    rfl
  · rw [c0, c1, c2, c3, c4]
    simp only [Bool.false_eq_true, ite_false]
    rcases Int.lt_trichotomy (ordF p a) k with l | l | l
    · rw [decide_eq_true l, decide_eq_false (by omega), decide_eq_false (by omega), ite_eq_left l]
      rfl
    · rw [decide_eq_false (by omega), decide_eq_true l, decide_eq_true (by omega), ite_eq_right (by omega), ite_eq_left l]
      rfl
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl

theorem flags_rel (p : FpPrec) (sig : Bool) (a b : BitVec 64) (hb : nanF p b = false) : flagsF p sig a b = (rel p a (ordF p b)).flags := four_rel (cmp_flags p sig a b hb)

def goTo (s : State) (f : Nzcv) : State := { s with nzcv := f, pc := s.pc + 4#64 }

def fpw (c : Cfg) (j : Nat) : Option Arm64.SimdFpInst :=
  match c.code[j]? with
  | some (.word w) => if (decode w).isNone && (decodeDM w).isNone && (decodeV w).isNone then decodeFp w else none
  | _ => none

def intw (c : Cfg) (j : Nat) : Option Instr :=
  match c.code[j]? with
  | some (.word w) => decode w
  | _ => none

def bits4 (b : BitVec 4) : Nzcv := let f := Arm64.Nzcv.fromBitVec4 b; ⟨f.n, f.z, f.c, f.v⟩

theorem fp_at {c : Cfg} {W : World} (h : Starts c W) {j : Nat} {i : Arm64.SimdFpInst} (hj : fpw c j = some i) {s : State} (hm : ∀ a b, W.img a = some b → s.mem a = some b) (hp : s.pc = pcOf W.base j) : next1 s = execFp s i := by
  unfold fpw at hj
  split at hj
  · next w hw =>
    split at hj
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have hr : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded (h.placed _ _ hw) hm
      rw [next1_none (by rw [hp]; exact pc_aligned h.align _) hr h1 (by simp [hj])]
      unfold execX
      rw [h2, h3, hj]
    · cases hj
  · cases hj

theorem int_at {c : Cfg} {W : World} (h : Starts c W) {j : Nat} {i : Instr} (hj : intw c j = some i) {s u : State} (hm : ∀ a b, W.img a = some b → s.mem a = some b) (hp : s.pc = pcOf W.base j) (he : ∀ w, execInstr s w i = .next u) : next1 s = some u := by
  unfold intw at hj
  split at hj
  · next w hw =>
    have hr : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded (h.placed _ _ hw) hm
    unfold next1
    rw [next1_word (by rw [hp]; exact pc_aligned h.align _) hr hj, he]
  · cases hj

theorem run_cmp {s : State} {p : FpPrec} {n m : Reg} {z sig : Bool} : execFp s (.fcmp p n m z sig) = some (goTo s (flagsF p sig (rdF s p n) (if z then p.posZero else rdF s p m))) := by
  have hz := fz_all s p
  have e : Arm64.execSimdFp (.fcmp p n m z sig) (toArch s) = .ok { { Arm64.setNzcv (toArch s) (fpCompare p sig (rdF s p n) (if z then p.posZero else rdF s p m) false).1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr (fpCompare p sig (rdF s p n) (if z then p.posZero else rdF s p m) false).2 } with pc := (toArch s).pc + 4#64 } := by
    simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, hz]
    rfl
  rw [exec_of e]
  rfl

theorem run_ccmp {s : State} {p : FpPrec} {n m : Reg} {nz : BitVec 4} {cc : Arm64.Cond} {sig : Bool} : execFp s (.fccmp p n m nz cc sig) = some (goTo s (if holdsA cc s.nzcv then flagsF p sig (rdF s p n) (rdF s p m) else bits4 nz)) := by
  have hz := fz_all s p
  have hh : Arm64.Cond.conditionHolds cc (Arm64.getNzcv (toArch s)) = holdsA cc s.nzcv := rfl
  cases hc : holdsA cc s.nzcv with
  | true =>
    have e : Arm64.execSimdFp (.fccmp p n m nz cc sig) (toArch s) = .ok { { Arm64.setNzcv (toArch s) (fpCompare p sig (rdF s p n) (rdF s p m) false).1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr (fpCompare p sig (rdF s p n) (rdF s p m) false).2 } with pc := (toArch s).pc + 4#64 } := by
      simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, hz, hh, hc, ite_true]
      rfl
    rw [exec_of e]
    rfl
  | false =>
    have e : Arm64.execSimdFp (.fccmp p n m nz cc sig) (toArch s) = .ok { Arm64.setNzcv (toArch s) (Arm64.Nzcv.fromBitVec4 nz) with pc := (toArch s).pc + 4#64 } := by
      simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, hz, hh, hc]
    rw [exec_of e]
    rfl

def finalF (r1 r2 : Rl) : Option (Arm64.Cond × BitVec 4) → Nzcv
  | none => r1.flags
  | some (cc, nz) => if holdsA cc r1.flags then r2.flags else bits4 nz

def okPair (p : FpPrec) (n : Nat) (sg : Bool) (o : Int × Int) (k1 k2 : Int) (e : Option (Arm64.Cond × BitVec 4)) (cc : Cond) (pick : Bool) (r1 r2 : Rl) : Bool :=
  ((r1 == .nan) != (r2 == .nan)) || (e.isNone && r1 != r2) || (Nzcv.condHolds cc (finalF r1 r2 e) != pick) ||
    (r1 != .nan && (let l := max o.1 (max (lowK k1 r1) (lowK k2 r2)); let h := min o.2 (min (highK k1 r1) (highK k2 r2)); decide (h < l) || fitsF p n sg l h))

def allR : List Rl := [.nan, .lt, .eq, .gt]

theorem all_r (r : Rl) : r ∈ allR := by cases r <;> decide

def valK (a : FA) (p : FpPrec) (m : Reg) (z : Bool) : Option Int :=
  match (if z then some 0#64 else valF a p m) with
  | some k => if nanF p k then none else some (ordF p k)
  | none => none

def selChk (c : Cfg) (j : Nat) (d : Reg) (p : FpPrec) (n : Nat) (sg : Bool) (o : Int × Int) (k1 k2 : Int) (e : Option (Arm64.Cond × BitVec 4)) : Bool :=
  match intw c j with
  | some (.condSel _ _ rd n' m' cc) =>
    (d == rd || (decide (8 ≤ d.toNat ∧ d.toNat < 18 ∧ rd.toNat ≠ 30) && intw c (j + 1) == some (.ret 30#5))) && ((n' == d) != (m' == d)) && allR.all fun r1 => allR.all fun r2 => okPair p n sg o k1 k2 e cc (n' == d) r1 r2
  | _ => false

def tailChk (c : Cfg) (j : Nat) (a : FA) (p : FpPrec) (x : Reg) (n : Nat) (sg : Bool) (d : Reg) (k1 : Int) : Bool :=
  match fpw c j with
  | some (.fccmp q y m nz cc _) => q == p && y == x && (match valK a p m false with
    | none => false
    | some k2 => selChk c (j + 1) d p n sg (oldR a x p) k1 k2 (some (cc, nz)))
  | _ => selChk c j d p n sg (oldR a x p) k1 k1 none

def dropChk (c : Cfg) (i : Nat) (a : FA) (p : FpPrec) (x : Reg) (n : Nat) (sg : Bool) (d : Reg) : Bool :=
  match fpw c (i + 1) with
  | some (.fcmp q y m z _) => q == p && y == x && (match valK a p m z with
    | none => false
    | some k1 => tailChk c (i + 2) a p x n sg d k1)
  | _ => match a.cmp with
    | some (y, q, k1) => q == p && y == x && tailChk c (i + 1) a p x n sg d k1
    | none => false

def selVal (op : CondSelOp) (wd : Width) (n m : Reg) (cc : Cond) (s : State) : BitVec 64 :=
  if Nzcv.condHolds cc s.nzcv then s.readGpr n wd else
    match op with
    | .csel => s.readGpr m wd
    | .csinc => State.maskWidth wd (s.readGpr m wd + 1#64)
    | .csinv => State.maskWidth wd (~~~(s.readGpr m wd))
    | .csneg => State.maskWidth wd (0#64 - s.readGpr m wd)

theorem same_regs {s : State} {f g : Fin 31 → BitVec 64} (h : ∀ i, f i = g i) : ({ s with gprs := f } : State) = { s with gprs := g } := by rw [funext h]

theorem read_with {s : State} {d r : Reg} (h : r ≠ d) (v : BitVec 64) (wd : Width) : (withR s d v).readGpr r wd = s.readGpr r wd := by
  have : r.toNat ≠ d.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  unfold State.readGpr
  split
  · show State.maskWidth wd (if r.toNat = d.toNat then v else _) = _
    rw [ite_eq_right this]
  · rfl

theorem write_over (s : State) (d : Reg) (v : BitVec 64) (wd : Width) (y : BitVec 64) : (withR s d v).writeGpr d wd y = s.writeGpr d wd y := by
  unfold State.writeGpr
  split
  · refine same_regs (s := s) fun i => ?_
    show (if i.val = d.toNat then _ else if i.val = d.toNat then v else s.gprs i) = _
    split <;> rfl
  · next hd =>
    refine same_regs (s := s) (g := s.gprs) fun i => ?_
    rw [ite_eq_right (by have := i.isLt; omega)]

theorem write_with {s : State} {d r : Reg} (h : r ≠ d) (v : BitVec 64) (wd : Width) (y : BitVec 64) : (withR s d v).writeGpr r wd y = withR (s.writeGpr r wd y) d v := by
  have hr : r.toNat ≠ d.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
  unfold State.writeGpr
  split
  · refine same_regs (s := s) fun i => ?_
    show (if i.val = r.toNat then _ else if i.val = d.toNat then v else s.gprs i) = if i.val = d.toNat then v else if i.val = r.toNat then _ else s.gprs i
    by_cases h1 : i.val = r.toNat
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rfl

theorem write_mem (s : State) (r : Reg) (wd : Width) (y : BitVec 64) : (s.writeGpr r wd y).mem = s.mem ∧ (s.writeGpr r wd y).pc = s.pc := by
  unfold State.writeGpr
  split <;> exact ⟨rfl, rfl⟩

theorem pick_ok {p : FpPrec} {x : BitVec 64} {n : Nat} {sg : Bool} {o : Int × Int} {k1 k2 : Int} {e : Option (Arm64.Cond × BitVec 4)} {cc : Cond} {pick : Bool} (hc : okPair p n sg o k1 k2 e cc pick (rel p x k1) (rel p x k2) = true)
    (ho : o.1 ≤ ordF p x ∧ ordF p x ≤ o.2) (he : e = none → k1 = k2) (hm : (fpToIntTrunc p x n sg false).2.ioc = true) : Nzcv.condHolds cc (finalF (rel p x k1) (rel p x k2) e) ≠ pick := by
  unfold okPair at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, rel_nan, rel_nan] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · simp at hc
  · rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    rw [he hc.1] at hc
    simp at hc
  · simpa using hc
  · rw [Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    have hn : nanF p x = false := by
      rw [← rel_nan p x k1]
      simpa [bne] using h1
    have r1 := rel_ok p x k1
    have r2 := rel_ok p x k2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · exfalso; omega
    · rw [trunc_ok hn (by omega) (by omega) h2] at hm
      cases hm

theorem sel_ok {c : Cfg} {W : World} (h : Starts c W) {j : Nat} {d : Reg} {p : FpPrec} {n : Nat} {sg : Bool} {o : Int × Int} {k1 k2 : Int} {e : Option (Arm64.Cond × BitVec 4)} (hc : selChk c j d p n sg o k1 k2 e = true)
    {x : BitVec 64} (ho : o.1 ≤ ordF p x ∧ ordF p x ≤ o.2) (he : e = none → k1 = k2) (hm : (fpToIntTrunc p x n sg false).2.ioc = true) {q : State} (hq : ∀ a b, W.img a = some b → q.mem a = some b) (hp : q.pc = pcOf W.base j)
    (hf : q.nzcv = finalF (rel p x k1) (rel p x k2) e) : ∃ k z, (∀ v, runN k (withR q d v) = some z) ∨ (8 ≤ d.toNat ∧ d.toNat < 18 ∧ z.pc = gpr q 30 ∧ ∀ v, runN k (withR q d v) = some (withR z d v)) := by
  unfold selChk at hc
  split at hc
  · next op wd rd n' m' cc hi =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h4 := pick_ok (List.all_eq_true.mp (List.all_eq_true.mp h3 _ (all_r (rel p x k1))) _ (all_r (rel p x k2))) ho he hm
    rw [← hf] at h4
    have hs (v : BitVec 64) : selVal op wd n' m' cc (withR q d v) = selVal op wd n' m' cc q := by
      unfold selVal
      show (if Nzcv.condHolds cc q.nzcv then _ else _) = _
      cases hh : Nzcv.condHolds cc q.nzcv with
      | true =>
        rw [hh] at h4
        simp only [ite_true]
        exact read_with (by simpa using h4) v wd
      | false =>
        rw [hh] at h4
        have : (n' == d) = true := by
          cases hb : (n' == d) with
          | true => rfl
          | false => exact absurd hb.symm h4
        rw [this] at h2
        simp only [Bool.false_eq_true, ite_false]
        rw [read_with (by simpa using h2) v wd]
    have run (v : BitVec 64) : next1 (withR q d v) = some (advance ((withR q d v).writeGpr rd wd (selVal op wd n' m' cc q))) := by
      refine int_at h hi hq hp fun w => ?_
      rw [← hs v]
      cases op <;> rfl
    by_cases hd : d = rd
    · subst hd
      refine ⟨1, advance (q.writeGpr d wd (selVal op wd n' m' cc q)), Or.inl fun v => ?_⟩
      show (next1 _).bind _ = _
      rw [run, write_over]
      rfl
    · rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with h1 | ⟨⟨d1, d2, d3⟩, h1⟩
      · exact absurd (by simpa using h1) hd
      · have hj : intw c (j + 1) = some (.ret 30#5) := by simpa using h1
        have h30 : (30#5 : Reg) ≠ d := fun e => by rw [← e] at d2; exact absurd d2 (by decide)
        have hpc : (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))).pc = pcOf W.base (j + 1) := by
          show (q.writeGpr rd wd (selVal op wd n' m' cc q)).pc + 4#64 = _
          rw [(write_mem ..).2, hp, pc_next]
        refine ⟨2, (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))).setPc ((advance (q.writeGpr rd wd (selVal op wd n' m' cc q))).readGpr 30#5 .x), Or.inr ⟨d1, d2, ?_, fun v => ?_⟩⟩
        · show (q.writeGpr rd wd (selVal op wd n' m' cc q)).gprs ⟨30, by decide⟩ = q.gprs ⟨30, by decide⟩
          unfold State.writeGpr
          split
          · show (if 30 = rd.toNat then _ else _) = _
            rw [ite_eq_right (by omega)]
          · rfl
        · show (next1 _).bind _ = _
          rw [run, write_with (fun e => hd e.symm)]
          show (next1 (withR (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))) d v)).bind _ = _
          rw [int_at h hj (s := withR (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))) d v) (u := (withR (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))) d v).setPc ((withR (advance (q.writeGpr rd wd (selVal op wd n' m' cc q))) d v).readGpr 30#5 .x))
            (fun a b k => by show (q.writeGpr rd wd (selVal op wd n' m' cc q)).mem a = _; rw [(write_mem ..).1]; exact hq a b k) hpc (fun _ => rfl), read_with h30]
          rfl
  · cases hc

theorem valk_ok {a : FA} {s : State} (h : FitOk a s) {p : FpPrec} {m : Reg} {z : Bool} {k : Int} (hk : valK a p m z = some k) : nanF p (if z then p.posZero else rdF s p m) = false ∧ ordF p (if z then p.posZero else rdF s p m) = k := by
  unfold valK at hk
  split at hk
  · next v hv =>
    have e : (if z then p.posZero else rdF s p m) = v := by
      cases z with
      | true =>
        cases hv
        cases p <;> rfl
      | false => exact val_f h hv
    rw [e]
    split at hk
    · cases hk
    · next hn => exact ⟨by simpa using hn, Option.some.inj hk⟩
  · cases hk

theorem old_ok {a : FA} {s : State} (h : FitOk a s) (r : Reg) (p : FpPrec) : (oldR a r p).1 ≤ ordF p (rdF s p r) ∧ ordF p (rdF s p r) ≤ (oldR a r p).2 := by
  unfold oldR
  split
  · next l k hf =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact (h.rng _ _ _ _ h1).2
  · exact ord_range p _

theorem tail_ok {c : Cfg} {W : World} (h : Starts c W) {j : Nat} {a : FA} {p : FpPrec} {x d : Reg} {n : Nat} {sg : Bool} {k1 : Int} (hc : tailChk c j a p x n sg d k1 = true) {t q : State} (hf : FitOk a t) (hv : ∀ p r, rdF q p r = rdF t p r)
    (hq : ∀ a b, W.img a = some b → q.mem a = some b) (hp : q.pc = pcOf W.base j) (hn : q.nzcv = (rel p (rdF t p x) k1).flags) (hm : (fpToIntTrunc p (rdF t p x) n sg false).2.ioc = true) :
    ∃ k z, (∀ v, runN k (withR q d v) = some z) ∨ (8 ≤ d.toNat ∧ d.toNat < 18 ∧ z.pc = gpr q 30 ∧ ∀ v, runN k (withR q d v) = some (withR z d v)) := by
  unfold tailChk at hc
  split at hc
  · next q2 y2 m2 nz cc sig2 h2 =>
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
    split at hc
    · cases hc
    · next k2 hk2 =>
      obtain ⟨n2, o2⟩ := valk_ok hf hk2
      simp only [Bool.false_eq_true, ite_false] at n2 o2
      have s2 (v : BitVec 64) : next1 (withR q d v) = some (withR (goTo q (finalF (rel q2 (rdF t q2 y2) k1) (rel q2 (rdF t q2 y2) k2) (some (cc, nz)))) d v) := by
        rw [fp_at h h2 (s := withR q d v) hq hp, run_ccmp]
        show some (withR (goTo q (if holdsA cc q.nzcv then flagsF q2 sig2 (rdF q q2 y2) (rdF q q2 m2) else bits4 nz)) d v) = _
        rw [hv, hv, flags_rel q2 sig2 _ _ n2, o2, hn]
        rfl
      obtain ⟨k, z', hz⟩ := sel_ok h hc (old_ok hf y2 q2) nofun hm (q := goTo q (finalF (rel q2 (rdF t q2 y2) k1) (rel q2 (rdF t q2 y2) k2) (some (cc, nz)))) hq (by show q.pc + 4#64 = _; rw [hp, pc_next]) rfl
      refine ⟨k + 1, z', ?_⟩
      have e (v : BitVec 64) : runN (k + 1) (withR q d v) = runN k (withR (goTo q (finalF (rel q2 (rdF t q2 y2) k1) (rel q2 (rdF t q2 y2) k2) (some (cc, nz)))) d v) := by
        show (next1 _).bind (runN k) = _
        rw [s2]
        rfl
      rcases hz with hz | ⟨z1, z2, z3, z4⟩
      · exact Or.inl fun v => (e v).trans (hz v)
      · exact Or.inr ⟨z1, z2, z3, fun v => (e v).trans (z4 v)⟩
  · exact sel_ok h hc (old_ok hf x p) (fun _ => rfl) hm hq hp hn

theorem drop_ok {c : Cfg} {W : World} (h : Starts c W) {i : Nat} {a : FA} {p : FpPrec} {x d : Reg} {n : Nat} {sg : Bool} (hc : dropChk c i a p x n sg d = true) {t u : State} (hf : FitOk a t) (hp : t.pc = pcOf W.base i)
    (hi : ∀ a b, W.img a = some b → t.mem a = some b) (hm : (fpToIntTrunc p (rdF t p x) n sg false).2.ioc = true) {b : Bool} (ho : Only (.gpr d b) t u) :
    ∃ k z, (∀ v, runN k (withR u d v) = some z) ∨ (8 ≤ d.toNat ∧ d.toNat < 18 ∧ z.pc = gpr t 30 ∧ ∀ v, runN k (withR u d v) = some (withR z d v)) := by
  have hv (p : FpPrec) (r : Reg) : rdF u p r = rdF t p r := rd_same (ho.vregs ⟨r.toNat, r.isLt⟩ nofun) p
  have hu : ∀ a b, W.img a = some b → u.mem a = some b := fun a b k => by rw [ho.mem]; exact hi a b k
  have h30 : d.toNat < 18 → gpr u 30 = gpr t 30 := fun hd => ho.gprs ⟨30, by decide⟩ fun b' e => by
    have := congrArg BitVec.toNat (Prod.mk.inj (Option.some.inj e)).1
    have : d.toNat = 30 := this
    omega
  have hpu : u.pc = pcOf W.base (i + 1) := by rw [ho.pc, hp, pc_next]
  unfold dropChk at hc
  split at hc
  · next q y m z sig h1 =>
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
    split at hc
    · cases hc
    · next k1 hk1 =>
      obtain ⟨n1, o1⟩ := valk_ok hf hk1
      have s1 (v : BitVec 64) : next1 (withR u d v) = some (withR (goTo u (rel q (rdF t q y) k1).flags) d v) := by
        rw [fp_at h h1 (s := withR u d v) hu hpu, run_cmp]
        show some (withR (goTo u (flagsF q sig (rdF u q y) (if z then q.posZero else rdF u q m))) d v) = _
        rw [hv, hv, flags_rel q sig _ _ n1, o1]
      obtain ⟨k, z', hz⟩ := tail_ok h hc hf (q := goTo u (rel q (rdF t q y) k1).flags) hv hu (by show u.pc + 4#64 = _; rw [hpu, pc_next]) rfl hm
      refine ⟨k + 1, z', ?_⟩
      have e (v : BitVec 64) : runN (k + 1) (withR u d v) = runN k (withR (goTo u (rel q (rdF t q y) k1).flags) d v) := by
        show (next1 _).bind (runN k) = _
        rw [s1]
        rfl
      rcases hz with hz | ⟨z1, z2, z3, z4⟩
      · exact Or.inl fun v => (e v).trans (hz v)
      · exact Or.inr ⟨z1, z2, z3.trans (h30 z2), fun v => (e v).trans (z4 v)⟩
  · split at hc
    · next y q k1 hk =>
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
      obtain ⟨k, z', hz⟩ := tail_ok h hc hf (q := u) hv hu hpu ((ho.nzcv rfl).trans (four_rel (hf.cmp _ _ _ hk))) hm
      refine ⟨k, z', ?_⟩
      rcases hz with hz | ⟨z1, z2, z3, z4⟩
      · exact Or.inl hz
      · exact Or.inr ⟨z1, z2, z3.trans (h30 z2), z4⟩
    · cases hc

def fitChkU (c : Cfg) (i : Nat) (A : St) (b : FB) : Bool :=
  fitChk c i A b || match fpw c i with
  | some (.fcvtzs z p d n) => dropChk c i b.f p n (if z then 64 else 32) true d
  | some (.fcvtzu z p d n) => dropChk c i b.f p n (if z then 64 else 32) false d
  | _ => false

theorem fpw_word {c : Cfg} {j : Nat} {i : Arm64.SimdFpInst} (h : fpw c j = some i) : ∃ w, c.code[j]? = some (.word w) ∧ decode w = none ∧ decodeDM w = none ∧ decodeV w = none ∧ decodeFp w = some i := by
  unfold fpw at h
  split at h
  · next w hw =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact ⟨w, hw, hc.1.1, hc.1.2, hc.2, h⟩
    · cases h
  · cases h

theorem floats_used {c : Cfg} {inv : List (Nat × St × FB)} {fuel : Nat} (hc : checkG c ({} : FB) inv (fitChkU c) (nextF c) leB fuel = true) {W : World} (h : Starts c W) {t : State}
    (hg : Goes c W t) : misfit t = false ∨ Unread t := by
  obtain ⟨i, A, a, l, h1, h3, h4, h5⟩ := floats_at hc h hg
  unfold fitChkU at h4
  rw [Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · exact Or.inl (fit_here h hg h1 h3 h4 h5)
  · cases hm : misfit t with
    | false => exact Or.inl rfl
    | true =>
      refine Or.inr ?_
      have im := goes_img h hg
      split at h4
      · next z p d n hf =>
        obtain ⟨w, w1, w2, w3, w4, w5⟩ := fpw_word hf
        have hr : t.readU32 t.pc = some w := by rw [h1]; exact word_loaded (h.placed _ _ w1) im
        obtain ⟨u, hu, ho⟩ := fp_only (decodeFp_sve w5) t
        unfold misfit at hm
        rw [hr] at hm
        simp only [w5, Bool.and_eq_true] at hm
        obtain ⟨k, z', hz⟩ := drop_ok h h4 h3.f h1 im hm.2 ho
        exact ⟨w, d, u, k, z', hr, by unfold convDst; rw [w5], (fp_at h hf im h1).trans hu, hz⟩
      · next z p d n hf =>
        obtain ⟨w, w1, w2, w3, w4, w5⟩ := fpw_word hf
        have hr : t.readU32 t.pc = some w := by rw [h1]; exact word_loaded (h.placed _ _ w1) im
        obtain ⟨u, hu, ho⟩ := fp_only (decodeFp_sve w5) t
        unfold misfit at hm
        rw [hr] at hm
        simp only [w5, Bool.and_eq_true] at hm
        obtain ⟨k, z', hz⟩ := drop_ok h h4 h3.f h1 im hm.2 ho
        exact ⟨w, d, u, k, z', hr, by unfold convDst; rw [w5], (fp_at h hf im h1).trans hu, hz⟩
      · cases h4

end A64Safe.Ub

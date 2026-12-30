import A64Safe.VarMem

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Var

open A64 A64Run

def off2 : Width → BitVec 64 | .w => 4#64 | .x => 8#64

def needR (A : St) (r : Reg) : Nat := if r = 31#5 then 0 else need A.k r.toNat

theorem needR_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (r : Reg) : Knows E.n (needR A r) (R r.toNat) := by
  unfold needR
  split
  · next e =>
    subst e
    exact knows_all h.zr
  · next e => exact h.kn _ (Ub.ne31 e)

def memV (D : Nat) (A : St) : Instr → Option St
  | .ldr mw rt m => (addrV A mw m).bind fun p => if aliasV rt p.2 then none else (loadV A p.1 mw).bind fun x => (A.wb p.2).map fun B => B.setR rt x
  | .str mw rt m => (addrV A mw m).bind fun p => if aliasV rt p.2 then none else (A.wb p.2).bind fun B => storeV D B p.1 mw ((rdV A rt).at A.t mw.toWidth) (needR A rt)
  | .ldp w r1 r2 m => if r1 == r2 then none else (pairV A w m).bind fun p => if aliasV r1 p.2 || aliasV r2 p.2 then none else
      (loadV A p.1 (mwOf w)).bind fun x => (loadV A (p.1.add A.t .x (num (off2 w))) (mwOf w)).bind fun y => (A.wb p.2).map fun B => (B.setR r1 x).setR r2 y
  | .stp w r1 r2 m => (pairV A w m).bind fun p => if aliasV r1 p.2 || aliasV r2 p.2 then none else (A.wb p.2).bind fun B =>
      (storeV D B p.1 (mwOf w) ((rdV A r1).at A.t w) (needR A r1)).bind fun C => storeV D C (p.1.add A.t .x (num (off2 w))) (mwOf w) ((rdV A r2).at A.t w) (needR A r2)
  | _ => none

theorem load_cut {s : State} {mw : MemWidth} {a y : BitVec 64} (h : readMem s mw a = some y) : zx mw.toWidth (of64 mw.toWidth y) = y := by
  have k := congrArg BitVec.toNat (Ub.readMem_mask h)
  have := y.isLt
  cases mw with
  | x => rfl
  | w => exact (Ub.readMem_mask h).symm
  | b =>
    apply BitVec.eq_of_toNat_eq
    simp only [maskMemWidth, BitVec.toNat_setWidth] at k
    show (zx .w (of64 .w y)).toNat = _
    rw [Ub.low32]
    omega
  | h =>
    apply BitVec.eq_of_toNat_eq
    simp only [maskMemWidth, BitVec.toNat_setWidth] at k
    show (zx .w (of64 .w y)).toNat = _
    rw [Ub.low32]
    omega

theorem wb_mem (s : State) (wb : Option (Reg × BitVec 64)) : (applyWb s wb).mem = s.mem ∧ (applyWb s wb).pc = s.pc := ⟨applyWb_mem s wb, applyWb_pc s wb⟩

theorem fair_nil {D : Nat} {s0 : State} {W : BitVec 64 → Prop} : Fair D s0 W [] := fun _ h => by cases h

theorem fair_map {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {e : BitVec 64} {n : Nat} (hf : ∀ i : Nat, i < n → Fr D E.s0 (e + BitVec.ofNat 64 i)) :
    checkMapped s e n = true := mapped_ok s _ _ (fun i hi => h.map _ (hf i hi))

theorem fair_st {D : Nat} {s0 : State} {W : BitVec 64 → Prop} {l : List Acc} (h : ∀ q, q ∈ l → q.st = true ∧ ∀ i : Nat, i < q.n → Fr D s0 (q.a + BitVec.ofNat 64 i)) : Fair D s0 W l := by
  rintro q hq a ⟨i, hi, rfl⟩
  obtain ⟨h1, h2⟩ := h q hq
  rw [h1]
  exact h2 i hi

theorem gain_mono (R : Regs) (l : List Nat) : ∀ r i, R r i → Gain R l r i := fun _ _ h => .inr h

theorem gain_mem {R : Regs} {l : List Nat} {r : Nat} (h : r ∈ l) : ∀ i, Gain R l r i := fun _ => .inl h

theorem addrV_base {A : St} {mw : MemWidth} {m : AddrMode} {v : V} {p : Reg × V} (h : addrV A mw m = some (v, some p)) : p.1 = baseOf m := by
  cases m <;> simp only [addrV, Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq, and_false, exists_const, Option.some.injEq] at h <;>
    obtain ⟨_, _, _, rfl⟩ := h <;> rfl

theorem pairV_base {A : St} {w : Width} {m : PairAddrMode} {v : V} {p : Reg × V} (h : pairV A w m = some (v, some p)) : p.1 = basePair m := by
  cases m <;> simp only [pairV, Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq, and_false, exists_const, Option.some.injEq] at h <;>
    obtain ⟨_, _, _, rfl⟩ := h <;> rfl

theorem setR_t (A : St) (r : Reg) (v : V) : (A.setR r v).t = A.t := by unfold St.setR; split <;> rfl

theorem memV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (hL : Lent E.s0) (h0 : Good D E W R A s) {j : Instr} (hb : memV D A j = some B) (raw : BitVec 32) :
    ∃ l, touchI s j = some l ∧ Fair D E.s0 W l ∧ Next D E (After R W l) (Gain R (gets j)) B s (execInstr s raw j) := by
  have h : Good D E W (Gain R (gets j)) A s := good_rr h0 (gain_mono R _)
  have hg (r : Nat) (hr : r ∈ gets j) : ∀ i, Gain R (gets j) r i := gain_mem hr
  cases j <;> try (cases hb; done)
  case ldr mw rt m =>
    simp only [memV, Option.bind_eq_some_iff] at hb
    obtain ⟨⟨v, wb⟩, h1, hb⟩ := hb
    split at hb
    · cases hb
    next ha =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨x, h2, C, h3, rfl⟩ := hb
    obtain ⟨e, wb', e1, e2, e3⟩ := addrV_ok h h1
    obtain ⟨⟨y, h4, h5⟩, h6⟩ := loadV_ok hL h h2 e2
    have g := (wb_good h e3 h3 (fun p hp => by subst hp; rw [addrV_base h1]; exact hg _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))).1
    refine ⟨[⟨false, e, mw.bytes, none⟩], by simp only [touchI, e1, effOk, Option.map_some], ?_, (applyWb s wb').writeGpr rt mw.toWidth y, ?_, ?_, ?_⟩
    · intro q hq a hqa
      cases List.mem_singleton.mp hq
      exact h6 a hqa
    · unfold execInstr
      simp only [e1, alias_ok e3, ha, Bool.false_eq_true, ite_false, h4]
    · rw [(write_rest _ _ _ _).2.2.2.2, (wb_mem _ _).2]
    · refine setR_w g ?_ (hg _ (List.mem_cons_self ..))
      rw [load_cut h4]
      exact h5
  case str mw rt m =>
    simp only [memV, Option.bind_eq_some_iff] at hb
    obtain ⟨⟨v, wb⟩, h1, hb⟩ := hb
    split at hb
    · cases hb
    next ha =>
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨C, h3, h4⟩ := hb
    obtain ⟨e, wb', e1, e2, e3⟩ := addrV_ok h h1
    have g := (wb_good h e3 h3 (fun p hp => by subst hp; rw [addrV_base h1]; exact hg _ (List.mem_singleton.mpr rfl))).1
    obtain ⟨k1, k2, _, _⟩ := storeV_ok g (needR_ok h0 rt) h4 e2 (rdV_w h mw.toWidth rt)
    refine ⟨[⟨true, e, mw.bytes, some rt.toNat⟩], by simp only [touchI, e1, effOk, Option.map_some], fair_st ?_, writeMem (applyWb s wb') mw e (s.readGpr rt mw.toWidth), ?_, ?_, k1⟩
    · intro q hq
      cases List.mem_singleton.mp hq
      exact ⟨rfl, k2⟩
    · unfold execInstr
      simp only [e1, alias_ok e3, ha, Bool.false_eq_true, ite_false, fair_map h k2, Bool.not_true]
    · rw [A64Leaf.writeMem_preserves_pc, (wb_mem _ _).2]
  case ldp w r1 r2 m =>
    simp only [memV] at hb
    split at hb
    · cases hb
    next hr =>
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨⟨v, wb⟩, h1, hb⟩ := hb
    split at hb
    · cases hb
    next ha =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨x, h2, y, h3, C, h4, rfl⟩ := hb
    obtain ⟨e, wb', e1, e2, e3⟩ := pairV_ok h h1
    have e4 := add_ok h.env e2 (num_has E (off2 w)) .x
    have e4 : (v.add A.t .x (num (off2 w))).Has E (e + off2 w) := e4
    obtain ⟨⟨u, h5, h6⟩, h7⟩ := loadV_ok hL h h2 e2
    obtain ⟨⟨u', h8, h9⟩, h10⟩ := loadV_ok hL h h3 e4
    have g := (wb_good h e3 h4 (fun p hp => by
      subst hp; rw [pairV_base h1]; exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))).1
    have hw : (mwOf w).toWidth = w := by cases w <;> rfl
    have hy : (mwOf w).bytes = bytesOf w := by cases w <;> rfl
    have ho : off2 w = BitVec.ofNat 64 (bytesOf w) := by cases w <;> rfl
    refine ⟨[⟨false, e, bytesOf w, none⟩, ⟨false, e + BitVec.ofNat 64 (bytesOf w), bytesOf w, none⟩], by simp only [touchI, e1, effOk, Option.map_some], ?_,
      ((applyWb s wb').writeGpr r1 w u).writeGpr r2 w u', ?_, ?_, ?_⟩
    · intro q hq a hqa
      rw [hy] at h7 h10
      rw [ho] at h10
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h7 a hqa
      · cases List.mem_singleton.mp hq
        exact h10 a hqa
    · unfold execInstr
      simp only [hr, e1, alias_ok e3, ha, Bool.false_eq_true, ite_false]
      cases w <;> simp only [mwOf, off2] at h5 h8 <;> simp only [h5, h8]
    · rw [(write_rest _ _ _ _).2.2.2.2, (write_rest _ _ _ _).2.2.2.2, (wb_mem _ _).2]
    · have c1 := load_cut h5
      have c2 := load_cut h8
      rw [hw] at c1 c2
      refine setR_w (setR_w g ?_ (hg _ (List.mem_cons_self ..))) ?_ (hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rw [c1]; exact h6
      · rw [c2]; exact h9
  case stp w r1 r2 m =>
    simp only [memV, Option.bind_eq_some_iff] at hb
    obtain ⟨⟨v, wb⟩, h1, hb⟩ := hb
    split at hb
    · cases hb
    next ha =>
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨C, h3, F, h4, h5⟩ := hb
    obtain ⟨e, wb', e1, e2, e3⟩ := pairV_ok h h1
    have e4 := add_ok h.env e2 (num_has E (off2 w)) .x
    have e4 : (v.add A.t .x (num (off2 w))).Has E (e + off2 w) := e4
    have g := (wb_good h e3 h3 (fun p hp => by subst hp; rw [pairV_base h1]; exact hg _ (List.mem_singleton.mpr rfl))).1
    obtain ⟨k1, k2, _, _⟩ := storeV_ok g (needR_ok h0 r1) h4 e2 (rdV_w h w r1)
    obtain ⟨k3, k4, _, _⟩ := storeV_ok k1 (needR_ok h0 r2) h5 e4 (rdV_w h w r2)
    have hy : (mwOf w).bytes = bytesOf w := by cases w <;> rfl
    have ho : off2 w = BitVec.ofNat 64 (bytesOf w) := by cases w <;> rfl
    have m1 := fair_map h k2
    have m2 := fair_map h k4
    rw [hy] at k1 k2 k3 k4
    rw [ho] at k4 k3
    refine ⟨[⟨true, e, bytesOf w, some r1.toNat⟩, ⟨true, e + BitVec.ofNat 64 (bytesOf w), bytesOf w, some r2.toNat⟩], by simp only [touchI, e1, effOk, Option.map_some], fair_st ?_,
      writeMem (writeMem (applyWb s wb') (mwOf w) e (s.readGpr r1 w)) (mwOf w) (e + BitVec.ofNat 64 (bytesOf w)) (s.readGpr r2 w), ?_, ?_, k3⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨rfl, k2⟩
      · cases List.mem_singleton.mp hq
        exact ⟨rfl, k4⟩
    · rw [← ho]
      unfold execInstr
      simp only [e1, alias_ok e3, ha, Bool.false_eq_true, ite_false]
      cases w <;> simp only [mwOf, off2] at m1 m2 <;> simp only [m1, m2] <;> rfl
    · rw [A64Leaf.writeMem_preserves_pc, A64Leaf.writeMem_preserves_pc, (wb_mem _ _).2]

theorem aluV_touch {A B : St} {j : Instr} (h : aluV A j = some B) (s : State) : touchI s j = some [] := by
  cases j <;> first | rfl | (cases h; done)

def putsV (D : Nat) (A : St) (z : Int) : Nat → Option St
  | 0 => some A
  | n + 1 => (storeV D A (.lin false 0 0 1 z) .x .junk 8).bind fun B => putsV D B (z + 8) n

theorem pl_self (E : Env) (z : Int) : (V.lin false 0 0 1 z).Has E (E.pl z) := by
  show (18446744073709551616 : Int) ∣ E.val 0 0 1 z - (E.pl z).toNat
  unfold Env.val Env.pl
  rw [BitVec.toNat_ofInt]
  omega

theorem putsV_ok {D : Nat} {E : Env} {R : Regs} (l : List (BitVec 64)) : ∀ {W : BitVec 64 → Prop} {A B : St} {s : State} {z : Int}, Good D E W R A s → putsV D A z l.length = some B →
    Good D E (Put W (fun _ => False) (E.pl z) (8 * l.length)) R B (putAll s (E.pl z) l) ∧ (∀ i : Nat, i < 8 * l.length → Fr D E.s0 (E.pl z + BitVec.ofNat 64 i)) := by
  induction l with
  | nil =>
    intro W A B s z h hb
    cases hb
    exact ⟨good_wr h fun a ha => .inr ⟨ha, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons v l ih =>
    intro W A B s z h hb
    rw [List.length_cons] at hb ⊢
    simp only [putsV, Option.bind_eq_some_iff] at hb
    obtain ⟨C, h1, h2⟩ := hb
    obtain ⟨k1, k2, _, _⟩ := storeV_ok h (P := fun _ => False) (knows_none (by decide)) h1 (pl_self E z) (u := v) trivial
    obtain ⟨k3, k4⟩ := ih k1 h2
    have e : E.pl z + 8#64 = E.pl (z + 8) := pl_add E z 8
    have e8 (i : Nat) (hi : 8 ≤ i) : E.pl (z + 8) + BitVec.ofNat 64 (i - 8) = E.pl z + BitVec.ofNat 64 i := by
      rw [pl_add, pl_add, show z + 8 + ((i - 8 : Nat) : Int) = z + (i : Int) by omega]
    constructor
    · unfold putAll
      rw [e]
      refine good_wr k3 ?_
      rintro a (⟨_, _, _, hf⟩ | ⟨⟨_, _, _, hf⟩ | ⟨ha, hn⟩, hm⟩)
      · exact hf.elim
      · exact hf.elim
      · refine .inr ⟨ha, fun ⟨i, hi, hq⟩ => ?_⟩
        by_cases hk : i < 8
        · exact hn ⟨i, hk, hq⟩
        · exact hm ⟨i - 8, by omega, by rw [e8 i (by omega)]; exact hq⟩
    · intro i hi
      by_cases hk : i < 8
      · exact k2 i hk
      · rw [← e8 i (by omega)]
        exact k4 (i - 8) (by omega)

def zeroV (t : Int) (w : Width) (x : V) : List (Kc × Bool) :=
  match x.known with
  | some u => [(.same, u == 0#64)]
  | none => if w = .w ∧ fits t x = true then match cmp3 x (.lin false 0 0 0 0) with
      | some l => l.map fun p => (p.2, p.1 == .eq)
      | none => [(.same, true), (.same, false)]
    else [(.same, true), (.same, false)]

theorem zeroV_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {w : Width} {x : V} {u : BitVec 64} (hx : x.Has E u) (hu : w = .w → u.toNat < 4294967296) :
    ∃ p, p ∈ zeroV t w x ∧ p.1.Is E ∧ (u == 0#64) = p.2 := by
  have both : ∃ p, p ∈ [(Kc.same, true), (Kc.same, false)] ∧ p.1.Is E ∧ (u == 0#64) = p.2 := by
    cases h : u == 0#64
    · exact ⟨(.same, false), by simp, trivial, rfl⟩
    · exact ⟨(.same, true), by simp, trivial, rfl⟩
  unfold zeroV
  split
  · next v hv =>
    rw [known_ok hv hx]
    exact ⟨_, List.mem_singleton.mpr rfl, trivial, rfl⟩
  · split
    · next e =>
      obtain ⟨rfl, e⟩ := e
      split
      · next l hl =>
        obtain ⟨a, b, z, rfl, e1⟩ := fits_val hE e hx (hu rfl)
        obtain ⟨p, h1, h2, h3⟩ := cmp3_ok hE hl
        rw [val_num, e1] at h3
        refine ⟨_, List.mem_map.mpr ⟨p, h1, rfl⟩, h2, ?_⟩
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        constructor
        · intro h0
          rw [h0] at h3
          cases hp : p.1 with
          | eq => rfl
          | lt => rw [hp] at h3; have h3 : (0 : Int) < 0 := h3; omega
          | gt => rw [hp] at h3; have h3 : (0 : Int) < 0 := h3; omega
        · intro h0
          rw [h0] at h3
          have h3 : (u.toNat : Int) = 0 := h3
          apply BitVec.eq_of_toNat_eq
          show u.toNat = 0
          omega
      · exact both
    · exact both

def bitV (x : V) (b : Nat) : List (Kc × Bool) :=
  match x.known with
  | some u => [(.same, u.getLsbD b)]
  | none => [(.same, true), (.same, false)]

theorem bitV_ok {E : Env} {x : V} {u : BitVec 64} (hx : x.Has E u) (b : Nat) : ∃ p, p ∈ bitV x b ∧ p.1.Is E ∧ u.getLsbD b = p.2 := by
  unfold bitV
  split
  · next v hv =>
    rw [known_ok hv hx]
    exact ⟨_, List.mem_singleton.mpr rfl, trivial, rfl⟩
  · cases h : u.getLsbD b
    · exact ⟨(.same, false), by simp, trivial, rfl⟩
    · exact ⟨(.same, true), by simp, trivial, rfl⟩

def flagV (t : Int) (f : Fl) (c : Cond) : List (Kc × Bool) :=
  match split3 t f c with
  | some l => l
  | none => [(.same, true), (.same, false)]

theorem flagV_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {f : Fl} {n : Nzcv} (hf : FlOk E f n) (c : Cond) :
    ∃ p, p ∈ flagV t f c ∧ p.1.Is E ∧ Nzcv.condHolds c n = p.2 := by
  unfold flagV
  split
  · next l hl =>
    obtain ⟨k, b, h1, h2, h3⟩ := split3_ok hE hf hl
    exact ⟨(k, b), h1, h2, h3⟩
  · cases h : Nzcv.condHolds c n
    · exact ⟨(.same, false), by simp, trivial, rfl⟩
    · exact ⟨(.same, true), by simp, trivial, rfl⟩

abbrev Goes := List (Option Nat × Kc × St)

def twoV (len i : Nat) (A : St) (d : BitVec 64) (l : List (Kc × Bool)) : Option Goes :=
  (targetI len i d).map fun t => l.map fun p => (some (if p.2 then t else i + 1), p.1, A.kc p.1)

def retV (A : St) (r : Reg) : Bool :=
  decide (rdV A r = .old 30 ∧ A.sp = 0) && ((List.range 11).all fun k => decide (at_ A.x (19 + k) = .old (19 + k)))

def branchV (len i : Nat) (A : St) : Instr → Option Goes
  | .b imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(some t, .same, A.kc .same)]
  | .bCond c imm => twoV len i A (imm.signExtend 64 <<< 2) (flagV A.t A.fl c)
  | .cbz w r imm => twoV len i A (imm.signExtend 64 <<< 2) (zeroV A.t w ((rdV A r).at A.t w))
  | .cbnz w r imm => twoV len i A (imm.signExtend 64 <<< 2) ((zeroV A.t w ((rdV A r).at A.t w)).map fun p => (p.1, !p.2))
  | .tbz r b imm => twoV len i A (imm.signExtend 64 <<< 2) ((bitV (rdV A r) b.toNat).map fun p => (p.1, !p.2))
  | .tbnz r b imm => twoV len i A (imm.signExtend 64 <<< 2) (bitV (rdV A r) b.toNat)
  | .ret r => if retV A r then some [(none, .same, A.kc .same)] else none
  | .pac (.bti _) => some [(some (i + 1), .same, A.kc .same)]
  | _ => none

def wordV (D len i : Nat) (A : St) (w : BitVec 32) : Option Goes :=
  if askV A (asksW w) = false then none else
  match decode w with
  | some j => match branchV len i A j with
    | some l => some l
    | none => match memV D A j with
      | some B => some [(some (i + 1), .same, B.kc .same)]
      | none => (aluV A j).map fun B => [(some (i + 1), .same, B.kc .same)]
  | none => match decodeDM w, decodeV w with
    | none, some (.st rs q rn off) => (base A rn).bind fun v => (isSp (v.add A.t .x (num off))).bind fun z =>
        (putsV D A z (Ub.vLen rs q)).map fun B => [(some (i + 1), .same, B.kc .same)]
    | _, _ => none

structure Back (s0 t : State) : Prop where
  pc : t.pc = gpr s0 30
  sp : t.sp = s0.sp
  keep : ∀ r, 19 ≤ r → r < 30 → gpr t r = gpr s0 r

def LandsV (D : Nat) (E : Env) (W : BitVec 64 → Prop) (R : Regs) (base : BitVec 64) (l : Goes) (u : State) : Prop :=
  ∃ p, p ∈ l ∧ p.2.1.Is E ∧ Good D (E.by p.2.1) W R p.2.2 u ∧ match p.1 with
    | some j => u.pc = pcOf base j
    | none => Back E.s0 u

theorem lands_same {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {base : BitVec 64} {B : St} {u : State} (h : Good D E W R B u) {o : Option Nat}
    (hp : match o with | some j => u.pc = pcOf base j | none => Back E.s0 u) : LandsV D E W R base [(o, .same, B.kc .same)] u :=
  ⟨_, List.mem_singleton.mpr rfl, trivial, good_kc h trivial, hp⟩

theorem two_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {base : BitVec 64} {len i : Nat} {A : St} {s : State} (h : Good D E W R A s) (hp : s.pc = pcOf base i) {d : BitVec 64}
    {m : List (Kc × Bool)} {l : Goes} (hl : twoV len i A d m = some l) {b : Bool} (hm : ∃ p, p ∈ m ∧ p.1.Is E ∧ b = p.2) :
    LandsV D E W R base l (if b then s.setPc (s.pc + d) else advance s) := by
  unfold twoV at hl
  rw [Option.map_eq_some_iff] at hl
  obtain ⟨t, h1, rfl⟩ := hl
  obtain ⟨p, h2, h3, rfl⟩ := hm
  refine ⟨_, List.mem_map.mpr ⟨p, h2, rfl⟩, h3, ?_, ?_⟩
  · have g := good_kc h h3
    cases p.2
    · exact good_pc g _
    · exact good_pc g _
  · cases p.2
    · show s.pc + 4#64 = _
      rw [hp, pc_next]
      rfl
    · show s.pc + d = _
      rw [hp, target_ok h1]
      rfl

theorem next1_step {s : State} {w : BitVec 32} {i : Instr} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hd : decode w = some i) {t : State}
    (h : execInstr s w i = .next t) : next1 s = some t := by
  unfold next1
  rw [next1_word ha hw hd, h]

theorem if_next (b : Bool) (s t : State) : (if b = true then StepOut.next s else .next t) = .next (if b then s else t) := by cases b <;> rfl

theorem branch_okV {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {base : BitVec 64} {len i : Nat} {A : St} {s : State} (h : Good D E W R A s) (hp : s.pc = pcOf base i)
    (ha : s.pc.toNat % 4 = 0) {w : BitVec 32} (hw : s.readU32 s.pc = some w) {j : Instr} (hd : decode w = some j) {l : Goes} (hl : branchV len i A j = some l) :
    touchI s j = some [] ∧ ∃ u, next1 s = some u ∧ LandsV D E W R base l u := by
  have lt32 (r : Reg) (w : Width) (e : w = .w) : (s.readGpr r w).toNat < 4294967296 := by
    subst e
    rw [readGpr_eq, Ub.low32]
    omega
  cases j <;> try (cases hl; done)
  case b imm =>
    simp only [branchV, Option.map_eq_some_iff] at hl
    obtain ⟨t, h1, rfl⟩ := hl
    refine ⟨rfl, _, next1_step ha hw hd rfl, lands_same (good_pc h _) ?_⟩
    show s.pc + _ = _
    rw [hp, target_ok h1]
  case bCond c imm =>
    exact ⟨rfl, _, next1_step ha hw hd (if_next _ _ _), two_ok h hp hl (flagV_ok h.env h.fl c)⟩
  case cbz wd r imm =>
    exact ⟨rfl, _, next1_step ha hw hd (if_next _ _ _), two_ok h hp hl (zeroV_ok h.env (rdV_w h wd r) (lt32 r wd))⟩
  case cbnz wd r imm =>
    refine ⟨rfl, _, next1_step ha hw hd (if_next _ _ _), two_ok h hp hl ?_⟩
    obtain ⟨p, h1, h2, h3⟩ := zeroV_ok h.env (rdV_w h wd r) (lt32 r wd)
    exact ⟨_, List.mem_map.mpr ⟨p, h1, rfl⟩, h2, by show (!(_ == _)) = _; rw [h3]⟩
  case tbz r b imm =>
    refine ⟨rfl, _, next1_step ha hw hd (if_next _ _ _), two_ok h hp hl ?_⟩
    obtain ⟨p, h1, h2, h3⟩ := bitV_ok (rdV_ok h r) b.toNat
    exact ⟨_, List.mem_map.mpr ⟨p, h1, rfl⟩, h2, by rw [Ub.readX_eq, h3]⟩
  case tbnz r b imm =>
    refine ⟨rfl, _, next1_step ha hw hd (if_next _ _ _), two_ok h hp hl ?_⟩
    obtain ⟨p, h1, h2, h3⟩ := bitV_ok (rdV_ok h r) b.toNat
    exact ⟨p, h1, h2, by rw [Ub.readX_eq, h3]⟩
  case ret r =>
    simp only [branchV] at hl
    split at hl
    · next hr =>
      cases hl
      unfold retV at hr
      rw [Bool.and_eq_true, decide_eq_true_iff] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr
      refine ⟨rfl, _, next1_step ha hw hd rfl, lands_same (good_pc h _) ⟨?_, ?_, ?_⟩⟩
      · show s.readGpr r .x = _
        have := rdV_ok h r
        rw [h1] at this
        rw [Ub.readX_eq]
        exact this
      · have := pl_has h.sp
        rw [h2] at this
        show s.sp = _
        rw [this]
        unfold Env.pl Env.S spOf
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have := E.s0.sp.isLt
        omega
      · intro k k1 k2
        have h4 := of_decide_eq_true (List.all_eq_true.mp h3 (k - 19) (List.mem_range.mpr (by omega)))
        rw [show 19 + (k - 19) = k by omega] at h4
        have := h.x k (by omega)
        rw [h4] at this
        exact this
    · cases hl
  case pac x =>
    cases x with
    | bti y =>
      cases hl
      refine ⟨rfl, advance s, ?_, lands_same (good_pc h _) ?_⟩
      · unfold next1
        rw [next1_word ha hw hd]
        rfl
      · show s.pc + 4#64 = _
        rw [hp, pc_next]
    | _ => cases hl

theorem wordV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {base : BitVec 64} {len i : Nat} {A : St} {s : State} (hL : Lent E.s0) (h : Good D E W R A s) (hp : s.pc = pcOf base i)
    (ha : s.pc.toNat % 4 = 0) {w : BitVec 32} (hw : s.readU32 s.pc = some w) {l : Goes} (hl : wordV D len i A w = some l) :
    ∃ q u, touch s = some q ∧ Fair D E.s0 W q.acc ∧ (∀ p, p ∈ q.asks → ∀ i, i < p.2 → R p.1 i) ∧ next1 s = some u ∧ LandsV D E (After R W q.acc) (Gain R q.gets) base l u := by
  have ht : touch s = (touchW s w).map fun l => ⟨l, asksW w, getsW w⟩ := by unfold touch; rw [hw]; rfl
  unfold wordV at hl
  split at hl
  · cases hl
  next hk =>
  have hk := askV_ok h (Bool.not_eq_false _ ▸ hk)
  suffices hs : ∃ q u, touchW s w = some q ∧ Fair D E.s0 W q ∧ next1 s = some u ∧ LandsV D E (After R W q) (Gain R (getsW w)) base l u by
    obtain ⟨q, u, h1, h2, h3, h4⟩ := hs
    exact ⟨⟨q, asksW w, getsW w⟩, u, by rw [ht, h1]; rfl, h2, hk, h3, h4⟩
  have step1 {j : Instr} (hd : decode w = some j) {B : St} {q : List Acc} (hn : Next D E (After R W q) (Gain R (getsW w)) B s (execInstr s w j)) :
      ∃ u, next1 s = some u ∧ LandsV D E (After R W q) (Gain R (getsW w)) base [(some (i + 1), .same, B.kc .same)] u := by
    obtain ⟨t, h1, h2, h3⟩ := hn
    refine ⟨_, next1_step ha hw hd h1, lands_same (good_pc h3 _) ?_⟩
    show t.pc + 4#64 = _
    rw [h2, hp, pc_next]
  split at hl
  · next j hd =>
    have ht : touchW s w = touchI s j := by unfold touchW; rw [hd]
    have hg : getsW w = gets j := by unfold getsW; rw [hd]
    have h' : Good D E W (Gain R (getsW w)) A s := good_rr h (gain_mono R _)
    rw [ht]
    split at hl
    · next l' hb =>
      cases hl
      obtain ⟨h1, u, h2, h3⟩ := branch_okV h' hp ha hw hd hb
      exact ⟨[], u, h1, fair_nil, h2, h3⟩
    · split at hl
      · next B hB =>
        cases hl
        obtain ⟨q, h1, h2, h3⟩ := memV_ok hL h hB w
        rw [← hg] at h3
        obtain ⟨u, h4, h5⟩ := step1 hd h3
        exact ⟨q, u, h1, h2, h4, h5⟩
      · rw [Option.map_eq_some_iff] at hl
        obtain ⟨B, hB, rfl⟩ := hl
        have h3 := aluV_ok h' hB w (fun r hr => gain_mem (by rw [hg]; exact hr))
        obtain ⟨u, h4, h5⟩ := step1 (q := []) hd h3
        exact ⟨[], u, aluV_touch hB s, fair_nil, h4, h5⟩
  · next hd =>
    unfold touchW
    split at hl
    · next rs q rn off h1 h2 =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
      obtain ⟨v, h3, z, h4, B, h5, rfl⟩ := hl
      obtain ⟨h6, h7⟩ := base_ok h h3
      have h8 := add_ok h.env h6 (num_has E off) .x
      rw [isSp_ok h4] at h8
      have h8 : s.readGprSp rn .x + off = E.pl z := pl_has h8
      rw [← Ub.halves_len s q rs] at h5
      obtain ⟨k1, k2⟩ := putsV_ok _ h h5
      refine ⟨[⟨true, s.readGprSp rn .x + off, 8 * (rs.flatMap fun r => halves q (vreg s r)).length, none⟩],
        advance (putAll s (s.readGprSp rn .x + off) (rs.flatMap fun r => halves q (vreg s r))), by simp only [hd, h1, h2], fair_st ?_, ?_, ?_⟩
      · intro p hp'
        cases List.mem_singleton.mp hp'
        refine ⟨rfl, fun i hi => ?_⟩
        show Fr D E.s0 (s.readGprSp rn .x + off + BitVec.ofNat 64 i)
        rw [h8]
        exact k2 i hi
      · rw [Ub.next1_none ha hw hd (by rw [h2]; cases (decodeDM w).isSome <;> rfl)]
        unfold execX
        simp only [h1, h2]
        unfold execV
        simp only []
        rw [h8] at *
        simp only [h7, Bool.false_eq_true, ite_false, mapped_ok s _ _ (fun i hi => h.map _ (k2 i hi)), ite_true]
      · refine lands_same (good_pc (good_rr ?_ (gain_mono R _)) _) ?_
        · rw [h8]
          exact k1
        · show (putAll s _ _).pc + 4#64 = _
          rw [(Ub.putAll_rest _ _ _).2.2.2, hp, pc_next]
    · cases hl

end A64Safe.Var

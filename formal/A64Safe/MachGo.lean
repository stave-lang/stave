import A64Safe.MachStep
import A64Run.AnyOk

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Mach

open A64 A64Run

variable {s t u : State} {W : List Write} {xs vs : List Nat}

def quads : BitVec 64 → List (BitVec 64) → List Write
  | _, [] => []
  | a, v :: l => (a, 8, v) :: quads (a + 8#64) l

theorem frame_quads (l : List (BitVec 64)) : ∀ (t : State) (W : List Write) (a : BitVec 64), Frame s t W xs vs → Frame s (putAll t a l) (W ++ quads a l) xs vs := by
  induction l with
  | nil =>
    intro t W a h
    unfold putAll
    rw [quads, List.append_nil]
    exact h
  | cons v l ih =>
    intro t W a h
    have h1 := h.write .x a v
    have h2 := ih _ _ (a + 8#64) h1
    rw [List.append_assoc] at h2
    rw [putAll_cons, quads]
    exact h2

def writesD (s : State) : DM → List Write
  | .str r addr => match evalAddr s .x addr with
    | .ok (e, _) => [(e, 8, getD64 s r)]
    | .error _ => []
  | .stp r1 r2 addr => match evalPairAddr s .x addr with
    | .ok (e, _) => [(e, 8, getD64 s r1), (e + 8#64, 8, getD64 s r2)]
    | .error _ => []
  | _ => []

def dstD : DM → List Nat × List Nat
  | .str _ a => (backs a, [])
  | .ldr r a => (backs a, [r.toNat])
  | .stp _ _ a => (backs2 a, [])
  | .ldp r1 r2 a => (backs2 a, [r1.toNat, r2.toNat])

theorem execD_frame {d : DM} (h : execDM s d = some t) : Frame s t (writesD s d) (dstD d).1 (dstD d).2 := by
  cases d with
  | str r addr =>
    simp only [execDM] at h
    split at h
    · rename_i e wb he
      split at h
      · cases h
        simp only [writesD, he]
        exact (((Frame.refl s _ _).wb wb (evalAddr_back he)).write .x e _).adv
      · cases h
    · cases h
  | ldr r addr =>
    simp only [execDM] at h
    split at h
    · rename_i e wb he
      rw [Option.map_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      subst h
      exact (((Frame.refl s _ _).wb wb (evalAddr_back he)).vreg r _ List.mem_cons_self).adv
    · cases h
  | stp r1 r2 addr =>
    simp only [execDM] at h
    split at h
    · rename_i e wb he
      split at h
      · cases h
        simp only [writesD, he]
        exact ((((Frame.refl s _ _).wb wb (evalPair_back he)).write .x e _).write .x _ _).adv
      · cases h
    · cases h
  | ldp r1 r2 addr =>
    simp only [execDM] at h
    split at h
    · cases h
    · split at h
      · rename_i e wb he
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨v1, _, h⟩ := h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨v2, _, h⟩ := h
        subst h
        exact ((((Frame.refl s _ _).wb wb (evalPair_back he)).vreg r1 _ List.mem_cons_self).vreg r2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).adv
      · cases h

def putsC (s : State) : BitVec 64 → List Chunk → List Write
  | _, [] => []
  | a, c :: cs => (a, c.mw.bytes, getC s c) :: putsC s (a + BitVec.ofNat 64 c.mw.bytes) cs

theorem putsC_same {s t : State} (h : t.vregs = s.vregs) (cs : List Chunk) : ∀ a, putsC t a cs = putsC s a cs := by
  induction cs with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro a
    unfold putsC
    rw [ih, show getC t c = getC s c by unfold getC vreg; rw [h]]

theorem frame_store (cs : List Chunk) : ∀ (t : State) (W : List Write) (a : BitVec 64), Frame s t W xs vs → storeC t a cs = some u → Frame s u (W ++ putsC t a cs) xs vs := by
  induction cs with
  | nil =>
    intro t W a h hu
    cases hu
    rw [putsC, List.append_nil]
    exact h
  | cons c cs ih =>
    intro t W a h hu
    unfold storeC at hu
    split at hu
    · have h2 := ih _ _ _ (h.write c.mw a (getC t c)) hu
      rw [List.append_assoc, putsC_same (s := t) (by rw [writeMem_eta])] at h2
      exact h2
    · cases hu

theorem frame_load (cs : List Chunk) : ∀ (t : State) (a : BitVec 64), (∀ c ∈ cs, c.r.toNat ∈ vs) → Frame s t W xs vs → loadC t a cs = some u → Frame s u W xs vs := by
  induction cs with
  | nil =>
    intro t a _ h hu
    cases hu
    exact h
  | cons c cs ih =>
    intro t a hc h hu
    unfold loadC at hu
    rw [Option.bind_eq_some_iff] at hu
    obtain ⟨v, _, hu⟩ := hu
    exact ih _ _ (fun c' h' => hc c' (List.mem_cons_of_mem _ h')) (h.vreg c.r _ (hc c List.mem_cons_self)) hu

def backsV : VAddr → List Nat
  | .pre rn _ | .post rn _ => [rn.toNat]
  | .imm _ _ | .reg _ _ _ _ => []

theorem evalV_back {m : VAddr} {a : BitVec 64} {wb : Option (Reg × BitVec 64)} (h : m.eval s = some (a, wb)) : ∀ r v, wb = some (r, v) → r.toNat ∈ backsV m := by
  intro r v hr
  subst hr
  unfold VAddr.eval at h
  cases m <;> dsimp only at h <;> rw [Option.map_eq_some_iff] at h <;> obtain ⟨b, _, h⟩ := h <;> cases h <;> exact List.mem_singleton.2 rfl

def writesV (s : State) : V → List Write
  | .st rs q rn o => quads (s.readGprSp rn .x + o) (rs.flatMap fun r => halves q (vreg s r))
  | .mem m => if m.st then (match m.addr.eval s with
      | some (a, wb) => putsC (applyWb s wb) a m.cs
      | none => []) else []
  | _ => []

def dstV : V → List Nat × List Nat
  | .imm rd _ | .fold _ rd _ | .ldq rd _ _ | .dup4 rd _ | .pair _ rd _ _ | .mask _ rd _ _ | .fix rd _ _ => ([], [rd.toNat])
  | .st _ _ _ _ => ([], [])
  | .mem m => (backsV m.addr, if m.st then [] else m.cs.map fun c => c.r.toNat)

theorem execV_frame {d : V} (h : execV s d = some t) : Frame s t (writesV s d) (dstV d).1 (dstV d).2 := by
  cases d with
  | st rs q rn o =>
    simp only [execV] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact (frame_quads _ _ _ _ (Frame.refl s _ _)).adv
      · cases h
  | ldq rt rn o =>
    simp only [execV] at h
    split at h
    · cases h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨v1, _, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨v2, _, h⟩ := h
      subst h
      exact ((Frame.refl s _ _).vreg rt _ List.mem_cons_self).adv
  | mem m =>
    simp only [execV, execVM] at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, he, h⟩ := h
    dsimp only at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    subst h
    have h1 : Frame s (applyWb s wb) [] (backsV m.addr) (dstV (.mem m)).2 := (Frame.refl s _ _).wb wb (evalV_back he)
    cases hst : m.st with
    | true =>
      rw [hst] at hu
      have h2 := frame_store m.cs _ _ a h1 hu
      simp only [writesV, hst, he, ite_true]
      exact h2.adv
    | false =>
      rw [hst] at hu
      simp only [writesV, hst, Bool.false_eq_true, ite_false]
      refine (frame_load m.cs _ a (fun c hc => ?_) h1 hu).adv
      simp only [dstV, hst, Bool.false_eq_true, ite_false]
      exact List.mem_map_of_mem hc
  | _ =>
    simp only [execV] at h
    cases h
    exact ((Frame.refl s _ _).vreg _ _ List.mem_cons_self).adv

def xOf (d : Arm64.Dst) : List Nat := match d.gprOf with
  | some (r, _) => [r.toNat]
  | none => []

def vOf (d : Arm64.Dst) : List Nat := match d.vecOf with
  | some r => [r.toNat]
  | none => []

theorem only_frame {d : Arm64.Dst} (h : Only d s t) : Frame s t [] (xOf d) (vOf d) := by
  refine ⟨h.mem, h.sys, h.say, fun i hi => h.gprs i fun b hb => hi ?_, fun i hi => h.vregs i fun hb => hi ?_⟩
  · unfold xOf
    rw [hb]
    show i.val ∈ [(BitVec.ofNat 5 i.val).toNat]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide))]
    exact List.mem_cons_self
  · unfold vOf
    rw [hb]
    show i.val ∈ [(BitVec.ofNat 5 i.val).toNat]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt]
    exact List.mem_cons_self

abbrev Told := State × List Write × List Nat × List Nat

def viaX (w : BitVec 32) (s : State) : Option Told :=
  match decodeDM w with
  | some d => match execDM s d with
    | some t => some (t, writesD s d, dstD d)
    | none => none
  | none => match decodeV w with
    | some v => match execV s v with
      | some t => some (t, writesV s v, dstV v)
      | none => none
    | none => match decodeFp w with
      | some i => match execFp s i with
        | some t => some (t, [], xOf (Arm64.simdDst i), vOf (Arm64.simdDst i))
        | none => none
      | none => match decodeAny w with
        | some (.tab _) => none
        | some a => match execAny s w a with
          | some t => some (t, [], xOf a.dst, vOf a.dst)
          | none => none
        | none => none

theorem viaX_ok {w : BitVec 32} {T : Told} (h : viaX w s = some T) : execX w s = some T.1 ∧ Frame s T.1 T.2.1 T.2.2.1 T.2.2.2 := by
  unfold viaX at h
  unfold execX
  cases hd : decodeDM w with
  | some d =>
    rw [hd] at h
    dsimp only at h ⊢
    split at h
    · rename_i t he; cases h; exact ⟨he, execD_frame he⟩
    · cases h
  | none =>
    rw [hd] at h
    dsimp only at h ⊢
    cases hv : decodeV w with
    | some v =>
      rw [hv] at h
      dsimp only at h ⊢
      split at h
      · rename_i t he; cases h; exact ⟨he, execV_frame he⟩
      · cases h
    | none =>
      rw [hv] at h
      dsimp only at h ⊢
      cases hf : decodeFp w with
      | some i =>
        rw [hf] at h
        dsimp only at h ⊢
        split at h
        · rename_i t he
          cases h
          obtain ⟨u, h1, h2⟩ := fp_only (decodeFp_sve hf) s
          rw [he] at h1
          cases h1
          exact ⟨he, only_frame h2⟩
        · cases h
      | none =>
        rw [hf] at h
        dsimp only at h ⊢
        split at h
        · cases h
        · rename_i a _ ha
          split at h
          · rename_i t he
            cases h
            obtain ⟨u, h1, h2⟩ := any_only ha s
            rw [he] at h1
            cases h1
            rw [ha]
            exact ⟨he, only_frame h2⟩
          · cases h
        · cases h

def tell (w : BitVec 32) (s : State) : Option Told :=
  match decode w with
  | none => viaX w s
  | some i => match execInstr s w i with
    | .next t => some (t, writesI s i, dstI i, [])
    | .ask (.pac (.bti _)) t | .ask (.pac .paciasp) t | .ask (.pac .autiasp) t | .ask (.barrier _) t | .ask (.hint _) t | .ask (.prefetch _ _) t | .ask (.clrex _) t =>
      some (advance t, [], [], [])
    | .unmodeled w t => viaX w t
    | _ => none

theorem tell_ok {w : BitVec 32} {T : Told} (ha : isAligned s.pc 4 = true) (hw : s.readU32 s.pc = some w) (h : tell w s = some T) :
    next1 s = some T.1 ∧ Frame s T.1 T.2.1 T.2.2.1 T.2.2.2 := by
  have h1 : A64Run.step s = match decode w with | none => .unmodeled w s | some i => execInstr s w i := by
    unfold A64Run.step
    rw [ha, hw]
    rfl
  unfold next1
  rw [h1]
  unfold tell at h
  cases hd : decode w with
  | none => rw [hd] at h; exact ⟨execY_of (viaX_ok h).1, (viaX_ok h).2⟩
  | some i =>
    rw [hd] at h
    dsimp only at h ⊢
    cases he : execInstr s w i with
    | next t => rw [he] at h; cases h; exact ⟨rfl, execI_frame he⟩
    | unmodeled w' t => rw [he] at h; obtain rfl := execI_same he; exact ⟨execY_of (viaX_ok h).1, (viaX_ok h).2⟩
    | trap a t => rw [he] at h; cases h
    | fault a t => rw [he] at h; cases h
    | ask q t =>
      rw [he] at h
      obtain rfl := execI_ask he
      cases q with
      | pac k => cases k <;> first
        | (cases h; done)
        | (cases h; exact ⟨rfl, (Frame.refl _ _ _).adv⟩)
      | _ => first
        | (cases h; done)
        | (cases h; exact ⟨rfl, (Frame.refl _ _ _).adv⟩)

def xAt (t : State) (i : Nat) : Nat := (gpr t i).toNat

def vAt (t : State) (i : Nat) : Nat := if h : i < 32 then (t.vregs ⟨i, h⟩).toNat else 0

def pack (n : Nat) (f : Nat → Nat) (xs : List Nat) (R : Nat) : Nat := xs.foldl (fun R i => poke R (n * i) n (f i)) R

theorem pack_at (n : Nat) (f : Nat → Nat) (i : Nat) (xs : List Nat) : ∀ R, BitVec.ofNat n (pack n f xs R >>> (n * i)) =
    if i ∈ xs then BitVec.ofNat n (f i) else BitVec.ofNat n (R >>> (n * i)) := by
  induction xs with
  | nil => intro R; rfl
  | cons j xs ih =>
    intro R
    show BitVec.ofNat n (pack n f xs (poke R (n * j) n (f j)) >>> (n * i)) = _
    rw [ih]
    by_cases h : i ∈ xs
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem _ h)]
    · rw [ite_eq_right h]
      by_cases hj : i = j
      · subst hj
        rw [cut_poked, ite_eq_left List.mem_cons_self]
      · rw [ite_eq_right (by rw [List.mem_cons]; exact fun e => e.elim hj h)]
        apply cut_poke
        rcases Nat.lt_or_gt_of_ne hj with h1 | h1
        · left
          calc n * i + n = n * (i + 1) := by rw [Nat.mul_succ]
            _ ≤ n * j := Nat.mul_le_mul_left _ h1
        · right
          calc n * j + n = n * (j + 1) := by rw [Nat.mul_succ]
            _ ≤ n * i := Nat.mul_le_mul_left _ h1

def settle (c : C) (T : Told) (m : List Part) : Option C :=
  hard T.1.pc.toNat fun pc => hard T.1.sp.toNat fun sp => hard T.1.nzcv.toBitVec.toNat fun f =>
    hard (pack 64 (xAt T.1) T.2.2.1 c.r) fun r => hard (pack 128 (vAt T.1) T.2.2.2 c.v) fun v => some ⟨pc, sp, r, v, f, m⟩

theorem flags_back (f : Nzcv) : Nzcv.ofBitVec (BitVec.ofNat 4 f.toBitVec.toNat) = f := by
  obtain ⟨a, b, c, d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem settle_ok {K : Part} {q : Unsaid} {c c' : C} {T : Told} {m : List Part} (h : Frame (abs K q c) T.1 T.2.1 T.2.2.1 T.2.2.2)
    (hm : memOf K m = store (memOf K c.m) T.2.1) (hs : settle c T m = some c') : abs K q c' = T.1 := by
  obtain ⟨t, W, xs, vs⟩ := T
  unfold settle at hs
  simp only [hard_eq] at hs
  cases hs
  obtain ⟨h1, h2, h5, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4 h5 hm
  have g1 : (fun i : Fin 31 => BitVec.ofNat 64 (pack 64 (xAt t) xs c.r >>> (64 * i.val))) = t.gprs := by
    funext i
    rw [pack_at]
    by_cases hi : i.val ∈ xs
    · rw [ite_eq_left hi]
      unfold xAt gpr
      rw [dite_eq_left i.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [ite_eq_right hi]
      exact (h3 i hi).symm
  have g2 : (fun i : Fin 32 => BitVec.ofNat 128 (pack 128 (vAt t) vs c.v >>> (128 * i.val))) = t.vregs := by
    funext i
    rw [pack_at]
    by_cases hi : i.val ∈ vs
    · rw [ite_eq_left hi]
      unfold vAt
      rw [dite_eq_left i.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [ite_eq_right hi]
      exact (h4 i hi).symm
  unfold abs
  dsimp only
  rw [g1, g2, flags_back, hm, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, ← show t.mem = store (memOf K c.m) W from h1,
    ← show t.sysregs = (fun _ => 0#64) from h2, ← show t.unsaid = q from h5]

def fetch (K : Part) (pc : Nat) : Option Nat :=
  bif Nat.beq (pc % 4) 0 && Nat.ble K.start pc && Nat.ble (pc + 4) (K.start + K.size) && Nat.ble (pc + 4) (2 ^ 64) then
    some (K.img >>> (8 * (pc - K.start)) % 2 ^ 32) else none

theorem fetch_ok {K : Part} {q : Unsaid} {c : C} {n : Nat} (h : fetch K c.pc = some n) :
    isAligned (abs K q c).pc 4 = true ∧ (abs K q c).readU32 (abs K q c).pc = some (BitVec.ofNat 32 n) := by
  unfold fetch at h
  cases hc : (Nat.beq (c.pc % 4) 0 && Nat.ble K.start c.pc && Nat.ble (c.pc + 4) (K.start + K.size) && Nat.ble (c.pc + 4) (2 ^ 64)) with
  | false => rw [hc, Bool.cond_false] at h; cases h
  | true =>
    rw [hc, Bool.cond_true] at h
    cases h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hp : (BitVec.ofNat 64 c.pc).toNat = c.pc := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨?_, ?_⟩
    · show (((BitVec.ofNat 64 c.pc).toNat % 4) == 0) = true
      rw [hp, h1]
      rfl
    · have := read32 (abs K q c) (BitVec.ofNat 64 c.pc) (BitVec.ofNat 64 (K.img >>> (8 * (c.pc - K.start)))) fun i hi => by
        show look (K :: c.m) (BitVec.ofNat 64 c.pc + BitVec.ofNat 64 i).toNat = _
        have h5 : (BitVec.ofNat 64 c.pc + BitVec.ofNat 64 i).toNat = c.pc + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have h6 : (Nat.ble K.start (c.pc + i) && Nat.blt (c.pc + i) (K.start + K.size)) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
        rw [h5]
        unfold look
        rw [h6, Bool.cond_true]
        congr 1
        unfold Part.byte
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        have h7 : 8 * i + j < 64 := by omega
        rw [getLsbD_byteOf _ _ j hj, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        simp only [hj, h7, decide_true, Bool.true_and]
        congr 1
        omega
      refine this.trans (congrArg some ?_)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide)]

def C.next (K : Part) (q : Unsaid) (c : C) : Option C :=
  match fetch K c.pc with
  | none => none
  | some n => hard n fun n => match tell (BitVec.ofNat 32 n) (abs K q c) with
    | none => none
    | some T => match T.2.1 with
      | [] => settle c T c.m
      | w :: l => match putMany K c.m (w :: l) with
        | none => none
        | some m => settle c T m

theorem next_ok {K : Part} {q : Unsaid} {c c' : C} (h : c.next K q = some c') : next1 (abs K q c) = some (abs K q c') := by
  unfold C.next at h
  split at h
  · cases h
  · rename_i n hn
    obtain ⟨h1, h2⟩ := fetch_ok hn
    rw [hard_eq] at h
    split at h
    · cases h
    · rename_i T hT
      obtain ⟨h3, h4⟩ := tell_ok h1 h2 hT
      rw [h3]
      split at h
      · rename_i hw
        rw [settle_ok h4 (by rw [hw]; rfl) h]
      · rename_i w l hw
        split at h
        · cases h
        · rename_i m hm
          rw [settle_ok h4 (by rw [hw]; exact putMany_ok _ hm) h]

def go (K : Part) (q : Unsaid) : Nat → C → Option C
  | 0, c => some c
  | k + 1, c => match c.next K q with
    | none => none
    | some c => go K q k c

theorem go_ok {K : Part} {q : Unsaid} (k : Nat) : ∀ {c c' : C}, go K q k c = some c' → runN k (abs K q c) = some (abs K q c') := by
  induction k with
  | zero => intro c c' h; cases h; rfl
  | succ k ih =>
    intro c c' h
    unfold go at h
    split at h
    · cases h
    · rename_i c1 h1
      show (next1 (abs K q c)).bind (runN k) = _
      rw [next_ok h1]
      exact ih h

end A64Safe.Mach

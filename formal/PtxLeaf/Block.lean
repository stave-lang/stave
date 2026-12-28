import PtxLeaf.Global
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho} {c : Cx} {s0 s : Ptx.State} {m : Ir.Mem} {y : Sy} {e : Ptx.Env}

def Even (T : Ir.Types) (i : Ir.Inst) (as : List Ir.Val) : Prop :=
  (i.op = .load → (as.getD 0 (.int 0)).word.toNat % (T.lay (i.ty.getD 0)).size = 0) ∧
  (i.op = .store → (as.getD 0 (.int 0)).word.toNat % (T.lay (T.pointee ((i.tys.getD 0 none).getD 0))).size = 0)

theorem flag_ne (b : UInt8) : Ptx.evalCmp .ne .u16 (BitVec.ofNat 64 b.toNat) 0#64 = some (b != 0) := by
  show some (Ptx.Ty.ext .u16 (BitVec.ofNat 64 b.toNat) != Ptx.Ty.ext .u16 0#64) = _
  congr 1
  by_cases h : b = 0
  · rw [h]; rfl
  · have h1 : (b != 0) = true := by simpa using h
    rw [h1, bne_iff_ne]
    intro hq
    apply h
    have hb := b.toNat_lt
    have := congrArg BitVec.toNat hq
    apply UInt8.toNat_inj.mp
    change (keep 16 _).toNat = 0 at this
    unfold keep at this
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    show b.toNat = 0
    omega

theorem flag_reg (b : UInt8) : keep 16 (Ptx.Ty.ext .u8 (BitVec.ofNat 64 b.toNat)) = BitVec.ofNat 64 b.toNat := by
  show keep 16 (keep 8 _) = _
  have hb := b.toNat_lt
  rw [keep_le (by decide)]
  apply BitVec.eq_of_toNat_eq
  unfold keep
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem flag_run {f : Func} {pc : Nat} {p d : Reg} {b : UInt8} (hf : s.fn = f) (hp : s.pc = pc)
    (hb : f.body[pc]? = some (.instr none (.setp .ne .u16 p (.reg d) (.imm (.dec 0)))))
    (ht : (Instr.setp .ne .u16 p (.reg d) (.imm (.dec 0))).typed = true) (hr : s.reg d = some (BitVec.ofNat 64 b.toNat)) :
    Ptx.step e s = .next (s.setPred p (b != 0)).advance := by
  rw [step_at hf hp hb ht]
  simp only [Ptx.run, Ptx.withOpnd, Ptx.State.opnd, hr]
  show (match Ptx.evalCmp .ne .u16 (BitVec.ofNat 64 b.toNat) 0#64 with
    | some v => Ptx.Out.next (s.setPred p v).advance
    | none => Ptx.Out.stuck (Ptx.Why.undefined "setp")) = _
  rw [flag_ne]

def Plain (e : Ptx.Env) (a : BitVec 64) : Prop :=
  e.ungen .loc a = none ∧ e.ungen .shared a = none ∧ e.ungen .const a = none ∧ e.ungen .glob a = some a

def Flat (c : Cx) (e : Ptx.Env) (l : List Ir.Region) : Prop := c.prog = true → ∀ a, (∃ r ∈ l, r.has a 1 = true) → Plain e a

theorem aim_ok {a : E} : ∀ {n : Nat} {s : Ptx.State} {y z : Sy}, Rel c s0 ρ m s y → (c.prog = true → Plain e (a.eval ρ)) → c.aim a n y = some z →
    ∃ u, Solo e s u ∧ Rel c s0 ρ m u z
  | 0, _, _, _, _, _, k => by cases k
  | n + 1, s, y, z, h, hq, k => by
    unfold Cx.aim at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨w, hw, k⟩ := k
    obtain ⟨u, u1, u2⟩ := h.go (e := e) hw
    split at k
    · rename_i hp
      obtain ⟨q1, q2, q3, q4⟩ := hq hp
      split at k
      · rename_i sp p r hb
        split at k
        · rename_i hc
          obtain ⟨c1, c2, c3⟩ := hc
          have hreg := holds_reg u2.holds c3
          rw [norm_eq u2.holds.eqs] at hreg
          have st : Ptx.step e u = .next (u.setReg p 0#64).advance := by
            rw [step_at u2.code u2.holds.pc hb c1]
            have hn : e.ungen sp (a.eval ρ) = none := by rcases c2 with rfl | rfl | rfl <;> assumption
            simp only [Ptx.run, Ptx.withOpnd, Ptx.State.opnd, hreg, hn]
            rfl
          have h' := u2.same (same_set u p 0#64) (Holds.set u2.holds (x := .k 0#64) (by unfold keep; simp [E.eval]))
          obtain ⟨v, v1, v2⟩ := aim_ok h' hq k
          exact ⟨v, u1.trans (.next st v1), v2⟩
        · cases k
      · rename_i d r hb
        split at k
        · rename_i hc
          obtain ⟨c1, c2, c3⟩ := hc
          cases k
          have hreg := holds_reg u2.holds c3
          have hev := norm_eq u2.holds.eqs a
          rw [hev] at hreg
          have st : Ptx.step e u = .next (u.setReg d (a.eval ρ)).advance := by
            rw [step_at u2.code u2.holds.pc hb c1]
            simp only [Ptx.run, Ptx.withOpnd, Ptx.State.opnd, hreg, q4]
            rfl
          refine ⟨_, u1.trans (.one st), u2.same (same_set _ _ _) (Holds.set u2.holds ?_)⟩
          rw [c2, hev]
          exact Ptx.keep_64 _
        · cases k
      · cases k; exact ⟨u, u1, u2⟩
    · cases k; exact ⟨u, u1, u2⟩

theorem near_ok {t : Ir.Ty} {a : E} {q : BitVec 64} {w : Bool} {z : Sy} (h : Rel c s0 ρ m s y) (FL : Flat c e ρ.live) (ha : a.eval ρ = q)
    (hr : m.reach q (c.K.T.lay t).size w = none) (k : c.near y t a = some z) : ∃ u, Solo e s u ∧ Rel c s0 ρ m u z := by
  unfold Cx.near at k
  split at k
  · rename_i hn
    refine aim_ok h (fun hp => ?_) k
    have hc := reach_cover h.ok hr hn 0 hn
    rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q] at hc
    rw [ha]
    exact FL hp q (by rw [← h.live]; exact hc)
  · cases k

theorem load_ok {fill : Ir.Raw} {x : Nat} {t : Ir.Ty} {p : Ir.Opnd} {z : Sy} (h : Rel c s0 ρ m s y) (FL : Flat c e ρ.live) (hp : Seen c.K B ρ p.uses)
    (ha : (Ir.opnd F B ρ.env p).word.toNat % (c.K.T.lay t).size = 0)
    (hr : m.reach (Ir.opnd F B ρ.env p).word (c.K.T.lay t).size false = none) (k : c.load y x t p = some z) :
    ∃ u, Solo e s u ∧ Rel c s0 (ρ.put x (c.K.T.load t (m.raw (Ir.opnd F B ρ.env p).word fill))) m u z := by
  unfold Cx.load at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨a, hpa, w, hw, k⟩ := k
  obtain ⟨q, q1, q2⟩ := ptrArg_ok (F := F) hp hpa
  rw [q1] at ha hr ⊢
  change q.toNat % _ = 0 at ha
  change m.reach q _ false = none at hr
  obtain ⟨u, u1, u2⟩ := near_ok (e := e) h FL q2 hr hw
  show ∃ u, Solo e s u ∧ Rel c s0 (ρ.put x (c.K.T.load t (m.raw q fill))) m u z
  split at k
  · rename_i mt d r hb
    split at k
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have hreg := holds_reg u2.holds hc.2
      rw [norm_eq u2.holds.eqs, q2] at hreg
      have main : ∀ K, c.memKind t mt = some K →
          u.glob.load q mt.bytes = some (BitVec.ofNat 64 ((m.raw q fill).nat 0 mt.bytes)) ∧ q.toNat % mt.bytes = 0 := fun K hk => by
        have hs := kind_size hk
        rw [hs] at ha hr
        exact ⟨load_raw u2.mem fill (reach_cover u2.ok hr (size_pos mt)), ha⟩
      have stp : ∀ v, u.glob.load q mt.bytes = some v → q.toNat % mt.bytes = 0 →
          Ptx.step e u = .next (u.setReg d (mt.ext v)).advance := fun v hv hq => by
        rw [step_at u2.code u2.holds.pc hb hc.1]
        exact ld_step hreg hq hv
      split at k
      · rename_i n hk
        split at k
        · rename_i hd
          cases k
          obtain ⟨m1, m2⟩ := main _ hk
          exact ⟨_, u1.trans (.one (stp _ m1 m2)), (u2.same (same_set _ _ _) (Holds.set u2.holds (x := .k (keep d.cls.bits (mt.ext _))) rfl)).put
            (give_ok u2.holds (by rw [hd]; exact load_num hk _))⟩
        · cases k
      · rename_i hk
        split at k
        · rename_i p2 d' hb2
          split at k
          · rename_i hd
            obtain ⟨rfl, hd1, hd2, hd3⟩ := hd
            cases k
            obtain ⟨m1, m2⟩ := main _ hk
            obtain ⟨rfl, hv⟩ := load_flag hk (m.raw q fill)
            have s1 := stp _ m1 m2
            have hn : (m.raw q fill).nat 0 (Ptx.Ty.bytes .u8) = (m.raw q fill 0).toNat := nat_one _
            rw [hn] at s1
            generalize hby : m.raw q fill 0 = by0 at *
            generalize hu' : (u.setReg d' (Ptx.Ty.ext .u8 (BitVec.ofNat 64 by0.toNat))).advance = u' at *
            have hpc : u'.pc = w.pc + 1 := by rw [← hu']; exact congrArg (· + 1) u2.holds.pc
            have hh : Holds ρ u' { w with regs := w.regs.filter (·.1 != d'), pc := w.pc + 1 } := by
              refine ⟨hpc, fun r2 e2 hr2 => ?_, u2.holds.eqs, by rw [← hu']; exact u2.holds.slots⟩
              simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr2
              rw [← hu']
              show (u.setReg _ _).reg r2 = _
              rw [Ptx.State.reg_setReg_other _ _ _ _ hr2.2]
              exact u2.holds.regs _ _ hr2.1
            have hsm : Same u u' := by rw [← hu']; exact same_set _ _ _
            have h2 := u2.same hsm hh
            have hreg' : u'.reg d' = some (BitVec.ofNat 64 by0.toNat) := by
              rw [← hu']
              show (u.setReg _ _).reg d' = _
              rw [Ptx.State.reg_setReg, hd1]
              exact congrArg some (flag_reg by0)
            have s2 := flag_run (e := e) h2.code hpc hb2 hd3 hreg'
            refine ⟨_, u1.trans (.next s1 (.one s2)), ?_⟩
            rw [hv]
            refine (h2.same (same_set _ _ _) (Holds.set h2.holds (x := .k (keep p2.cls.bits _)) rfl)).put (give_ok h2.holds ?_)
            rw [hd2]
            cases (by0 != 0) <;> rfl
          · cases k
        · cases k
      · cases k
    · cases k
  · cases k

theorem store_ok {pt : Ir.Ty} {p v : Ir.Opnd} {z : Sy} (h : Rel c s0 ρ m s y) (FL : Flat c e ρ.live) (hp : Seen c.K B ρ p.uses) (hv : Seen c.K B ρ v.uses)
    (ha : (Ir.opnd F B ρ.env p).word.toNat % (c.K.T.lay (c.K.T.pointee pt)).size = 0)
    (hr : m.reach (Ir.opnd F B ρ.env p).word (c.K.T.lay (c.K.T.pointee pt)).size true = none) (k : c.store y pt p v = some z) :
    ∃ u, Solo e s u ∧ Rel c s0 ρ (m.write (Ir.opnd F B ρ.env p).word (c.K.T.store (c.K.T.pointee pt) (Ir.opnd F B ρ.env v))) u z := by
  unfold Cx.store at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨a, hpa, w, hw, k⟩ := k
  obtain ⟨q, q1, q2⟩ := ptrArg_ok (F := F) hp hpa
  rw [q1] at ha hr ⊢
  change q.toNat % _ = 0 at ha
  change m.reach q _ true = none at hr
  obtain ⟨u, u1, u2⟩ := near_ok (e := e) h FL q2 hr hw
  show ∃ u, Solo e s u ∧ Rel c s0 ρ (m.write q _) u z
  split at k
  · rename_i mt r r2 hb
    split at k
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have hreg := holds_reg u2.holds hc.2
      rw [norm_eq u2.holds.eqs, q2] at hreg
      have fin : ∀ K val Z, c.memKind (c.K.T.pointee pt) mt = some K → u.reg r2 = some val → val.toNat % 256 ^ mt.bytes = Z % 256 ^ mt.bytes →
          ∃ u', Solo e s u' ∧ Rel c s0 ρ (m.write q (Ir.cells (Ir.bytes mt.bytes Z))) u' { w with pc := w.pc + 1 } := fun K val Z hk hx hz => by
        have hs := kind_size hk
        rw [hs] at ha hr
        have hcov := reach_cover u2.ok hr (size_pos mt)
        obtain ⟨g', g1, g2⟩ := store_rel u2.mem hcov hz
        have st : Ptx.step e u = .next (Ptx.State.advance { u with glob := g' }) := by
          rw [step_at u2.code u2.holds.pc hb hc.1]
          exact st_step hreg hx ha g1
        refine ⟨_, u1.trans (.one st), u2.fn, ?_, u2.fixed, ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩, g2, ok_write u2.ok _ hcov, (live_write _ _ _).trans u2.live⟩
        have hk := u2.kept
        exact ⟨hk.fn, g2.mapped, hk.shr, hk.param, hk.locals, hk.sreg, hk.callers⟩
      split at k
      · rename_i n hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨x, hx, k⟩ := k
        split at k
        · rename_i hh
          cases k
          have hreg2 := holds_reg u2.holds hh
          rw [norm_eq u2.holds.eqs] at hreg2
          obtain ⟨Z, z1, z2⟩ := store_num (F := F) hk hv hx
          rw [z1]
          exact fin _ _ Z hk hreg2 z2
        · cases k
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨x, hx, k⟩ := k
        split at k
        · rename_i hh
          cases k
          have hreg2 := holds_reg u2.holds hh
          rw [norm_eq u2.holds.eqs] at hreg2
          obtain ⟨Z, z1, z2⟩ := store_flag (F := F) hk hv hx
          rw [z1]
          exact fin _ _ Z hk hreg2 z2
        · cases k
      · cases k
    · cases k
  · cases k

def InParam (s : Ptx.State) (name : String) (n : Nat) (v : BitVec 64) : Prop :=
  ∃ M, s.param name = some M ∧ M.load 0#64 n = some v

def RetIn (T : Ir.Types) (s : Ptx.State) (name : String) (t : Ir.Ty) (v : Ir.Val) : Prop :=
  ∃ N, T.store t v = Ir.cells (Ir.bytes (T.lay t).size N) ∧ InParam s name (T.lay t).size (BitVec.ofNat 64 (N % 256 ^ (T.lay t).size))

def RetRoom (c : Cx) (s : Ptx.State) : Prop :=
  ∀ t name, c.ret = some (t, name) → ∃ R, s.param name = some R ∧ R.fits 0#64 (c.K.T.lay t).size = true

theorem answer_ok {t : Ir.Ty} {name : String} {v : Ir.Opnd} {z : Sy} (h : Rel c s0 ρ m s y) (hv : Seen c.K B ρ v.uses)
    (room : RetRoom c s0) (hc : c.ret = some (t, name)) (k : c.answer y t name v = some z) :
    ∃ u, Solo e s u ∧ u.fn = c.fn ∧ Holds ρ u z ∧ Fixed ρ u ∧ MemRel s0.glob m u.glob ∧ u.callers = s0.callers ∧
      RetIn c.K.T u name t (Ir.opnd F B ρ.env v) := by
  unfold Cx.answer at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2⟩ := h.go (e := e) hw
  split at k
  · rename_i mt n r2 hb
    split at k
    · rename_i hc'
      rw [Bool.and_eq_true, beq_iff_eq] at hc'
      obtain ⟨hty, rfl⟩ := hc'
      obtain ⟨R, hpar, hfit⟩ := room _ _ hc
      rw [← u2.kept.param] at hpar
      have fin : ∀ K val Z, c.memKind t mt = some K → u.reg r2 = some val → c.K.T.store t (Ir.opnd F B ρ.env v) = Ir.cells (Ir.bytes mt.bytes Z) →
          val.toNat % 256 ^ mt.bytes = Z % 256 ^ mt.bytes →
          ∃ u', Solo e s u' ∧ u'.fn = c.fn ∧ Holds ρ u' { w with pc := w.pc + 1 } ∧ Fixed ρ u' ∧ MemRel s0.glob m u'.glob ∧ u'.callers = s0.callers ∧
            RetIn c.K.T u' n t (Ir.opnd F B ρ.env v) := fun K val Z hk hx hst hz => by
        have hs := kind_size hk
        rw [hs] at hfit
        have h8 : mt.bytes ≤ 8 := by cases mt <;> decide
        have hsto : R.store 0#64 mt.bytes val = some (R.put 0#64 mt.bytes val) := by unfold Ptx.Mem.store; rw [ite_eq_left hfit]
        have st : Ptx.step e u = .next (u.setParam n (R.put 0#64 mt.bytes val)).advance := by
          rw [step_at u2.code u2.holds.pc hb hty]
          exact stp_step hx hpar hsto
        refine ⟨_, u1.trans (.one st), u2.code, ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩, u2.now, u2.mem, u2.kept.callers, Z, by rw [hs]; exact hst, ?_⟩
        rw [hs]
        refine ⟨R.put 0#64 mt.bytes val, ?_, ?_⟩
        · simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam]
        · rw [Ptx.Mem.load_store h8 hsto, ← hz]
          congr 1
          apply BitVec.eq_of_toNat_eq
          unfold keep
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_mul]
      split at k
      · rename_i n' hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨x, hx, k⟩ := k
        split at k
        · rename_i hh
          cases k
          have hreg2 := holds_reg u2.holds hh
          rw [norm_eq u2.holds.eqs] at hreg2
          obtain ⟨Z, z1, z2⟩ := store_num (F := F) hk hv hx
          exact fin _ _ Z hk hreg2 z1 z2
        · cases k
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨x, hx, k⟩ := k
        split at k
        · rename_i hh
          cases k
          have hreg2 := holds_reg u2.holds hh
          rw [norm_eq u2.holds.eqs] at hreg2
          obtain ⟨Z, z1, z2⟩ := store_flag (F := F) hk hv hx
          exact fin _ _ Z hk hreg2 z1 z2
        · cases k
      · cases k
    · cases k
  · cases k

theorem back_ok (hf : s.fn = c.fn) (hh : Holds ρ s y) (hx : Fixed ρ s) (k : c.back y = true) :
    ∃ u, Solo e s u ∧ u.fetch = some (.instr none .ret) ∧ Same s u := by
  unfold Cx.back at k
  split at k
  · rename_i z hz
    rw [beq_iff_eq] at k
    obtain ⟨u, u1, u2, u3⟩ := go_ok (e := e) hf hh hx hz
    refine ⟨u, u1, ?_, u3⟩
    unfold Ptx.State.fetch Ptx.Func.fetch
    rw [u3.fn, hf, u2.pc]; exact k
  · cases k

theorem act_load {t : Ir.Ty} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {as : List Ir.Val} {fill : Ir.Raw} (h : ty = some t) :
    Ir.act F B m fill .load ty tys as = Ir.loadAt B.types m fill (as.getD 0 (.int 0)).word t := by subst h; rfl

theorem act_store {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {as : List Ir.Val} {fill : Ir.Raw} :
    Ir.act F B m fill .store ty tys as =
      Ir.storeAt B.types m (as.getD 0 (.int 0)).word (B.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) := rfl

def Landed (c : Cx) (e : Ptx.Env) (s0 s : Ptx.State) (ρ : Rho) (i : Ir.Inst) (m : Ir.Mem) (r : Option Sy) : Ir.Act → Prop
  | .val v m' => ∃ z u, r = some z ∧ Solo e s u ∧ Rel c s0 { ρ with env := ρ.env.set i.res v } m' u z
  | .trap k => ∃ z u n, Solo e s u ∧ Rel c s0 ρ m u z ∧ c.fail z.pc = c.mark i.site n ∧ kindOf n = k ∧ (c.known z && (c.mark i.site n).isSome) = true
  | .wrong _ => True
  | _ => False

theorem plain_ok {fill : Ir.Raw} {i : Ir.Inst} {r : Option Sy} (A : Axes F ρ.sr) (h : Rel c s0 ρ m s y) (hs : Seen c.K B ρ (i.args.flatMap Ir.Opnd.uses))
    (k : c.plain y i = some r) :
    Landed c e s0 s ρ i m r (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env))) := by
  unfold Cx.plain at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨l, hl, q, hq, k⟩ := k
  have ho := low_ok (F := F) (m := m) (fill := fill) A hs hl
  have ht := traps_ok (e := e) h.code h.holds h.now hq
  revert ho
  generalize Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env)) = act
  intro ho
  cases act with
  | val v m' =>
    obtain ⟨rfl, h1, h2⟩ := ho
    rw [h1] at ht
    obtain ⟨w, u, rfl, u1, u2, u3⟩ := ht
    have hu := h.same u3 u2
    simp only at k
    split at k
    · rename_i n x0 v0 hl2 hres
      rw [hl2] at h2
      obtain ⟨w0, rfl, h3⟩ := h2
      simp only [Option.map_eq_some_iff] at k
      obtain ⟨z, k, rfl⟩ := k
      refine ⟨z, u, rfl, u1, ?_⟩
      rw [hres]
      exact hu.put (learn_ok hu.holds (by rw [norm_eq hu.holds.eqs]; exact h3) k)
    · rename_i hl2 hres
      rw [hl2] at h2
      cases k
      subst h2
      refine ⟨w, u, rfl, u1, ?_⟩
      rw [hres]
      exact hu
    · cases k
  | trap k' =>
    obtain ⟨n, h1, h2⟩ := ho
    rw [h1] at ht
    obtain ⟨z, u, u1, u2, u3, u4, u5⟩ := ht
    exact ⟨z, u, n, u1, h.same u3 u2, u4, h2, u5⟩
  | wrong w => trivial
  | _ => exact ho

theorem split_ok {fill : Ir.Raw} {i : Ir.Inst} {r : Option Sy} (h : Rel c s0 ρ m s y) (hs : Seen c.K B ρ (i.args.flatMap Ir.Opnd.uses))
    (hv : Level B.types i (i.args.map (Ir.opnd F B ρ.env))) (k : c.split y i = some r) :
    Landed c e s0 s ρ i m r (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env))) := by
  have hT := hs.tab
  unfold Cx.split at k
  split at k
  · rename_i o x t a b h1 h2 h3 h4
    obtain ⟨res, op, ty, args, tys, site⟩ := i
    simp only at h1 h2 h3 h4 hs hv k ⊢
    subst h1 h2 h3 h4
    split at k
    · rename_i w op hk ho
      rw [hT] at hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨ty, hty, p, hp, q, hq, k⟩ := k
      split at k
      · cases k
      rename_i hpar
      rw [hT, Bool.not_eq_true] at hpar
      obtain ⟨u, a1, a2, a3⟩ := intArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inl hx)) hp
      obtain ⟨v, b1, b2, b3⟩ := intArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inr hx)) hq
      have ho' : o = .div ∧ op = .div ∨ o = .rem ∧ op = .rem := by
        cases o <;> simp only [reduceCtorEq, Option.some.injEq] at ho <;> subst ho
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
      simp only [List.map, a1, b1] at hv ⊢
      rw [act_arith hk hpar]
      simp only [Option.bind_eq_some_iff] at k
      obtain ⟨z, hz, k⟩ := k
      have ht := traps_ok (e := e) h.code h.holds h.now hz
      rw [signTraps_ok a2 b2 a3 b3] at ht
      by_cases v0 : v = 0
      · rw [ite_eq_left v0] at ht
        obtain ⟨z', u', u1, u2, u3, u4, u5⟩ := ht
        have : o.run ⟨true, w.bits⟩ u v = .trap .divByZero := by
          rcases ho' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [Ir.Arith.run, v0, ite_true]
        rw [this]
        exact ⟨z', u', 2, u1, h.same u3 u2, u4, rfl, u5⟩
      · rw [ite_eq_right v0] at ht
        by_cases hf : (Ir.IT.mk true w.bits).fits (u.tdiv v) = true
        · rw [ite_eq_left hf] at ht
          obtain ⟨z', u', rfl, u1, u2, u3⟩ := ht
          have hu := h.same u3 u2
          have run : o.run ⟨true, w.bits⟩ u v = .ok (if o = .div then u.tdiv v else u.tmod v) := by
            rcases ho' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Ir.Arith.run, v0, hf, Ir.IT.keep]
          rw [run]
          simp only [Option.map_eq_some_iff] at k
          obtain ⟨z2, k, rfl⟩ := k
          have lv := hv o w u v rfl (by rcases ho' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) hk rfl v0
          obtain ⟨g, g1, g2⟩ := level_div hty ho' a2 b2 a3 b3 v0 hf lv
          obtain ⟨u2', w1, w2⟩ := runs_ok (e := e) (w := .int (if o = .div then u.tdiv v else u.tmod v)) hu
            (d := .two op ty p q (regW w.bits)) ⟨g, g1, g2⟩ k
          exact ⟨z2, u2', rfl, u1.trans w1, w2⟩
        · rw [ite_eq_right hf] at ht
          obtain ⟨z', u', u1, u2, u3, u4, u5⟩ := ht
          have : o.run ⟨true, w.bits⟩ u v = .trap .overflow := by
            rcases ho' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Ir.Arith.run, v0, hf, Ir.IT.keep]
          rw [this]
          exact ⟨z', u', 1, u1, h.same u3 u2, u4, rfl, u5⟩
    · cases k
  · cases k

theorem inst_ok {fill : Ir.Raw} {i : Ir.Inst} {r : Option Sy} (A : Axes F ρ.sr) (N : Statics F e c.fn s0) (h : Rel c s0 ρ m s y) (FL : Flat c e ρ.live) (hs : Seen c.K B ρ (i.args.flatMap Ir.Opnd.uses))
    (he : Even B.types i (i.args.map (Ir.opnd F B ρ.env))) (hc : Calm F B.types i (i.args.map (Ir.opnd F B ρ.env)))
    (hv : Level B.types i (i.args.map (Ir.opnd F B ρ.env))) (k : c.inst y i = some r) :
    Landed c e s0 s ρ i m r (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env))) := by
  unfold Cx.inst at k
  split at k
  · rename_i x t p h1 h2 h3 h4
    obtain ⟨res, op, ty, args, tys', site⟩ := i
    simp only at h1 h2 h3 h4 hs he ⊢
    subst h1 h2 h3 h4
    simp only [Option.map_eq_some_iff] at k
    obtain ⟨z, k, rfl⟩ := k
    rw [act_load rfl]
    unfold Ir.loadAt
    have hp : Seen c.K B ρ p.uses := hs.of (fun x hx => by simp; exact hx)
    rw [← hs.tab] at he ⊢
    split
    · trivial
    · rename_i hr
      obtain ⟨u, u1, u2⟩ := load_ok (e := e) (F := F) (fill := fill) h FL hp (he.1 rfl) hr k
      exact ⟨z, u, rfl, u1, u2⟩
  · rename_i p v pt tl h1 h2 h4 h5
    obtain ⟨res, op, ty, args, tys', site⟩ := i
    simp only at h1 h2 h4 h5 hs he ⊢
    subst h1 h2 h4 h5
    simp only [Option.map_eq_some_iff] at k
    obtain ⟨z, k, rfl⟩ := k
    rw [act_store]
    unfold Ir.storeAt
    have hp : Seen c.K B ρ p.uses := hs.of (fun x hx => by simp; exact .inl hx)
    have hv : Seen c.K B ρ v.uses := hs.of (fun x hx => by simp; exact .inr hx)
    rw [← hs.tab] at he ⊢
    split
    · trivial
    · rename_i hr
      obtain ⟨u, u1, u2⟩ := store_ok (e := e) (F := F) h FL hp hv (he.2 rfl) hr k
      exact ⟨z, u, rfl, u1, u2⟩
  · split at k
    · rename_i z hz
      cases k
      obtain ⟨x, w, u, hx, w1, w2, w3⟩ := real_ok (e := e) (F := F) (fill := fill) h hs hc hz
      rw [w1]
      refine ⟨z, u, rfl, w2, ?_⟩
      rw [hx]
      exact w3
    · split at k
      · rename_i r' hr
        cases k
        exact split_ok h hs hv hr
      · split at k
        · rename_i z hz
          cases k
          obtain ⟨x, w, u, hx, w1, w2, w3⟩ := global_ok (B := B) (fill := fill) N h hz (i.args.map (Ir.opnd F B ρ.env))
          rw [w1]
          refine ⟨z, u, rfl, w2, ?_⟩
          rw [hx]
          exact w3
        · exact plain_ok A h hs k

end PtxLeaf

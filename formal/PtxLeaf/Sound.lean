import PtxLeaf.Entry
import PtxLeaf.Infer
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def noSlots (b : Ir.Block) : Bool := (b.insts.toList.takeWhile (·.op == .slot)).isEmpty

def accept (M : Ir.Module) (f : Nat) (fn : Func) (g : Guess) : Bool :=
  match M.body? f with
  | none => false
  | some bs =>
    let c := mkCx M bs fn g
    match bs[0]? with
    | none => false
    | some b0 =>
      decide (fn.head.kind = .entry) && decide (b0.params.map (·.1)).Nodup && noSlots b0 && c.live 0 && !g.prog && g.ret.isNone &&
      c.open_ b0 g.shared && (g.fails.isEmpty || g.shared) && (!g.shared || flagged fn) && (g.fails.all fun p => c.cold p.1 p.2) && c.body

def acceptFunc (M : Ir.Module) (f : Nat) (fn : Func) (trap : String) (g : Guess) : Bool :=
  match M.body? f with
  | none => false
  | some bs =>
    let c := mkCx M bs fn g
    match bs[0]? with
    | none => false
    | some b0 =>
      decide (fn.head.kind = .func) && decide (b0.params.map (·.1)).Nodup && noSlots b0 && c.live 0 && g.prog &&
      (match g.ret with
        | none => true
        | some (t, n) => match fn.head.rets with
          | [d] => decide (d.name = n ∧ (M.head? f).bind (·.ret) = some t ∧ d.bytes = (M.tab.types.lay t).size ∧ Sized M.tab.types t d)
          | _ => false) &&
      c.enter b0 && (g.fails.all fun p => c.tell trap p.1 p.2) && c.body

def check (M : Ir.Module) (f : Nat) (fn : Func) : Bool :=
  match M.body? f with
  | none => false
  | some bs => match Infer.guess M bs fn with
    | none => false
    | some g => accept M f fn g

def checkFunc (M : Ir.Module) (f : Nat) (fn : Func) (trap : String) : Bool :=
  match M.body? f with
  | none => false
  | some bs => acceptFunc M f fn trap (Infer.guessFunc M f bs fn)

variable {ρ : Rho} {s t : Ptx.State} {e : Ptx.Env}

theorem bind_skip (x : Nat) : ∀ (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Val) (env : Ir.Env), x ∉ ps.map (·.1) →
    (Ir.bind ps as env).val x = env.val x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | (p, t) :: ps, a :: as, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (Ir.bind ps as (env.insert p a)).val x = _
    rw [bind_skip x ps as _ h.2, val_insert, ite_eq_right (Ne.symm h.1)]

theorem bind_at : ∀ (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Val) (env : Ir.Env) (i x t : Nat) (v : Ir.Val), (ps.map (·.1)).Nodup →
    ps[i]? = some (x, t) → as[i]? = some v → (Ir.bind ps as env).val x = v
  | [], _, _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, h => by cases h
  | (p, t') :: ps, a :: as, env, 0, x, t, v, hn, h1, h2 => by
    cases h1; cases h2
    simp only [List.map_cons, List.nodup_cons] at hn
    show (Ir.bind ps as (env.insert p a)).val p = a
    rw [bind_skip p ps as _ hn.1, val_insert, ite_eq_left rfl]
  | (p, t') :: ps, a :: as, env, i + 1, x, t, v, hn, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hn
    exact bind_at ps as (env.insert p a) i x t v hn.2 h1 h2

def quiet (F : Ir.Fixed) : Ir.World where
  toFixed := F
  outside := fun _ _ _ _ _ _ => False
  less := fun h _ => h.elim
  slots := fun h => h.elim
  ok := fun h _ => h.elim

def Reach (F : Ir.Fixed) (M : Ir.Module) (st st' : Ir.State) : Prop := ∃ tr, Ir.Runs (quiet F) M st tr st'

def Ends (F : Ir.Fixed) (M : Ir.Module) (st : Ir.State) (en : Ir.End) : Prop := ∃ tr, Ir.Ends (quiet F) M st tr en

theorem run_ok {c : Cx} {M : Ir.Module} {f : Nat} {s0 : Ptx.State} {F : Ir.Fixed} (L : Link c M f) (hc : RetRoom c s0) (FL : Flat c e ρ.live) (A : Axes F ρ.sr) (N : Statics F e c.fn s0) {st st' : Ir.State}
    {tr : List Ir.Event} (hr : Ir.Runs (quiet F) M st tr st') : ∀ {s : Ptx.State}, Sim c s0 f ρ st s →
    (∀ x, Reach F M st x → Tidy M F x) → ∃ t, Solo e s t ∧ Sim c s0 f ρ st' t := by
  induction hr with
  | here => intro s S _; exact ⟨s, .here s, S⟩
  | @more a tr b tr' d h r ih =>
    intro s S T
    cases h with
    | silent h =>
      rename_i ch
      have := sim_step (e := e) (F := F) (ch := ch) L hc FL A N S (T a ⟨_, .here a⟩)
      rw [show Ir.step F M ch a = .next b from h] at this
      obtain ⟨u, u1, u2⟩ := this
      obtain ⟨t, t1, t2⟩ := ih u2 fun x hx => T x (by
        obtain ⟨tr2, hx⟩ := hx
        exact ⟨_, .more (.silent (c := ch) h) hx⟩)
      exact ⟨t, u1.trans t1, t2⟩
    | outside h o => exact o.elim

structure Start (M : Ir.Module) (m : Ir.Mem) (as : List Ir.Val) (fn : Func) (e : Ptx.Env) (err seq flag cur : BitVec 64) (sr : SReg → BitVec 64)
    (b : BitVec 64) (s : Ptx.State) : Prop where
  code : s.fn = fn
  pc : s.pc = 0
  callers : s.callers = []
  sreg : ∀ r, r.volatile = false → s.sreg r = some (sr r)
  args : ∀ (f : Nat) (bs : Array Ir.Block) (b0 : Ir.Block) (i x t : Nat) (v : Ir.Val) (p : Ptx.ParamDecl), M.body? f = some bs → bs[0]? = some b0 →
    fn.head.params.length = b0.params.length + 2 → b0.params[i]? = some (x, t) → as[i]? = some v → fn.head.params[i]? = some p →
    Sized M.tab.types t p → ArgIn M.tab.types s p.name t v
  errIn : ∀ p, fn.head.params[fn.head.params.length - 2]? = some p → Long p → InParam s p.name 8 err
  seqIn : ∀ p, fn.head.params[fn.head.params.length - 1]? = some p → Long p → InParam s p.name 8 seq
  pass : err = 0#64 ∨ (keep 32 seq ≠ 0xffffffff#64 ∧ (keep 32 flag = 0xffffffff#64 ∨ keep 32 flag = keep 32 seq))
  record : err ≠ 0#64 → err.toNat % 8 = 0 ∧ err.toNat + 12 ≤ 2 ^ 64 ∧ s.glob.load err 8 = some cur ∧ s.glob.load (err + 8#64) 4 = some flag ∧
    ∀ k, k < 12 → ¬Cover m (err + BitVec.ofNat 64 k)
  shared : flagged fn = true → Shared e s b
  vars : Room fn s
  mem : ∀ a, Cover m a → s.glob.mapped a = true ∧ ∃ x : UInt8, m.byte a = some x ∧ s.glob.byte a = some x.toBitVec

theorem enter_start {M : Ir.Module} {f : Nat} {bs : Array Ir.Block} {b0 : Ir.Block} {ch : Ir.Choice} {as : List Ir.Val} {m : Ir.Mem} {st : Ir.State}
    (hbs : M.body? f = some bs) (hb0 : bs[0]? = some b0) (hns : noSlots b0 = true) (hs : Ir.start M ch f as m = some st) :
    st = ⟨[⟨f, 0, 0, Ir.bind b0.params as ∅, [], .none⟩], m⟩ ∧ b0.params.length ≤ as.length := by
  have hblk : M.block? f 0 = some b0 := by unfold Ir.Module.block?; rw [hbs]; exact hb0
  unfold Ir.start Ir.enter at hs
  rw [hblk] at hs
  simp only at hs
  have hlay : Ir.slotLays M.tab.types b0 = [] := by
    unfold Ir.slotLays
    unfold noSlots at hns
    rw [List.isEmpty_iff] at hns
    rw [hns]; rfl
  rw [hlay] at hs
  by_cases hl : as.length < b0.params.length
  · rw [ite_eq_left hl] at hs; cases hs
  · rw [ite_eq_right hl] at hs
    cases hsl : ch.slots with
    | nil =>
      rw [hsl] at hs
      simp only [Ir.place] at hs
      cases hs
      exact ⟨rfl, Nat.le_of_not_lt hl⟩
    | cons a tl => rw [hsl] at hs; simp [Ir.place] at hs

theorem through {c : Cx} {M : Ir.Module} {f : Nat} {F : Ir.Fixed} (L : Link c M f) {b0 : Ir.Block} (hb0 : c.blocks[0]? = some b0) (hlive : c.live 0 = true)
    {m : Ir.Mem} (hm : m.Ok) {u : Ptx.State} {z : Sy} (u2 : Lite c ρ u z) (u5 : c.start 0 = some z.pc) (u7 : z.slots = c.slots) (u6 : ∀ p ∈ c.inv 0, z.holds p.1 p.2 = true)
    (hlv : m.live = ρ.live) (hmem : ∀ a, Cover m a → u.glob.mapped a = true ∧ ∃ x : UInt8, m.byte a = some x ∧ u.glob.byte a = some x.toBitVec)
    (room : RetRoom c u) (FL : Flat c e ρ.live) (A : Axes F ρ.sr) (N : Statics F e c.fn u) (T : ∀ x, Reach F M ⟨[⟨f, 0, 0, ρ.env, [], .none⟩], m⟩ x → Tidy M F x) {en : Ir.End}
    (he : Ends F M ⟨[⟨f, 0, 0, ρ.env, [], .none⟩], m⟩ en) : ∃ w, Solo e u w ∧ Result c e u w ρ en := by
  have hbk : c.block 0 = true := by
    have := L.good
    unfold Cx.body at this
    rw [List.all_eq_true] at this
    have hlt : 0 < c.blocks.size := by
      rw [Array.getElem?_eq_some_iff] at hb0; exact hb0.1
    have := this 0 (List.mem_range.mpr hlt)
    rw [hlive] at this
    simpa using this
  unfold Cx.block at hbk
  rw [u5, hb0] at hbk
  simp only [Bool.and_eq_true] at hbk
  obtain ⟨hl, hrun⟩ := hbk
  split at hl
  · rename_i l hlab
    have stp := label_step (e := e) (s := u) (l := l) u2.fn (by rw [u2.holds.pc]; exact hlab)
    have S0 : Sim c u f ρ ⟨[⟨f, 0, 0, ρ.env, [], .none⟩], m⟩ u.advance := by
      refine .mk (b := b0) (y := ⟨z.pc + 1, c.inv 0, [], c.slots⟩) rfl rfl hb0 hrun ?_
      refine ⟨u2.fn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, u2.fixed, ⟨congrArg (· + 1) u2.holds.pc, fun r x hx => ?_, fun a b hab => (List.not_mem_nil hab).elim, fun q x hq => u2.holds.slots q x (u7 ▸ hq)⟩, ?_, hm, hlv⟩
      · exact holds_reg u2.holds (u6 (r, x) hx)
      · exact ⟨rfl, fun a ha => hmem a ha, fun a _ => rfl⟩
    obtain ⟨tr, st', c', hr, hend⟩ := he
    obtain ⟨w, w1, w2⟩ := run_ok (e := e) L room FL A (N.same rfl) hr S0 T
    have fin := sim_step (e := e) (F := F) (ch := c') L room FL A (N.same rfl) w2 (T st' ⟨tr, hr⟩)
    rw [show Ir.step F M c' st' = .fin en from hend] at fin
    exact ⟨w, .next stp w1, fin⟩
  · cases hl

def key (sr : SReg → BitVec 64) (code : Nat) : BitVec 64 := (keyE code).eval ⟨∅, fun _ => 0#64, sr, []⟩

theorem key_eval (ρ : Rho) (code : Nat) : (keyE code).eval ρ = key ρ.sr code := rfl

def Agrees (e : Ptx.Env) (s : Ptx.State) (err seq cur : BitVec 64) (sr : SReg → BitVec 64) (b : BitVec 64) : Ir.End → Prop
  | .ret v m => v = none ∧ ∃ t, Solo e s t ∧ Ptx.step e t = .ret t ∧ MemRel s.glob m t.glob
  | .trap k site m => ∃ t g n, Solo e s t ∧ Ptx.step e t = .exit t ∧ MemRel s.glob m g ∧ n < 4 ∧ kindOf n = k ∧ codeOf site n < 2 ^ 24 ∧
      Told g t.glob err seq cur (key sr (codeOf site n)) ∧ t.shr.load b 4 = some 1#64
  | .wrong _ => True

theorem mkCx_link {M : Ir.Module} {f : Nat} {bs : Array Ir.Block} {fn : Func} {g : Guess} (hb : M.body? f = some bs)
    (hg : (mkCx M bs fn g).body = true) : Link (mkCx M bs fn g) M f :=
  ⟨rfl, hb, fun x t h => by unfold Ir.Module.tyOf; rw [hb]; exact h, hg⟩

theorem lookup_mem {l : List (Nat × Nat)} {a b : Nat} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i hx; cases h; rw [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem accept_sound {M : Ir.Module} {f : Nat} {fn : Func} {g : Guess} (hacc : accept M f fn g = true)
    {F : Ir.Fixed} {ch : Ir.Choice} {as : List Ir.Val} {m : Ir.Mem} {st : Ir.State} (hm : m.Ok) (hs : Ir.start M ch f as m = some st)
    (T : ∀ x, Reach F M st x → Tidy M F x) {err seq flag cur b : BitVec 64} {sr : SReg → BitVec 64} {s : Ptx.State} (A : Axes F sr) (N : Statics F e fn s)
    (S : Start M m as fn e err seq flag cur sr b s) {en : Ir.End} (he : Ends F M st en) : Agrees e s err seq cur sr b en := by
  unfold accept at hacc
  split at hacc
  · cases hacc
  rename_i bs hbs
  simp only at hacc
  split at hacc
  · cases hacc
  rename_i b0 hb0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hnd⟩, hns⟩, hlive⟩, hprog⟩, hret⟩, hopen⟩, hsh⟩, hflag⟩, hcold⟩, hbody⟩ := hacc
  rw [Bool.not_eq_true'] at hprog
  rw [Option.isNone_iff_eq_none] at hret
  generalize hcx : mkCx M bs fn g = c at *
  have L : Link c M f := hcx ▸ mkCx_link hbs (hcx ▸ hbody)
  have hfn : c.fn = fn := by rw [← hcx]; rfl
  have hblocks : c.blocks = bs := by rw [← hcx]; rfl
  have hcp : c.prog = false := by rw [← hcx]; exact hprog
  have hcr : c.ret = none := by rw [← hcx]; exact hret
  have hK : c.K.T = M.tab.types := L.tab
  obtain ⟨rfl, hlen⟩ := enter_start hbs hb0 hns hs
  let ρ : Rho := ⟨Ir.bind b0.params as ∅, fun i => match i with | 0 => err | 1 => seq | 2 => flag | _ => cur, sr, m.live⟩
  have hnames : fn.head.params.length = b0.params.length + 2 := by
    have h := hopen
    unfold Cx.open_ at h
    rw [beq_iff_eq] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h, _⟩ := h
    unfold Cx.gate at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h, _⟩ := h
    unfold Cx.names at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · rename_i hc; rw [← hfn]; exact hc.1
    · cases h
  have hargs : ∀ (i x t : Nat) (p : Ptx.ParamDecl), b0.params[i]? = some (x, t) → c.fn.head.params[i]? = some p →
      Sized c.K.T t p → ArgIn c.K.T s p.name t (ρ.env.val x) := fun i x t p h1 h2 hz => by
    have hi : i < as.length := by
      have : i < b0.params.length := by
        rw [List.getElem?_eq_some_iff] at h1; exact h1.1
      omega
    have h3 : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have : ρ.env.val x = as[i] := bind_at _ _ _ i x t _ hnd h1 h3
    rw [this, hK]
    exact S.args f bs b0 i x t _ p hbs hb0 hnames h1 h3 (by rw [← hfn]; exact h2) (hK ▸ hz)
  have LA : Launch c b0.params as ρ s := by
    refine ⟨S.code.trans hfn.symm, S.pc, S.callers, S.sreg, fun i x t v p h1 h2 h3 hz => ?_, fun p hp => S.errIn p ?_, fun p hp => S.seqIn p ?_, S.pass⟩
    · rw [hK]; exact S.args f bs b0 i x t v p hbs hb0 hnames h1 h2 (by rw [← hfn]; exact h3) (hK ▸ hz)
    · rw [hnames]; rw [hfn] at hp; exact hp
    · rw [hnames]; rw [hfn] at hp; exact hp
  have R : ρ.par 0 ≠ 0#64 → Rec ρ s.glob := fun h => by
    obtain ⟨r1, r2, r3, r4, r5⟩ := S.record h
    exact ⟨r1, r2, r3, r4, r5⟩
  obtain ⟨u, g', z, u1, u2, u3, u4, u5, u7, u6⟩ := Lite.start (e := e) (b := b) LA hopen R (fun h => S.shared (by rw [h] at hflag; exact hflag)) (hfn ▸ S.vars) hargs
  have hglob : u.glob = s.glob := u3.glob
  obtain ⟨w, w1, fin⟩ := through (e := e) (F := F) (ρ := ρ) L (by rw [hblocks]; exact hb0) hlive hm u2 u5 u7 u6 rfl
    (fun a ha => by rw [hglob]; exact S.mem a ha) (fun t n h => by rw [hcr] at h; cases h) (fun h => by rw [hcp] at h; cases h) A (hfn ▸ N.same u3.locals) T he
  have pre : Solo e s w := u1.trans w1
  cases en with
  | ret v m' =>
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := fin
    have hv : v = none := by
      cases v with
      | none => rfl
      | some v => obtain ⟨_, _, h, _⟩ := x5 v rfl; rw [hcr] at h; cases h
    refine ⟨hv, x, pre.trans x1, ?_, hglob ▸ x3⟩
    unfold Ptx.step
    rw [x2]
    simp only [Ptx.exec, Ptx.Instr.typed, ite_true, Ptx.run, x4, u3.callers, S.callers, List.isEmpty_nil]
  | trap k site m' =>
    obtain ⟨env, x, z', n, x1, x2, x3, x4, x5⟩ := fin
    rw [Bool.and_eq_true] at x5
    obtain ⟨x5, x6⟩ := x5
    unfold Cx.mark at x3 x6
    simp only [hcp, Bool.false_eq_true, ite_false] at x3 x6
    have x6 : n < 4 := by
      by_cases h : n < 4
      · exact h
      · rw [ite_eq_right h] at x6; cases x6
    rw [ite_eq_left x6] at x3
    unfold Cx.known at x5
    rw [hcp, Bool.false_or] at x5
    have hfail : g.fails.lookup z'.pc = some (codeOf site n) := by rw [← hcx] at x3; exact x3
    have hmem := lookup_mem hfail
    have hck : c.cold z'.pc (codeOf site n) = true := by
      rw [List.all_eq_true] at hcold
      exact hcold _ hmem
    have hshared : g.shared = true := by
      rw [Bool.or_eq_true] at hsh
      rcases hsh with h | h
      · rw [List.isEmpty_iff] at h; rw [h] at hmem; cases hmem
      · exact h
    have hR : (ρ.at env).par 0 ≠ 0#64 → Rec (ρ.at env) u.glob := fun h => by
      have := R h
      rw [hglob]
      exact ⟨this.aligned, this.room, this.word, this.seen, this.apart⟩
    have hS : Shared e x b := (u4 hshared).same x2.kept.locals x2.kept.shr
    obtain ⟨y1, x', y2, y3, y4, y5⟩ := cold_run (e := e) (g0 := u.glob) ⟨x2.code, x2.now, x2.holds⟩ x5 rfl hck x2.mem x2.live hR hS
    exact ⟨x', x.glob, n, pre.trans (x1.trans y2), y3, hglob ▸ x2.mem, x6, x4, y1, y4, y5⟩
  | wrong w => trivial

theorem check_sound {M : Ir.Module} {f : Nat} {fn : Func} (hc : check M f fn = true)
    {F : Ir.Fixed} {ch : Ir.Choice} {as : List Ir.Val} {m : Ir.Mem} {st : Ir.State} (hm : m.Ok) (hs : Ir.start M ch f as m = some st)
    (T : ∀ x, Reach F M st x → Tidy M F x) {err seq flag cur b : BitVec 64} {sr : SReg → BitVec 64} {s : Ptx.State} (A : Axes F sr) (N : Statics F e fn s)
    (S : Start M m as fn e err seq flag cur sr b s) {en : Ir.End} (he : Ends F M st en) : Agrees e s err seq cur sr b en := by
  unfold check at hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  exact accept_sound hc hm hs T A N S he

structure Called (M : Ir.Module) (m : Ir.Mem) (as : List Ir.Val) (fn : Func) (e : Ptx.Env) (sr : SReg → BitVec 64) (s : Ptx.State) : Prop where
  code : s.fn = fn
  pc : s.pc = 0
  sreg : ∀ r, r.volatile = false → s.sreg r = some (sr r)
  args : ∀ (f : Nat) (bs : Array Ir.Block) (b0 : Ir.Block) (i x t : Nat) (v : Ir.Val) (p : Ptx.ParamDecl), M.body? f = some bs → bs[0]? = some b0 →
    fn.head.params.length = b0.params.length → b0.params[i]? = some (x, t) → as[i]? = some v → fn.head.params[i]? = some p →
    Sized M.tab.types t p → ArgIn M.tab.types s p.name t v
  vars : Room fn s
  room : ∀ d, d ∈ fn.head.rets → ∃ R, s.param d.name = some R ∧ R.fits 0#64 d.bytes = true
  mem : ∀ a, Cover m a → s.glob.mapped a = true ∧ ∃ x : UInt8, m.byte a = some x ∧ s.glob.byte a = some x.toBitVec
  flat : ∀ a, Cover m a → Plain e a

def Answers (M : Ir.Module) (f : Nat) (e : Ptx.Env) (trap : String) (s : Ptx.State) : Ir.End → Prop
  | .ret v m => ∃ t, Solo e s t ∧ t.fetch = some (.instr none .ret) ∧ t.callers = s.callers ∧ MemRel s.glob m t.glob ∧
      ∀ w, v = some w → ∃ ty d, (M.head? f).bind (·.ret) = some ty ∧ s.fn.head.rets = [d] ∧ RetIn M.tab.types t d.name ty w
  | .trap k site m => ∃ t p q, Solo e s t ∧ Ptx.step e t = .ask (.call trap [p, q] none) t ∧ t.callers = s.callers ∧ MemRel s.glob m t.glob ∧
      InParam t p 4 (BitVec.ofNat 64 (trapNo k)) ∧ InParam t q 4 (BitVec.ofNat 64 (site.getD 0x3fffff))
  | .wrong _ => True

theorem acceptFunc_sound {M : Ir.Module} {f : Nat} {fn : Func} {trap : String} {g : Guess} (hacc : acceptFunc M f fn trap g = true)
    {F : Ir.Fixed} {ch : Ir.Choice} {as : List Ir.Val} {m : Ir.Mem} {st : Ir.State} (hm : m.Ok) (hs : Ir.start M ch f as m = some st)
    (T : ∀ x, Reach F M st x → Tidy M F x) {sr : SReg → BitVec 64} {s : Ptx.State} (A : Axes F sr) (N : Statics F e fn s) (S : Called M m as fn e sr s) {en : Ir.End} (he : Ends F M st en) :
    Answers M f e trap s en := by
  unfold acceptFunc at hacc
  split at hacc
  · cases hacc
  rename_i bs hbs
  simp only at hacc
  split at hacc
  · cases hacc
  rename_i b0 hb0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hnd⟩, hns⟩, hlive⟩, hprog⟩, hret⟩, hopen⟩, hcold⟩, hbody⟩ := hacc
  generalize hcx : mkCx M bs fn g = c at *
  have L : Link c M f := hcx ▸ mkCx_link hbs (hcx ▸ hbody)
  have hfn : c.fn = fn := by rw [← hcx]; rfl
  have hblocks : c.blocks = bs := by rw [← hcx]; rfl
  have hcr : c.ret = g.ret := by rw [← hcx]; rfl
  have hcp : c.prog = true := by rw [← hcx]; exact hprog
  have hK : c.K.T = M.tab.types := L.tab
  obtain ⟨rfl, hlen⟩ := enter_start hbs hb0 hns hs
  have hrets : ∀ t n, c.ret = some (t, n) → ∃ d, fn.head.rets = [d] ∧ d.name = n ∧ (M.head? f).bind (·.ret) = some t ∧ d.bytes = (M.tab.types.lay t).size := fun t n h => by
    rw [hcr] at h
    rw [h] at hret
    simp only at hret
    split at hret
    · rename_i d hd
      rw [decide_eq_true_eq] at hret
      exact ⟨d, hd, hret.1, hret.2.1, hret.2.2.1⟩
    · cases hret
  let ρ : Rho := ⟨Ir.bind b0.params as ∅, fun _ => 0#64, sr, m.live⟩
  have hnames : fn.head.params.length = b0.params.length := by
    have h := hopen
    unfold Cx.enter at h
    rw [beq_iff_eq] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, _, _, _, ⟨⟨h, _⟩, _⟩, _⟩ := h
    rw [← hfn]; exact h
  have hargs : ∀ (i x t : Nat) (p : Ptx.ParamDecl), b0.params[i]? = some (x, t) → c.fn.head.params[i]? = some p →
      Sized c.K.T t p → ArgIn c.K.T s p.name t (ρ.env.val x) := fun i x t p h1 h2 hz => by
    have hi : i < as.length := by
      have : i < b0.params.length := by
        rw [List.getElem?_eq_some_iff] at h1; exact h1.1
      omega
    have h3 : as[i]? = some as[i] := List.getElem?_eq_getElem hi
    have : ρ.env.val x = as[i] := bind_at _ _ _ i x t _ hnd h1 h3
    rw [this, hK]
    exact S.args f bs b0 i x t _ p hbs hb0 hnames h1 h3 (by rw [← hfn]; exact h2) (hK ▸ hz)
  have L0 : Lite c ρ s ⟨0, [], [], []⟩ :=
    ⟨S.code.trans hfn.symm, S.sreg, ⟨S.pc, fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩⟩
  obtain ⟨u, z, u1, u2, u3, u5, u7, u6⟩ := enter_run (e := e) L0 hopen (hfn ▸ S.vars) hargs
  have hglob : u.glob = s.glob := u3.glob
  have room : RetRoom c u := fun t n h => by
    obtain ⟨d, d1, d2, d3, d4⟩ := hrets t n h
    obtain ⟨R, r1, r2⟩ := S.room d (by rw [d1]; exact List.mem_cons_self)
    exact ⟨R, by rw [u3.param, ← d2]; exact r1, by rw [hK, ← d4]; exact r2⟩
  obtain ⟨w, w1, fin⟩ := through (e := e) (F := F) (ρ := ρ) L (by rw [hblocks]; exact hb0) hlive hm u2 u5 u7 u6 rfl
    (fun a ha => by rw [hglob]; exact S.mem a ha) room (fun _ a ha => S.flat a ha) A (hfn ▸ N.same u3.locals) T he
  have pre : Solo e s w := u1.trans w1
  cases en with
  | ret v m' =>
    obtain ⟨x, x1, x2, x3, x4, x5⟩ := fin
    refine ⟨x, pre.trans x1, x2, x4.trans u3.callers, hglob ▸ x3, fun v' hv => ?_⟩
    obtain ⟨t, n, h1, h2⟩ := x5 v' hv
    obtain ⟨d, d1, d2, d3, d4⟩ := hrets t n h1
    exact ⟨t, d, d3, by rw [S.code]; exact d1, by rw [d2, ← hK]; exact h2⟩
  | trap k site m' =>
    obtain ⟨env, x, z', n, x1, x2, x3, x4, x5⟩ := fin
    unfold Cx.mark at x3
    simp only [hcp, ite_true, x4] at x3
    have hfail : g.fails.lookup z'.pc = some (callOf site k) := by rw [← hcx] at x3; exact x3
    have hmem := lookup_mem hfail
    have hck : c.tell trap z'.pc (callOf site k) = true := by
      rw [List.all_eq_true] at hcold
      exact hcold _ hmem
    obtain ⟨x', p, q, y2, y3, y4, y5, y6, y7⟩ := tell_run (e := e) ⟨x2.code, x2.now, x2.holds⟩ rfl hck
    have hk : trapNo k < 16 := by cases k <;> decide
    have e1 : callOf site k % 16 = trapNo k := by unfold callOf; omega
    have e2 : callOf site k / 16 = site.getD 0x3fffff := by unfold callOf; omega
    rw [e1] at y6
    rw [e2] at y7
    exact ⟨x', p, q, pre.trans (x1.trans y2), y3, y5.trans (x2.kept.callers.trans u3.callers), by rw [y4]; exact hglob ▸ x2.mem, y6, y7⟩
  | wrong w => trivial

theorem checkFunc_sound {M : Ir.Module} {f : Nat} {fn : Func} {trap : String} (hc : checkFunc M f fn trap = true)
    {F : Ir.Fixed} {ch : Ir.Choice} {as : List Ir.Val} {m : Ir.Mem} {st : Ir.State} (hm : m.Ok) (hs : Ir.start M ch f as m = some st)
    (T : ∀ x, Reach F M st x → Tidy M F x) {sr : SReg → BitVec 64} {s : Ptx.State} (A : Axes F sr) (N : Statics F e fn s) (S : Called M m as fn e sr s) {en : Ir.End} (he : Ends F M st en) :
    Answers M f e trap s en := by
  unfold checkFunc at hc
  split at hc
  · cases hc
  exact acceptFunc_sound hc hm hs T A N S he

end PtxLeaf

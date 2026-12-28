import PtxThreads.Local

namespace PtxThreads.Kernel

open Ptx

theorem place_space {e : Env} {s : State} {sp sp' : Space} {a : Addr} {n : Nat} {w : BitVec 64}
    (h : place e s sp a n = .ok (.space sp' w)) : sp' = sp := by
  unfold place at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h <;> cases h
        rfl

theorem place_param {e : Env} {s : State} {sp : Space} {a : Addr} {n : Nat} {p : String} {w : BitVec 64}
    (h : place e s sp a n = .ok (.param p w)) : sp = .param := by
  unfold place at h
  split at h
  · cases h
  · split at h
    · rfl
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h <;> cases h

theorem mem_pick {e : Env} {t : Thread} {c : Common} {sp : Space} (h : common sp = true) (w : BitVec 64) :
    (Place.space sp w).mem e (on t c) = some (pick sp c) := by
  cases sp <;> first | rfl | cases h

theorem write_place {t : Thread} {c : Common} {sp : Space} (h : common sp = true) (w : BitVec 64) (m : Mem) :
    (Place.space sp w).write (on t c) m = some (on t (place_ sp c m)) := by
  cases sp <;> first | rfl | cases h

theorem ld_common {e : Env} {t : Thread} {c : Common} {sp : Space} {ty : Ty} {ds : List Reg} {a : Addr} {w : BitVec 64}
    (hp : place e (on t c) sp a (ty.bytes * ds.length) = .ok (.space sp w)) (h : common sp = true) :
    execLd e (on t c) sp ty ds a = match loads (pick sp c) ty w ds.length with
      | none => .stuck (.noByte sp w)
      | some vs => .next (setRegs (on t c) ds vs).advance := by
  unfold execLd
  rw [hp]
  simp only [mem_pick h, Place.addr, Place.why]
  cases loads (pick sp c) ty w ds.length <;> rfl

theorem st_common {e : Env} {t : Thread} {c : Common} {sp : Space} {ty : Ty} {a : Addr} {os : List Opnd}
    {vs : List (BitVec 64)} {w : BitVec 64} (ho : opnds e (on t c) ty os = some vs)
    (hp : place e (on t c) sp a (ty.bytes * vs.length) = .ok (.space sp w)) (h : common sp = true) :
    execSt e (on t c) sp ty a os = match stores (pick sp c) ty w vs with
      | none => .stuck (.noByte sp w)
      | some m => .next (on t (place_ sp c m)).advance := by
  unfold execSt
  rw [ho]
  simp only [hp, mem_pick h, Place.addr, Place.why]
  cases stores (pick sp c) ty w vs with
  | none => rfl
  | some m => simp only [write_place h]

theorem opnds_length {e : Env} {s : State} {ty : Ty} : ∀ {os : List Opnd} {vs : List (BitVec 64)},
    opnds e s ty os = some vs → vs.length = os.length
  | [], vs, h => by cases h; rfl
  | o :: os, vs, h => by
    simp only [opnds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, vs', h', h⟩ := h
    cases h
    simp [opnds_length h']

theorem ld_quiet {e : Env} {t : Thread} {c c' : Common} {o : Option Order} {sp : Space} {ty : Ty} {ds : List Reg} {a : Addr}
    (h : access e (on t c) (.ld o sp ty ds a) = none) :
    execLd e (on t c') sp ty ds a = swap c' (execLd e (on t c) sp ty ds a) := by
  unfold execLd
  rw [place_on e t c c']
  simp only [access] at h
  cases hp : place e (on t c) sp a (ty.bytes * ds.length) with
  | error w => rfl
  | ok p =>
    have hm : p.mem e (on t c') = p.mem e (on t c) := by
      cases p with
      | param n w => rfl
      | space sp' w =>
        rw [hp] at h
        cases place_space hp
        cases sp <;> first | rfl | cases h
    simp only [hm]
    cases p.mem e (on t c) with
    | none => rfl
    | some m =>
      simp only []
      cases loads m ty p.addr ds.length with
      | none => rfl
      | some vs => simp only [setRegs_on t c c']; rfl

theorem st_quiet {e : Env} {t : Thread} {c c' : Common} {o : Option Order} {sp : Space} {ty : Ty} {os : List Opnd} {a : Addr}
    (h : access e (on t c) (.st o sp ty a os) = none) :
    execSt e (on t c') sp ty a os = swap c' (execSt e (on t c) sp ty a os) := by
  unfold execSt
  rw [opnds_on e t c c']
  cases ho : opnds e (on t c) ty os with
  | none => rfl
  | some vs =>
    simp only [place_on e t c c']
    simp only [access] at h
    rw [← opnds_length ho] at h
    cases hp : place e (on t c) sp a (ty.bytes * vs.length) with
    | error w => rfl
    | ok p =>
      have hm : p.mem e (on t c') = p.mem e (on t c) := by
        cases p with
        | param n w => rfl
        | space sp' w =>
          rw [hp] at h
          cases place_space hp
          cases sp <;> first | rfl | cases h
      simp only [hm]
      cases p.mem e (on t c) with
      | none => rfl
      | some m =>
        simp only []
        cases stores m ty p.addr vs with
        | none => rfl
        | some m1 =>
          cases p with
          | param n w => rfl
          | space sp' w =>
            rw [hp] at h
            cases place_space hp
            cases sp <;> first | rfl | cases h

theorem act_swap {e : Env} {t : Thread} {c : Common} (h : ∀ c', step e (on t c') = swap c' (step e (on t c)))
    (hq : ∀ q s, step e (on t c) = .ask q s → ∀ c', serve q (on s.toThread c') = (serve q s).map fun p => (p.1, c'))
    {t1 : Thread} {c1 : Common} (ha : act e t c = some (t1, c1)) : c1 = c ∧ ∀ c', act e t c' = some (t1, c') := by
  have all : ∀ c', act e t c' = some (t1, c') := by
    intro c'
    unfold act at ha ⊢
    rw [h c']
    cases hs : step e (on t c) with
    | next s => rw [hs] at ha; cases ha; rfl
    | ask q s =>
      rw [hs] at ha
      have := hq q s hs c'
      show serve q (on s.toThread c') = _
      rw [this, show serve q s = some (t1, c1) from ha]; rfl
    | exit s => rw [hs] at ha; cases ha
    | ret s => rw [hs] at ha; cases ha
    | stuck w => rw [hs] at ha; cases ha
  refine ⟨?_, all⟩
  have := ha.symm.trans (all c)
  injection this with this
  injection this

def Kept (e : Env) (t : Thread) (c c1 : Common) : Prop :=
  (c1.glob.mapped = c.glob.mapped ∧ c1.shr.mapped = c.shr.mapped) ∧
    (∀ x, ¬ Writes e t .glob x → c1.glob.byte x = c.glob.byte x) ∧
    (∀ x, ¬ Writes e t .shared x → c1.shr.byte x = c.shr.byte x) ∧ (Neat c → Neat c1)

theorem kept_refl {e : Env} {t : Thread} {c : Common} : Kept e t c c :=
  ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, id⟩

theorem kept_place {e : Env} {t : Thread} {c : Common} {sp : Space} (hs : common sp = true) {m : Mem}
    (h1 : m.mapped = (pick sp c).mapped) (h2 : ∀ x, ¬ Writes e t sp x → m.byte x = (pick sp c).byte x)
    (h3 : Tidy (pick sp c) → Tidy m) : Kept e t c (place_ sp c m) := by
  have h4 : Neat c → Neat (place_ sp c m) := fun h => h.place sp (h3 (h.pick sp))
  cases sp <;> first | cases hs | skip
  · exact ⟨⟨h1, rfl⟩, h2, fun _ _ => rfl, h4⟩
  · exact ⟨⟨rfl, h1⟩, fun _ _ => rfl, h2, h4⟩

theorem agree_place {P : Space → BitVec 64 → Prop} {c c' : Common} {sp : Space} (hs : common sp = true) {m m' : Mem}
    (h : Alike (P sp) m m') (ho : ∀ sp', sp' ≠ sp → ∀ x, ¬ P sp' x) : Agree P (place_ sp c m) (place_ sp c' m') := by
  cases sp <;> first | cases hs | skip
  · exact ⟨h, fun x hx => absurd hx (ho .shared (by decide) x)⟩
  · exact ⟨fun x hx => absurd hx (ho .glob (by decide) x), h⟩

theorem act_ld {e : Env} {t : Thread} {c : Common} {o : Option Order} {sp : Space} {ty : Ty} {ds : List Reg} {a : Addr}
    {w : BitVec 64} (hl : live (on t c) = some (.ld o sp ty ds a))
    (hp : place e (on t c) sp a (ty.bytes * ds.length) = .ok (.space sp w)) (h : common sp = true)
    {t1 : Thread} {c1 : Common} (ha : act e t c = some (t1, c1)) :
    c1 = c ∧ ∀ c', Alike (Span w (ty.bytes * ds.length)) (pick sp c) (pick sp c') → act e t c' = some (t1, c') := by
  have run1 : ∀ c', step e (on t c') = match loads (pick sp c') ty w ds.length with
      | none => .stuck (.noByte sp w)
      | some vs => .next (setRegs (on t c') ds vs).advance := by
    intro c'
    rw [go_live (show live (on t c') = some _ from hl) rfl]
    exact ld_common ((place_on e t c c' _ _ _).trans hp) h
  unfold act at ha
  rw [run1] at ha
  cases hv : loads (pick sp c) ty w ds.length with
  | none => rw [hv] at ha; cases ha
  | some vs =>
    rw [hv] at ha
    dsimp only at ha
    have eq : ∀ c', both (setRegs (on t c') ds vs).advance = ((setRegs (on t c) ds vs).advance.toThread, c') := by
      intro c'; rw [setRegs_on t c c']; rfl
    rw [eq] at ha
    cases ha
    refine ⟨rfl, fun c' hc => ?_⟩
    unfold act
    rw [run1, loads_alike hc ty (fun x hx => hx), hv]
    dsimp only
    rw [eq]

theorem act_st {e : Env} {t : Thread} {c : Common} {o : Option Order} {sp : Space} {ty : Ty} {a : Addr} {os : List Opnd}
    {w : BitVec 64} (hl : live (on t c) = some (.st o sp ty a os))
    (hp : place e (on t c) sp a (ty.bytes * os.length) = .ok (.space sp w)) (h : common sp = true)
    {t1 : Thread} {c1 : Common} (ha : act e t c = some (t1, c1)) :
    ∃ m, c1 = place_ sp c m ∧ (m.mapped = (pick sp c).mapped ∧ (Tidy (pick sp c) → Tidy m)) ∧
      (∀ x, ¬ Span w (ty.bytes * os.length) x → m.byte x = (pick sp c).byte x) ∧
      ∀ c', Alike (Span w (ty.bytes * os.length)) (pick sp c) (pick sp c') →
        ∃ m', act e t c' = some (t1, place_ sp c' m') ∧ Alike (Span w (ty.bytes * os.length)) m m' := by
  have hl' : ∀ c', live (on t c') = some (.st o sp ty a os) := fun _ => hl
  cases ho : opnds e (on t c) ty os with
  | none =>
    unfold act at ha
    rw [go_live hl rfl] at ha
    simp only [run, execSt, ho] at ha
    cases ha
  | some vs =>
    have len := opnds_length ho
    rw [← len] at hp ⊢
    have run1 : ∀ c', step e (on t c') = match stores (pick sp c') ty w vs with
        | none => .stuck (.noByte sp w)
        | some m => .next (on t (place_ sp c' m)).advance := by
      intro c'
      rw [go_live (hl' c') rfl]
      exact st_common ((opnds_on e t c c' _ _).trans ho) ((place_on e t c c' _ _ _).trans hp) h
    unfold act at ha
    rw [run1] at ha
    cases hv : stores (pick sp c) ty w vs with
    | none => rw [hv] at ha; cases ha
    | some m =>
      rw [hv] at ha
      cases ha
      obtain ⟨r1, r2⟩ := stores_rest ty vs hv
      refine ⟨m, rfl, ⟨r1, fun h => stores_tidy ty vs h hv⟩, r2, fun c' hc => ?_⟩
      obtain ⟨m', hm', al⟩ := stores_alike ty vs hc (fun x hx => hx) hv
      refine ⟨m', ?_, al⟩
      unfold act
      rw [run1, hm']
      rfl

theorem dead_no_ask {e : Ptx.Env} {s : State} (h : live s = none) (q : Ask) (s' : State) : Ptx.step e s ≠ .ask q s' := by
  unfold live at h
  unfold Ptx.step
  split at h
  · rename_i j hf
    split at h
    · cases h
    · rename_i ht
      rw [hf]
      simp only [exec, ht]
      exact fun h => by cases h
  · rename_i g j hf
    rw [hf]
    split at h
    · rename_i hg
      simp only [hg, ite_true, withPred]
      split at h
      · rename_i b hp
        rw [hp]
        split at h
        · rename_i hb
          split at h
          · cases h
          · rename_i ht
            simp only [hb, ite_true, exec, ht]
            exact fun h => by cases h
        · rename_i hb
          simp only [hb]
          exact fun h => by cases h
      · rename_i hp
        rw [hp]; exact fun h => by cases h
    · rename_i hg
      simp only [hg]
      exact fun h => by cases h
  · split <;> first | (exact fun h => by cases h) | (rename_i hf; simp_all)

theorem ask_atom {e : Env} {s s' : State} {i : Instr} {o : Option Order} {sp : Space} {op : AtomOp} {ty : Ty}
    {a b x : BitVec 64} {d : Reg} (h : run e s i = .ask (.atom o sp op ty a b x d) s') :
    ∃ a' b' x', i = .atom o sp op ty d a' b' x' := by
  cases i
  case atom =>
    simp only [run, withOpnd] at h
    repeat' split at h
    all_goals first | (cases h; exact ⟨_, _, _, rfl⟩) | cases h
  case mov ty d a =>
    exfalso
    cases a <;> simp only [run, withOpnd, State.set] at h <;> repeat' split at h
    all_goals cases h
  case call r f as =>
    exfalso
    cases f <;> simp only [run, withOpnd] at h <;> repeat' split at h
    all_goals cases h
  case barSync i n =>
    exfalso
    cases n <;> simp only [run, withOpnd] at h <;> repeat' split at h
    all_goals cases h
  all_goals
    exfalso
    simp only [run, withOpnd, withPred, State.set, State.put, execLd, execSt] at h
    repeat' split at h
    all_goals cases h

theorem serve_far {o : Option Order} {sp : Space} {op : AtomOp} {ty : Ty} {a b x : BitVec 64} {d : Reg} {s : State}
    (h : common sp = false) : serve (.atom o sp op ty a b x d) s = none := by
  simp [serve, h]

theorem serve_near {o : Option Order} {sp : Space} {op : AtomOp} {ty : Ty} {w b x : BitVec 64} {d : Reg} {t : Thread}
    {c : Common} (h : common sp = true) {t1 : Thread} {c1 : Common}
    (ha : serve (.atom o sp op ty w b x d) (on t c) = some (t1, c1)) :
    ∃ m, c1 = place_ sp c m ∧ (m.mapped = (pick sp c).mapped ∧ (Tidy (pick sp c) → Tidy m)) ∧
      (∀ y, ¬ Span w ty.bytes y → m.byte y = (pick sp c).byte y) ∧
      ∀ c', Alike (Span w ty.bytes) (pick sp c) (pick sp c') →
        ∃ m', serve (.atom o sp op ty w b x d) (on t c') = some (t1, place_ sp c' m') ∧ Alike (Span w ty.bytes) m m' := by
  have open_ : ∀ c, serve (.atom o sp op ty w b x d) (on t c) = ((pick sp c).load w ty.bytes).bind fun old =>
      (op.eval ty old b x).bind fun new => ((pick sp c).store w ty.bytes new).bind fun m =>
        some (((on t dummy).setReg d old).advance.toThread, place_ sp c m) := fun c => ite_eq_left h
  rw [open_] at ha
  simp only [Option.bind_eq_some_iff] at ha
  obtain ⟨old, h1, new, h2, m, h3, h4⟩ := ha
  cases h4
  obtain ⟨r1, r2⟩ := store_rest h3
  refine ⟨m, rfl, ⟨r1, fun h => store_tidy h h3⟩, r2, fun c' hc => ?_⟩
  obtain ⟨m', hm', al⟩ := store_alike hc (fun x hx => hx) h3
  refine ⟨m', ?_, al⟩
  rw [open_, load_alike hc (fun x hx => hx), h1]
  simp only [Option.bind_some, h2, hm']

theorem act_atom {e : Env} {t : Thread} {c : Common} {o : Option Order} {sp : Space} {op : AtomOp} {ty : Ty} {d : Reg}
    {a : Addr} {b : Opnd} {x : Option Opnd} {w : BitVec 64} (hl : live (on t c) = some (.atom o sp op ty d a b x))
    (hp : place e (on t c) sp a ty.bytes = .ok (.space sp w)) (h : common sp = true)
    {t1 : Thread} {c1 : Common} (ha : act e t c = some (t1, c1)) :
    ∃ m, c1 = place_ sp c m ∧ (m.mapped = (pick sp c).mapped ∧ (Tidy (pick sp c) → Tidy m)) ∧
      (∀ y, ¬ Span w ty.bytes y → m.byte y = (pick sp c).byte y) ∧
      ∀ c', Alike (Span w ty.bytes) (pick sp c) (pick sp c') →
        ∃ m', act e t c' = some (t1, place_ sp c' m') ∧ Alike (Span w ty.bytes) m m' := by
  have hs : ∃ vb vx, step e (on t c) = .ask (.atom o sp op ty w vb vx d) (on t c) := by
    unfold act at ha
    rw [go_live hl rfl] at ha ⊢
    simp only [run, hp, withOpnd, Place.addr] at ha ⊢
    cases hb : (on t c).opnd e ty b with
    | none => rw [hb] at ha; cases ha
    | some v =>
      rw [hb] at ha
      cases x with
      | none => exact ⟨v, _, rfl⟩
      | some x =>
        dsimp only at ha ⊢
        cases hx : (on t c).opnd e ty x with
        | none => rw [hx] at ha; cases ha
        | some u => exact ⟨v, u, rfl⟩
  obtain ⟨vb, vx, hs⟩ := hs
  have hs' : ∀ c', step e (on t c') = .ask (.atom o sp op ty w vb vx d) (on t c') := by
    intro c'
    rw [go_live (show live (on t c') = some _ from hl) rfl, run_quiet e t c c' _ (by intros; intro h; cases h)
      (by intros; intro h; cases h), ← go_live hl rfl, hs]
    rfl
  have ac : ∀ c', act e t c' = serve (.atom o sp op ty w vb vx d) (on t c') := by
    intro c'; unfold act; rw [hs']
  rw [ac] at ha
  obtain ⟨m, h1, h2, h3, h4⟩ := serve_near h ha
  refine ⟨m, h1, h2, h3, fun c' hc => ?_⟩
  rw [ac]
  exact h4 c' hc

theorem act_spec {e : Env} {t : Thread} {c : Common} {t1 : Thread} {c1 : Common} (ha : act e t c = some (t1, c1)) :
    Kept e t c c1 ∧ ∀ c', Agree (fun sp x => Reads e t sp x ∨ Writes e t sp x) c c' →
      ∃ c1', act e t c' = some (t1, c1') ∧ Agree (Writes e t) c1 c1' := by
  have quiet : touch e t = none → (c1 = c ∧ ∀ c', act e t c' = some (t1, c')) → Kept e t c c1 ∧
      ∀ c', Agree (fun sp x => Reads e t sp x ∨ Writes e t sp x) c c' →
        ∃ c1', act e t c' = some (t1, c1') ∧ Agree (Writes e t) c1 c1' := by
    rintro hn ⟨rfl, h⟩
    refine ⟨kept_refl, fun c' _ => ⟨c', h c', ?_⟩⟩
    have no : ∀ sp x, ¬ Writes e t sp x := by rintro sp x ⟨a, h1, _⟩; rw [hn] at h1; cases h1
    exact ⟨fun x hx => absurd hx (no _ _), fun x hx => absurd hx (no _ _)⟩
  have loud : ∀ {sp : Space} {w : BitVec 64} {len : Nat} {way : Way}, touch e t = some ⟨way, sp, w, len⟩ →
      way ≠ .rd → common sp = true → (∃ m, c1 = place_ sp c m ∧ (m.mapped = (pick sp c).mapped ∧ (Tidy (pick sp c) → Tidy m)) ∧
        (∀ y, ¬ Span w len y → m.byte y = (pick sp c).byte y) ∧
        ∀ c', Alike (Span w len) (pick sp c) (pick sp c') →
          ∃ m', act e t c' = some (t1, place_ sp c' m') ∧ Alike (Span w len) m m') → Kept e t c c1 ∧
      ∀ c', Agree (fun sp x => Reads e t sp x ∨ Writes e t sp x) c c' →
        ∃ c1', act e t c' = some (t1, c1') ∧ Agree (Writes e t) c1 c1' := by
    rintro sp w len way ht hw hs ⟨m, rfl, h1, h2, h3⟩
    have wr : ∀ sp' x, Writes e t sp' x ↔ sp' = sp ∧ Span w len x := by
      intro sp' x
      constructor
      · rintro ⟨a, h1, _, h3, h4⟩; rw [ht] at h1; cases h1; exact ⟨h3.symm, h4⟩
      · rintro ⟨rfl, h⟩; exact ⟨_, ht, hw, rfl, h⟩
    refine ⟨kept_place hs h1.1 (fun x hx => h2 x (fun hy => hx ((wr _ _).2 ⟨rfl, hy⟩))) h1.2, fun c' hc => ?_⟩
    obtain ⟨m', e1, e2⟩ := h3 c' (fun x hx => hc.pick hs x (.inr ((wr _ _).2 ⟨rfl, hx⟩)))
    refine ⟨_, e1, agree_place hs (fun x hx => e2 x ((wr _ _).1 hx).2) (fun sp' ne x hx => ne ((wr _ _).1 hx).1)⟩
  cases hl : live (on t c) with
  | none =>
    refine quiet (touch_dead hl) (act_swap (step_swap fun c' => step_dead hl c')
      (fun q s h => absurd (ask_step h) (dead_no_ask hl q s)) ha)
  | some i =>
    have ht := touch_live (e := e) hl
    have hl' : ∀ c', live (on t c') = some i := fun _ => hl
    cases hx : access e (on t c) i with
    | none =>
      refine quiet (ht.trans hx) (act_swap (step_swap fun c' => ?_) (fun q s h c' => ?_) ha)
      · rw [step_live hl, step_live (hl' c')]
        rcases Classical.em (∃ o sp ty ds a, i = .ld o sp ty ds a) with ⟨o, sp, ty, ds, a, rfl⟩ | n1
        · exact ld_quiet hx
        · rcases Classical.em (∃ o sp ty a vs, i = .st o sp ty a vs) with ⟨o, sp, ty, a, vs, rfl⟩ | n2
          · exact st_quiet hx
          · exact run_quiet e t c c' i (fun o sp ty ds a h => n1 ⟨o, sp, ty, ds, a, h⟩)
              (fun o sp ty a vs h => n2 ⟨o, sp, ty, a, vs, h⟩)
      · rcases Classical.em (∃ o sp op ty a b x d, q = .atom o sp op ty a b x d) with ⟨o, sp, op, ty, a, b, x, d, rfl⟩ | n
        · replace h := ask_step h
          rw [step_live hl] at h
          obtain ⟨a', b', x', rfl⟩ := ask_atom h
          have far : common sp = false := by
            cases hc : common sp with
            | false => rfl
            | true =>
              exfalso
              simp only [access] at hx
              simp only [run] at h
              cases hp : place e (on t c) sp a' ty.bytes with
              | error w => rw [hp] at h; cases h
              | ok p =>
                rw [hp] at hx
                cases p with
                | param n w => rw [place_param hp] at hc; cases hc
                | space sp' w => simp [hc] at hx
          rw [serve_far far, serve_far far]; rfl
        · exact serve_quiet (t := s.toThread) (c := s.toCommon) (fun o sp op ty a b x d h => n ⟨o, sp, op, ty, a, b, x, d, h⟩)
    | some ac =>
      rw [hx] at ht
      cases i <;> simp only [access, reduceCtorEq] at hx
      · split at hx
        · rename_i sp' w hp
          cases place_space hp
          split at hx
          · rename_i hc
            cases hx
            obtain ⟨rfl, h⟩ := act_ld hl hp hc ha
            refine ⟨kept_refl, fun c' ag => ⟨c', h c' (fun x hx => ag.pick hc x (.inl ⟨_, ht, (fun h => by cases h), rfl, hx⟩)), ?_⟩⟩
            have no : ∀ sp x, ¬ Writes e t sp x := by
              rintro sp x ⟨a, h1, h2, _⟩; rw [ht] at h1; cases h1; exact h2 rfl
            exact ⟨fun x hx => absurd hx (no _ _), fun x hx => absurd hx (no _ _)⟩
          · cases hx
        · cases hx
      · split at hx
        · rename_i sp' w hp
          cases place_space hp
          split at hx
          · rename_i hc
            cases hx
            exact loud ht (fun h => by cases h) hc (act_st hl hp hc ha)
          · cases hx
        · cases hx
      · split at hx
        · rename_i sp' w hp
          cases place_space hp
          split at hx
          · rename_i hc
            cases hx
            exact loud ht (fun h => by cases h) hc (act_atom hl hp hc ha)
          · cases hx
        · cases hx

theorem step_shape {e : Env} {t : Thread} {c : Common} :
    (∃ o sp ty ds a, live (on t c) = some (.ld o sp ty ds a)) ∨ (∃ o sp ty a vs, live (on t c) = some (.st o sp ty a vs)) ∨
      ∀ c', step e (on t c') = swap c' (step e (on t c)) := by
  cases hl : live (on t c) with
  | none => exact .inr (.inr (step_swap (step_dead hl)))
  | some i =>
    have hl' : ∀ c', live (on t c') = some i := fun _ => hl
    rcases Classical.em (∃ o sp ty ds a, i = .ld o sp ty ds a) with ⟨o, sp, ty, ds, a, rfl⟩ | n1
    · exact .inl ⟨o, sp, ty, ds, a, rfl⟩
    · rcases Classical.em (∃ o sp ty a vs, i = .st o sp ty a vs) with ⟨o, sp, ty, a, vs, rfl⟩ | n2
      · exact .inr (.inl ⟨o, sp, ty, a, vs, rfl⟩)
      · refine .inr (.inr (step_swap fun c' => ?_))
        rw [step_live hl, step_live (hl' c')]
        exact run_quiet e t c c' i (fun o sp ty ds a h => n1 ⟨o, sp, ty, ds, a, h⟩)
          (fun o sp ty a vs h => n2 ⟨o, sp, ty, a, vs, h⟩)

def halts : Out → Bool
  | .next _ | .stuck _ => false
  | _ => true

theorem ld_runs {e : Env} {s : State} {sp : Space} {ty : Ty} {ds : List Reg} {a : Addr} :
    halts (execLd e s sp ty ds a) = false := by
  unfold execLd; repeat' split
  all_goals rfl

theorem st_runs {e : Env} {s : State} {sp : Space} {ty : Ty} {vs : List Opnd} {a : Addr} :
    halts (execSt e s sp ty a vs) = false := by
  unfold execSt; repeat' split
  all_goals rfl

theorem halt_same {e : Env} {t : Thread} {c : Common} (h : halts (step e (on t c)) = true) (c' : Common) :
    step e (on t c') = swap c' (step e (on t c)) := by
  rcases step_shape (e := e) (t := t) (c := c) with ⟨o, sp, ty, ds, a, hl⟩ | ⟨o, sp, ty, a, vs, hl⟩ | hq
  · rw [go_live hl rfl] at h
    rw [show run e (on t c) (.ld o sp ty ds a) = execLd e (on t c) sp ty ds a from rfl, ld_runs] at h; cases h
  · rw [go_live hl rfl] at h
    rw [show run e (on t c) (.st o sp ty a vs) = execSt e (on t c) sp ty a vs from rfl, st_runs] at h; cases h
  · exact hq c'

end PtxThreads.Kernel

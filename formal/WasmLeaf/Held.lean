import WasmLeaf.StepW
import WasmLeaf.Out
import IrMem.LoadCells

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World Raw)

variable {C : Ctx} {cs : Array Ir.Block} {θ : Env} {S : Sym} {s : Ir.State} {a : Wasm.State}

def aside (T : Types) (k N : Nat) (q : Ir.Vid × Ty × Nat) : Bool := decide (q.2.2 + N ≤ k ∨ k + (T.lay q.2.1).size ≤ q.2.2)

theorem HeldOk.room {g g' : Memory} {l : List (Ir.Vid × Ty × Nat)} (h : HeldOk C g s l) {k N : Nat} (hk : k ≤ sp C.a0)
    (hg : ∀ y : Nat, y < sp C.a0 - k ∨ sp C.a0 - k + N ≤ y → g'.get y = g.get y) : HeldOk C g' s (l.filter (aside C.M.tab.types k N)) := by
  intro q hq
  obtain ⟨hq, ha⟩ := List.mem_filter.mp hq
  have ha := of_decide_eq_true ha
  obtain ⟨fr, v, h1, h2, h3, h0, h4, h5, h6⟩ := h q hq
  refine ⟨fr, v, h1, h2, h3, h0, h4, h5, fun i b hb => ?_⟩
  have hi : i < (C.M.tab.types.lay q.2.1).size := by
    rcases Nat.lt_or_ge i (C.M.tab.types.store q.2.1 v).length with l | l
    · omega
    · rw [List.getElem?_eq_none l] at hb; cases hb
  rw [hg _ (by omega)]
  exact h6 i b hb

theorem held_mem {l : List (Ir.Vid × Ty × Nat)} {r : Ir.Vid} {x : Ty × Nat} (h : l.lookup r = some x) : (r, x) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i hp
      cases h
      have : r = p.1 := by simpa using hp
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem HeldOk.find {g : Memory} {l : List (Ir.Vid × Ty × Nat)} (h : HeldOk C g s l) {r : Ir.Vid} {t : Ty} {k : Nat} (hl : l.lookup r = some (t, k)) :
    ∃ fr v, s.frames = [fr] ∧ fr.env[r]? = some v ∧ C.M.tab.types.ok t v ∧ (C.M.tab.types.store t v).length = (C.M.tab.types.lay t).size ∧
      ∀ (i : Nat) (b : UInt8), (C.M.tab.types.store t v)[i]? = some (some b) → g.get (sp C.a0 - k + i) = b := by
  obtain ⟨fr, v, h1, h2, h3, _, h4, _, h6⟩ := h (r, t, k) (held_mem hl)
  exact ⟨fr, v, h1, h2, h3, h4, h6⟩

theorem room_ne {N k low cap : Nat} {T : Types} (h : roomy T cs low cap k N S = true) : N ≠ 0 := by
  unfold roomy at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem hop_out {G : Memory} {k N : Nat} {src : Tm} {y : Nat} (hy : y < (eval θ (adr (nookT k))).toNat ∨ (eval θ (adr (nookT k))).toNat + N ≤ y) :
    (doS θ [.cp (adr (nookT k)) src N] G).get y = G.get y := by
  show (G.put _ (G.slice _ N)).get y = _
  rw [Memory.get_put]
  split
  · rw [List.getElem?_eq_none (by rw [slice_len]; omega)]; rfl
  · rfl

def holdS (T : Types) (S : Sym) (b p : Nat) (r : Ir.Vid) (t : Ty) (k : Nat) (ps : List Pend) (ms : List (Tm × Nat)) : Sym :=
  { S with at_ := .run b (p + 1), env := S.env.filter (·.1 != r), pend := S.pend ++ ps, mapd := ms ++ S.mapd, im := true,
           held := (r, t, k) :: unheld (S.held.filter (aside T k (T.lay t).size)) (some r) }

theorem hold_rel (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {fr : Ir.Frame} {b p : Nat} (e0 : s.frames = [fr]) (e1 : fr.fn = C.f)
    (e2 : fr.slots = C.sl) (e3 : fr.blk = b) (e4 : fr.pos = p) (e5 : EnvOk θ S.env fr.env) {r : Ir.Vid} {t : Ty} {v : Val} {k : Nat} {ps : List Pend} {G : Memory}
    (hG : doS θ ps (doS θ S.pend a.mem) = G) (hM : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem s.mem G)
    (hr : roomy C.M.tab.types cs C.P.lo C.cap k (C.M.tab.types.lay t).size S = true) (hok : C.M.tab.types.ok t v)
    (hlen : (C.M.tab.types.store t v).length = (C.M.tab.types.lay t).size)
    (himg : ∀ (i : Nat) (b : UInt8), (C.M.tab.types.store t v)[i]? = some (some b) → G.get (sp C.a0 - k + i) = b)
    (hout : ∀ y : Nat, y < sp C.a0 - k ∨ sp C.a0 - k + (C.M.tab.types.lay t).size ≤ y → G.get y = (doS θ S.pend a.mem).get y)
    {ms : List (Tm × Nat)} (hms : Mapped θ C.a0.mem.size C.cap ms) :
    Rel C θ (holdS C.M.tab.types S b p r t k ps ms) ⟨[fr.after (some r) (some v)], s.mem⟩ a := by
  have hk : k ≤ sp C.a0 := by
    have hl := lbF_le h.facts spT
    have hv32 : (eval θ spT).toNat = sp C.a0 := by
      show (up (lo (θ.atom 0))).toNat = _
      rw [h.base.1, up_toNat, lo_toNat, BitVec.toNat_ofNat]
      have : sp C.a0 < 2 ^ 32 := by unfold sp; exact (C.a0.sp?.getD 0).isLt
      omega
    unfold roomy at hr
    rw [Bool.and_eq_true, decide_eq_true_eq] at hr
    omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h hr
  have hold : HeldOk C G ⟨[fr], s.mem⟩ (S.held.filter (aside C.M.tab.types k (C.M.tab.types.lay t).size)) := by
    have := h.held.room (N := (C.M.tab.types.lay t).size) hk hout
    intro q hq
    obtain ⟨fr1, v1, k1, k2⟩ := this q hq
    exact ⟨fr1, v1, e0 ▸ k1, k2⟩
  unfold holdS
  refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, ?_, h.facts, hms.append h.mapd, h.base, ?_⟩
  · refine .run rfl e1 e2 e3 ?_ (e5.drop r v)
    show fr.pos + 1 = _
    rw [e4]
  · dsimp only
    rw [doS_append, hG]
    exact hM
  · dsimp only
    rw [doS_append, hG]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨_, v, rfl, ?_, hok, hk, hlen, r7, himg⟩
      show (fr.env.insert r v)[r]? = _
      simp
    · exact hold.after (res := some r) (v := some v) q hq

def holdLoad (B : Tables) (cs : Array Ir.Block) (L : Where) (low cap k : Nat) (S : Sym) (b p : Nat) (i : Ir.Inst) (r : Ir.Vid) (t : Ty) : Option Sym :=
  let T := B.types
  let N := (T.lay t).size
  match i.args with
  | [q] => (opndP T L B.strs S.env q).bind fun a => (word a.1 a.2).bind fun d =>
      if i.op = .load ∧ even T t = true ∧ roomy T cs low cap k N S = true then
        some (holdS T S b p r t k [.cp (adr (nookT k)) (adr d) N] [(adr (nookT k), N), (adr d, N)])
      else none
  | _ => none

def holdMake (B : Tables) (cs : Array Ir.Block) (L : Where) (low cap k : Nat) (S : Sym) (b p : Nat) (i : Ir.Inst) (r : Ir.Vid) (t : Ty) : Option Sym :=
  let T := B.types
  let N := (T.lay t).size
  (opndsP T L B.strs S.env i.args).bind fun as => (fieldsOf T t).bind fun fs => (spread T (nookT k) N 0 fs as).bind fun w =>
    if i.op = .make ∧ roomy T cs low cap k N S = true ∧ fills T t as = true then some (holdS T S b p r t k w.1 ((adr (nookT k), N) :: w.2)) else none

def holdStore (B : Tables) (cs : Array Ir.Block) (L : Where) (low cap : Nat) (S : Sym) (b p : Nat) (j : Ir.Inst) : Option Sym :=
  let T := B.types
  match j.args with
  | [q, .val r] => (S.held.lookup r).bind fun h => (opndP T L B.strs S.env q).bind fun a => (word a.1 a.2).bind fun d =>
      let N := (T.lay h.1).size
      if j.op = .store ∧ j.res = none ∧ T.param j.op (j.ty.getD 0) (keysOf T j.tys) = false ∧ T.pointee ((j.tys.getD 0 none).getD 0) = h.1 ∧
          roomy T cs low cap h.2 N S = true then
        some { S with at_ := .run b (p + 1), pend := S.pend ++ [.cp (adr d) (adr (nookT h.2)) N], mapd := (adr d, N) :: (adr (nookT h.2), N) :: S.mapd, im := true }
      else none
  | _ => none

def holdRet (B : Tables) (cs : Array Ir.Block) (hd : Ir.Head) (low cap : Nat) (S : Sym) (blk : Ir.Block) (p : Nat) : Option Sym :=
  let T := B.types
  (retOf blk p).bind fun r => (S.held.lookup r).bind fun h => hd.ret.bind fun t =>
    if t = h.1 ∧ byArea T (some t) = true ∧ roomy T cs low cap h.2 (T.lay t).size S = true then
      some { doneS S [] (adr (nookT h.2)) (T.lay t).size [(adr (nookT h.2), (T.lay t).size)] with im := S.im }
    else none

theorem encode_len {T : Types} (n : Nat) (u : Ty) (v : Val) : (T.encode (n + 1) u v).length = (T.lay u).size := by
  unfold Types.encode
  exact fit_len _ _

def lined (T : Types) : Nat → List (Ty × Nat) → Bool
  | _, [] => true
  | c, (u, o) :: l => decide (c ≤ o) && lined T (o + (T.lay u).size) l

theorem fields_at {T : Types} (n : Nat) : ∀ {fs : List (Ty × Nat)} {xs : List Val} {c m o j : Nat} {u : Ty} {x : Val} {b : UInt8}, lined T c fs = true →
    fs[m]? = some (u, o) → xs[m]? = some x → (T.encode (n + 1) u x)[j]? = some (some b) →
    c ≤ o ∧ (Ir.fields (T.encode (n + 1)) c (fs.zip xs))[o - c + j]? = some (some b) := by
  intro fs
  induction fs with
  | nil => intro xs c m o j u x b _ h; cases h
  | cons f fs ih =>
    intro xs c m o j u x b h0 h1 h2 h3
    obtain ⟨u0, o0⟩ := f
    unfold lined at h0
    rw [Bool.and_eq_true, decide_eq_true_eq] at h0
    cases xs with
    | nil => cases h2
    | cons y xs =>
      rw [List.zip_cons_cons, fields_cons, encode_len]
      cases m with
      | zero =>
        cases h1
        cases h2
        have hj : j < (T.encode (n + 1) u x).length := by
          rcases Nat.lt_or_ge j (T.encode (n + 1) u x).length with l | l
          · exact l
          · rw [List.getElem?_eq_none l] at h3; cases h3
        refine ⟨h0.1, ?_⟩
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate, show o - c + j - (o - c) = j by omega,
          List.getElem?_append_left hj]
        exact h3
      | succ m =>
        obtain ⟨k1, k2⟩ := ih h0.2 h1 h2 h3
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by rw [List.length_append, List.length_replicate, encode_len]; omega), List.length_append, List.length_replicate, encode_len]
        rw [show o - c + j - (o0 - c + (T.lay u0).size) = o - (o0 + (T.lay u0).size) + j by omega]
        exact k2

def parts (T : Types) (t : Ty) : Option (List (Ty × Nat)) :=
  match T.key t with
  | .tuple us => if us.length = ((T.lay t).offs.headD []).length then some (us.zip ((T.lay t).offs.headD [])) else none
  | .adt _ _ => match T.shape t with
    | .struct us => if us.length = ((T.lay t).offs.headD []).length then some (us.zip ((T.lay t).offs.headD [])) else none
    | .enum _ => none
  | _ => none

theorem all2_at {p : Ty → Val → Bool} : ∀ {us : List Ty} {os : List Nat} {xs : List Val} {m : Nat} {u : Ty} {o : Nat}, Ir.all2 p us xs = true → us.length = os.length →
    (us.zip os)[m]? = some (u, o) → ∃ x, xs[m]? = some x ∧ p u x = true := by
  intro us
  induction us with
  | nil => intro os xs m u o _ _ h; cases m <;> cases h
  | cons w us ih =>
    intro os xs m u o h1 h2 h3
    cases xs with
    | nil => cases h1
    | cons y xs =>
      cases os with
      | nil => cases h2
      | cons q os =>
        unfold Ir.all2 at h1
        rw [Bool.and_eq_true] at h1
        cases m with
        | zero => cases h3; exact ⟨y, rfl, h1.1⟩
        | succ m => exact ih (xs := xs) (m := m) h1.2 (Nat.succ.inj h2) h3

theorem parts_ok {T : Types} {t : Ty} {fs : List (Ty × Nat)} (h : parts T t = some fs) (hd : 0 < T.keys.size) {v : Val} (ok : T.ok t v) :
    ∃ xs, v = .agg xs ∧ ∃ n, T.store t v = Ir.fit (T.lay t).size (Ir.fields (T.encode (n + 1)) 0 (fs.zip xs)) ∧
      ∀ (m : Nat) (u : Ty) (o : Nat), fs[m]? = some (u, o) → ∃ x, xs[m]? = some x ∧ T.has (n + 1) u x = true := by
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  unfold Types.ok Types.depth at ok
  rw [hn] at ok
  unfold Types.has at ok
  unfold parts at h
  split at h
  · rename_i us hk
    split at h <;> try (cases h; done)
    rename_i hl
    cases h
    simp only [hk] at ok
    cases v <;> first | (cases ok; done) | skip
    rename_i xs
    refine ⟨xs, rfl, n, ?_, fun m u o hm => all2_at ok hl hm⟩
    unfold Types.store Types.depth
    rw [hn]
    conv => lhs; unfold Types.encode
    simp only [hk]
  · rename_i hk
    split at h <;> try (cases h; done)
    rename_i us hh
    split at h <;> try (cases h; done)
    rename_i hl
    cases h
    simp only [hk, hh] at ok
    cases v <;> first | (cases ok; done) | skip
    rename_i xs
    refine ⟨xs, rfl, n, ?_, fun m u o hm => all2_at ok hl hm⟩
    unfold Types.store Types.depth
    rw [hn]
    conv => lhs; unfold Types.encode
    simp only [hk, hh]
  · cases h

theorem has_any {T : Types} {u : Ty} {sh : Sh} (hk : kind T u = some sh) (n : Nat) (x : Val) : T.has (n + 1) u x = true → T.ok u x := by
  unfold kind at hk
  unfold Types.ok Types.depth Types.has
  split at hk <;> first | (cases hk; done) | (rename_i h; simp only [h]; cases x <;> exact id)

theorem scalar_flat {T : Types} {u : Ty} {sh : Sh} (hk : kind T u = some sh) (hz : (T.lay u).size = sh.size) : Ir.Opt.Load.flat T u = true := by
  unfold kind at hk
  unfold Ir.Opt.Load.flat
  split at hk <;> first | (cases hk; done) | skip
  · rename_i h; cases hk; simp only [h]; rw [hz]; exact beq_self_eq_true _
  · rename_i h; cases hk; simp only [h]; rw [hz]; rfl
  · rename_i h; cases hk; simp only [h]; rw [hz]; rfl
  · rename_i h
    simp only [h]
    split at hk <;> rename_i hw <;> cases hk <;> simp only [hw] <;> rw [hz] <;> rfl
  · rename_i h
    simp only [h]
    split at hk <;> rename_i hw <;> cases hk <;> simp only [hw] <;> rw [hz] <;> rfl
  · rename_i h; cases hk; simp only [h]; rw [hz]; rfl

def litV (T : Types) (z : Int) : Option Ty → Val
  | some t => (T.key t).val z
  | none => .int z

def holdGet (B : Tables) (cs : Array Ir.Block) (low cap : Nat) (S : Sym) (i : Ir.Inst) : Option Sym :=
  let T := B.types
  match i.args with
  | [.val r, .int z ity] => (S.held.lookup r).bind fun h => (parts T h.1).bind fun fs => (fs[z.toNat]?).bind fun f => (kind T f.1).bind fun sh =>
      if i.op = .get ∧ T.param i.op (i.ty.getD 0) (keysOf T i.tys) = false ∧ 0 < T.keys.size ∧ lined T 0 fs = true ∧ (T.lay f.1).size = sh.size ∧ sh.size ≠ 0 ∧
          f.2 + sh.size ≤ (T.lay h.1).size ∧ S.pend = [] ∧ roomy T cs low cap h.2 (T.lay h.1).size S = true ∧ (litV T z ity).toInt.toNat = z.toNat then
        next? { S with mapd := spans (field (nookT h.2) f.2) sh ++ S.mapd } S.env i.res (some sh) (loadSV S.ver (field (nookT h.2) f.2) sh) S.facts
      else none
  | _ => none

theorem holdGet_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i)
    (hg : holdGet C.M.tab cs C.P.lo C.cap S i = some S') : Adv C S s a [S'] := by
  unfold holdGet at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i r z ity hq
  obtain ⟨⟨t, k⟩, k0, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨fs, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨⟨u, o⟩, k2, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨sh, k3, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg k1 k3
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hc
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  obtain ⟨fr1, v, l1, l2, l3, l4, l5⟩ := h.held.find k0
  rw [e0] at l1
  cases l1
  rw [m8] at l5
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  obtain ⟨xs, rfl, n, n1, n2⟩ := parts_ok k1 m3 l3
  obtain ⟨x, n3, n4⟩ := n2 _ _ _ k2
  have hs : C.step c0 s = .next ⟨[fr.after i.res (some x)], s.mem⟩ := by
    rw [step_inst hb e0 e1 hn hi c0]
    unfold Ir.stepInst
    rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), hq]
    simp only [List.map_cons, List.map_nil]
    have hv : Ir.opnd C.W.toFixed C.M.tab fr.env (.val r) = .agg xs := by
      show Ir.Env.val _ _ = _
      unfold Ir.Env.val
      rw [Std.TreeMap.getD_eq_getD_getElem?, l2]
      rfl
    rw [hv, m1]
    have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .get i.ty i.tys [.agg xs, Ir.opnd C.W.toFixed C.M.tab fr.env (.int z ity)] = .val (some x) s.mem := by
      unfold Ir.act
      dsimp only
      rw [ite_eq_right]
      · have e : Ir.opnd C.W.toFixed C.M.tab fr.env (.int z ity) = litV C.M.tab.types z ity := by cases ity <;> rfl
        rw [e]
        show (match xs[(litV C.M.tab.types z ity).toInt.toNat]? with | some v => Act.val (some v) s.mem | none => .trap .bounds) = _
        rw [m10, n3]
      · rw [m1] at m2
        exact fun k => nomatch k.symm.trans m2
    rw [this]
    rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m9
  have hsz := hC.size
  have hA : (eval θ (field (nookT k) o)).toNat = sp C.a0 - k + o := by
    rw [field_eval (x := eval θ (nookT k)) rfl (by rw [r2]; omega), r2]
  have hx : Is θ sh x (loadSV S.ver (field (nookT k) o) sh) := by
    have hl : C.M.tab.types.load u (fun j => a.mem.get (sp C.a0 - k + o + j)) = x := by
      refine Ir.Opt.Load.flat_store (scalar_flat k3 m5) (has_any k3 n x n4) fun j b' hj => ?_
      rw [← enc_store k3 n x] at hj
      obtain ⟨_, q1⟩ := fields_at n m4 k2 n3 hj
      have hjs : j < sh.size := by
        have := encode_len (T := C.M.tab.types) n u x
        rcases Nat.lt_or_ge j (C.M.tab.types.encode (n + 1) u x).length with l | l
        · omega
        · rw [List.getElem?_eq_none l] at hj; cases hj
      have := l5 (o + j) b' (by
        rw [n1]
        unfold Ir.fit
        rw [List.getElem?_take, ite_eq_left (by omega)]
        rw [Nat.sub_zero] at q1
        rw [List.getElem?_append_left]
        · exact q1
        · rcases Nat.lt_or_ge (o + j) (Ir.fields (C.M.tab.types.encode (n + 1)) 0 (fs.zip xs)).length with l | l
          · exact l
          · rw [List.getElem?_eq_none l] at q1; cases q1)
      rw [← Nat.add_assoc] at this
      exact this
    rw [← hl]
    refine load_ok k3 rfl (by rw [hA]; omega) fun j hj => ?_
    rw [h.ver, hA]
  have h1 : Rel C θ { S with mapd := spans (field (nookT k) o) sh ++ S.mapd } s a :=
    ⟨h.at_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts,
      (spans_ok (x := eval θ (field (nookT k) o)) rfl (by rw [hA]; omega) (by rw [hA]; omega) hsz m6).append h.mapd, h.base, h.held⟩
  obtain ⟨h10, h11, h12⟩ := rel_after h1 hat e0 (v := some x) (osh := some sh) ⟨_, rfl, hx⟩ h.facts hg
  exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c0, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩

def variant (T : Types) (t : Ty) (v : Nat) : Option (List Ty × List Nat) :=
  match T.key t with
  | .adt _ _ => match T.shape t with
    | .struct _ => none
    | .enum ts => if (ts.getD v []).length = ((T.lay t).offs.getD v []).length then some (ts.getD v [], (T.lay t).offs.getD v []) else none
  | _ => none

def tagP (A : Tm) (v : Nat) : Pend := .st .i32 (adr A) ⟨.i32, .const (BitVec.ofNat 64 v)⟩

def holdEnum (B : Tables) (cs : Array Ir.Block) (L : Where) (low cap k : Nat) (S : Sym) (b p : Nat) (i : Ir.Inst) (r : Ir.Vid) (t : Ty) : Option Sym :=
  let T := B.types
  let N := (T.lay t).size
  match i.op with
  | .enumMake v => (opndsP T L B.strs S.env i.args).bind fun as => (variant T t v).bind fun f => (spread T (nookT k) N 4 (f.1.zip f.2) as).bind fun w =>
      if roomy T cs low cap k N S = true ∧ v < 2 ^ 32 ∧ 4 ≤ N ∧ Ir.all2 (fun (u : Ty) (a : Arg) => decide (kind T u = some a.1)) f.1 as = true then
        some (holdS T S b p r t k (.fill (adr (nookT k)) N :: tagP (nookT k) v :: w.1) ((adr (nookT k), N) :: w.2)) else none
  | _ => none

theorem all2_ars {T : Types} (n : Nat) {θ : Env} : ∀ {us : List Ty} {as : List Arg} {xs : List Val}, Ir.all2 (fun (u : Ty) (a : Arg) => decide (kind T u = some a.1)) us as = true →
    Ars θ as xs → Ir.all2 (T.has (n + 1)) us xs = true := by
  intro us
  induction us with
  | nil => intro as xs h hx; cases as with
    | nil => cases xs with | nil => rfl | cons _ _ => exact hx.elim
    | cons _ _ => cases h
  | cons u us ih => intro as xs h hx; cases as with
    | nil => cases h
    | cons a as => cases xs with
      | nil => exact hx.elim
      | cons x xs =>
        unfold Ir.all2 at h ⊢
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [has_scalar h.1 n hx.1, ih h.2 hx.2]; rfl

theorem holdEnum_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p k : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {r : Ir.Vid} {t : Ty} {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i) (hres : i.res = some r)
    (hd : 0 < C.M.tab.types.keys.size) (hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false)
    (hg : holdEnum C.M.tab cs C.P.places C.P.lo C.cap k S b p i r t = some S') : Adv C S s a [S'] := by
  unfold holdEnum at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i v m1
  obtain ⟨as, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨⟨us, os⟩, k4, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨w, k5, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m2, m3, m4, m5⟩ := hc
  cases hg
  dsimp only at k5 m5
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  have hx := opndsP_ok (F := C.W.toFixed) hC.placed.fits e5 k1
  have hs1 : C.step c0 s = .next ⟨[fr.after (some r) (some (.enm v (i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env))))], s.mem⟩ := by
    rw [step_inst hb e0 e1 hn hi c0]
    unfold Ir.stepInst
    rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), m1]
    generalize i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs
    have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill (.enumMake v) i.ty i.tys xs = .val (some (.enm v xs)) s.mem := by
      unfold Ir.act
      dsimp only
      rw [ite_eq_right]
      rw [m1] at hpar
      exact fun k => nomatch k.symm.trans hpar
    rw [this]
    show Ir.Out.next ⟨[fr.after i.res _], _⟩ = _
    rw [hres]
  generalize i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs at hx hs1
  have hN0 := room_ne m2
  have hsz := hC.size
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m2
  have hg0 : (doS θ S.pend a.mem).size = C.a0.mem.size := h.mem.size
  generalize hG1 : doS θ [.fill (adr (nookT k)) (C.M.tab.types.lay t).size, tagP (nookT k) v] (doS θ S.pend a.mem) = G1
  have hG1' : G1 = ((doS θ S.pend a.mem).put (sp C.a0 - k) (List.replicate (C.M.tab.types.lay t).size 0)).put (sp C.a0 - k) (Ir.bytes 4 v) := by
    rw [← hG1, ← r1]
    show ((doS θ S.pend a.mem).put _ _).put _ (Ir.bytes 4 (lo (BitVec.ofNat 64 v)).toNat) = _
    congr 2
    rw [lo_toNat, BitVec.toNat_ofNat]
    omega
  have hs1z : G1.size = C.a0.mem.size := by rw [← hG1, doS_size]; exact hg0
  obtain ⟨g1, g2, g5, g4⟩ := spread_ok (cap := C.cap) (g := G1) (x := eval θ (nookT k)) rfl (by omega) k5 hx (by omega) (by omega)
  rw [r2] at g1 g2
  have hout : ∀ y : Nat, y < sp C.a0 - k ∨ sp C.a0 - k + (C.M.tab.types.lay t).size ≤ y → (doS θ w.1 G1).get y = (doS θ S.pend a.mem).get y := by
    intro y hy
    rw [g1 y (by omega), hG1', Memory.get_put, Memory.get_put]
    have e1 : (Ir.bytes 4 v)[y - (sp C.a0 - k)]? = none ∨ ¬ sp C.a0 - k ≤ y := by
      rcases hy with hy | hy
      · exact .inr (by omega)
      · exact .inl (List.getElem?_eq_none (by rw [bytes_len]; omega))
    have e2 : (List.replicate (C.M.tab.types.lay t).size (0 : UInt8))[y - (sp C.a0 - k)]? = none ∨ ¬ sp C.a0 - k ≤ y := by
      rcases hy with hy | hy
      · exact .inr (by omega)
      · exact .inl (List.getElem?_eq_none (by rw [List.length_replicate]; omega))
    split
    · rename_i q
      rw [e1.resolve_right (fun k => k q), e2.resolve_right (fun k => k q)]; rfl
    · rfl
  have hD : doS θ (.fill (adr (nookT k)) (C.M.tab.types.lay t).size :: tagP (nookT k) v :: w.1) (doS θ S.pend a.mem) = doS θ w.1 G1 := by
    rw [← hG1]; rfl
  have hM := h.mem.below (g' := doS θ w.1 G1) (A := sp C.a0 - k) (N := (C.M.tab.types.lay t).size) (by rw [doS_size, hs1z, hg0]) (fun x hx => by
    unfold Memory.fn
    rw [doS_size, hs1z, hg0, hout x.toNat hx]) ⟨r3, r5⟩ r7
  obtain ⟨n, hkn⟩ : ∃ n, C.M.tab.types.keys.size = n + 1 := ⟨C.M.tab.types.keys.size - 1, by omega⟩
  unfold variant at k4
  split at k4 <;> try (cases k4; done)
  rename_i hk
  split at k4 <;> try (cases k4; done)
  rename_i ts hh
  split at k4 <;> try (cases k4; done)
  rename_i hl
  cases k4
  refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, hold_rel hC hb h e0 e1 e2 e3 e4 e5 hD hM m2 ?_ ?_ (fun i b hb => ?_) hout ?_, .inr ⟨⟨c0, .inl hs1⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · unfold Types.ok Types.depth
    rw [hkn]
    unfold Types.has
    simp only [hk, hh]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨m3, all2_ars n m5 hx⟩
  · exact encode_len _ _ _
  · unfold Types.store Types.depth at hb
    rw [hkn] at hb
    unfold Types.encode at hb
    simp only [hk, hh] at hb
    have hb := fit_get hb
    have e4 : (Ir.cells (Ir.bytes 4 v)).length = 4 := by simp [Ir.cells, bytes_len]
    rcases Nat.lt_or_ge i 4 with l | l
    · rw [List.getElem?_append_left (by rw [e4]; exact l), Ir.cells, List.getElem?_map] at hb
      rw [g1 _ (by omega), hG1', Memory.get_put, ite_eq_left (by omega), show sp C.a0 - k + i - (sp C.a0 - k) = i by omega]
      cases hq : (Ir.bytes 4 v)[i]? with
      | none => rw [hq] at hb; cases hb
      | some b' => rw [hq] at hb; cases hb; rfl
    · rw [List.getElem?_append_right (by rw [e4]; exact l), e4] at hb
      have := g2 n (i - 4) b hb
      rw [show sp C.a0 - k + 4 + (i - 4) = sp C.a0 - k + i by omega] at this
      exact this
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · dsimp only; rw [r1]; omega
    · rw [hs1z] at g4; exact g4 z hz

def isEnum (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .adt _ _ => match T.shape t with | .struct _ => false | .enum _ => true
  | _ => false

theorem isEnum_ok {T : Types} {t : Ty} (h : isEnum T t = true) {v : Val} (ok : T.ok t v) :
    ∃ q xs, v = .enm q xs ∧ q < 2 ^ 32 ∧ ∀ (i : Nat) (b : UInt8), i < 4 → 4 ≤ (T.lay t).size → (Ir.bytes 4 q)[i]? = some b → (T.store t v)[i]? = some (some b) := by
  unfold isEnum at h
  split at h <;> try (cases h; done)
  rename_i hk
  split at h <;> try (cases h; done)
  rename_i ts hh
  unfold Types.ok Types.depth Types.has at ok
  simp only [hk, hh] at ok
  cases v <;> first | (cases ok; done) | skip
  rename_i q xs
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨q, xs, rfl, ok.1, fun i b hi hN hb => ?_⟩
  unfold Types.store Types.depth Types.encode
  simp only [hk, hh]
  have e4 : (Ir.cells (Ir.bytes 4 q)).length = 4 := by simp [Ir.cells, bytes_len]
  unfold Ir.fit
  rw [List.getElem?_take, ite_eq_left (by omega), List.append_assoc, List.getElem?_append_left (by rw [e4]; exact hi), Ir.cells, List.getElem?_map, hb]
  rfl

theorem store_word (θ : Env) {T : Types} {u : Ty} (hk : kind T u = some (.int ⟨false, 32⟩)) (hz : (T.lay u).size = 4) {q : Nat} (hq : q < 2 ^ 32) :
    T.ok u (.int q) ∧ T.store u (.int q) = Ir.cells (Ir.bytes 4 q) := by
  constructor
  · refine kind_ok hk (θ := θ) (ss := [⟨vt 32, .const (canon 32 q)⟩]) ⟨q, _, rfl, rfl, ⟨?_, rfl⟩, by decide⟩
    rw [fits_iff]
    show (0 : Int) ≤ q ∧ (q : Int) ≤ 2 ^ 32 - 1
    omega
  · have hr : (IT.mk false 32).rep (q : Int) = q := by
      unfold IT.rep
      show ((q : Int) % (2 ^ 32 : Nat)).toNat = q
      omega
    have hf : Ir.fit 4 (Ir.cells (Ir.bytes 4 q)) = Ir.cells (Ir.bytes 4 q) := fit_same (by simp [Ir.cells, bytes_len])
    unfold kind at hk
    unfold Types.store Types.depth Types.encode
    split at hk <;> first | (cases hk; done) | skip
    · rename_i sg w hu
      have hw : sg = false ∧ w.bits = 32 := by simpa using hk
      obtain ⟨rfl, hw⟩ := hw
      simp only [hu, hz, Key.isInt, Key.it, Val.toInt, ite_true, hw]
      rw [hr]
      exact hf
    · rename_i hu
      simp only [hu, hz, Key.isInt, Key.it, Val.toInt, ite_true]
      rw [hr]
      exact hf
    · split at hk <;> cases hk
    · split at hk <;> cases hk

def holdTag (B : Tables) (cs : Array Ir.Block) (low cap : Nat) (S : Sym) (i : Ir.Inst) : Option Sym :=
  let T := B.types
  match i.args with
  | [.val r] => (S.held.lookup r).bind fun h => i.ty.bind fun u =>
      if i.op = .enumTag ∧ T.param i.op (i.ty.getD 0) (keysOf T i.tys) = false ∧ isEnum T h.1 = true ∧ kind T u = some (.int ⟨false, 32⟩) ∧ (T.lay u).size = 4 ∧
          4 ≤ (T.lay h.1).size ∧ S.pend = [] ∧ roomy T cs low cap h.2 (T.lay h.1).size S = true then
        next? { S with mapd := spans (nookT h.2) (.int ⟨false, 32⟩) ++ S.mapd } S.env i.res (some (.int ⟨false, 32⟩)) (loadSV S.ver (nookT h.2) (.int ⟨false, 32⟩)) S.facts
      else none
  | _ => none

theorem holdTag_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i)
    (hg : holdTag C.M.tab cs C.P.lo C.cap S i = some S') : Adv C S s a [S'] := by
  unfold holdTag at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i r hq
  obtain ⟨⟨t, k⟩, k0, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨u, k2, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2, m3, m4, m5, m6, m8, m9⟩ := hc
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  obtain ⟨fr1, v, l1, l2, l3, l4, l5⟩ := h.held.find k0
  rw [e0] at l1
  cases l1
  rw [m8] at l5
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  obtain ⟨q, xs, rfl, n1, n2⟩ := isEnum_ok m3 l3
  have hs : C.step c0 s = .next ⟨[fr.after i.res (some (.int q))], s.mem⟩ := by
    rw [step_inst hb e0 e1 hn hi c0]
    unfold Ir.stepInst
    rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), hq]
    simp only [List.map_cons, List.map_nil]
    have hv : Ir.opnd C.W.toFixed C.M.tab fr.env (.val r) = .enm q xs := by
      show Ir.Env.val _ _ = _
      unfold Ir.Env.val
      rw [Std.TreeMap.getD_eq_getD_getElem?, l2]
      rfl
    rw [hv, m1]
    have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .enumTag i.ty i.tys [.enm q xs] = .val (some (.int q)) s.mem := by
      unfold Ir.act
      dsimp only
      rw [ite_eq_right]
      · rfl
      · rw [m1] at m2
        exact fun k => nomatch k.symm.trans m2
    rw [this]
    rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m9
  have hsz := hC.size
  have hx : Is θ (.int ⟨false, 32⟩) (.int q) (loadSV S.ver (nookT k) (.int ⟨false, 32⟩)) := by
    have hl : C.M.tab.types.load u (fun j => a.mem.get (sp C.a0 - k + j)) = .int q := by
      obtain ⟨w1, w2⟩ := store_word θ m4 m5 n1
      refine Ir.Opt.Load.flat_store (scalar_flat m4 m5) w1 fun j b' hj => ?_
      rw [w2, Ir.cells, List.getElem?_map] at hj
      cases hq : (Ir.bytes 4 q)[j]? with
      | none => rw [hq] at hj; cases hj
      | some b1 =>
        rw [hq] at hj
        cases hj
        have hj4 : j < 4 := by
          rcases Nat.lt_or_ge j 4 with l | l
          · exact l
          · rw [List.getElem?_eq_none (by rw [bytes_len]; exact l)] at hq; cases hq
        exact l5 j _ (n2 j _ hj4 m6 hq)
    rw [← hl]
    refine load_ok m4 rfl (by rw [r2]; show _ + 4 ≤ _; omega) fun j hj => ?_
    rw [h.ver, r2]
  have h1 : Rel C θ { S with mapd := spans (nookT k) (.int ⟨false, 32⟩) ++ S.mapd } s a :=
    ⟨h.at_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts,
      (spans_ok (x := eval θ (nookT k)) rfl (by rw [r2]; show _ + 4 ≤ _; omega) (by rw [r2]; omega) hsz (by show (4 : Nat) ≠ 0; omega)).append h.mapd, h.base, h.held⟩
  obtain ⟨h10, h11, h12⟩ := rel_after h1 hat e0 (v := some (.int q)) (osh := some (.int ⟨false, 32⟩)) ⟨_, rfl, hx⟩ h.facts hg
  exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c0, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩

theorem enum_parts {T : Types} {t : Ty} {v : Nat} {f : List Ty × List Nat} (h : variant T t v = some f) (hd : 0 < T.keys.size) {xs : List Val} (ok : T.ok t (.enm v xs)) :
    ∃ n, T.store t (.enm v xs) = Ir.fit (T.lay t).size (Ir.cells (Ir.bytes 4 v) ++ Ir.fields (T.encode (n + 1)) 4 ((f.1.zip f.2).zip xs)) ∧
      ∀ (m : Nat) (u : Ty) (o : Nat), (f.1.zip f.2)[m]? = some (u, o) → ∃ x, xs[m]? = some x ∧ T.has (n + 1) u x = true := by
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  unfold variant at h
  split at h <;> try (cases h; done)
  rename_i hk
  split at h <;> try (cases h; done)
  rename_i ts hh
  split at h <;> try (cases h; done)
  rename_i hl
  cases h
  unfold Types.ok Types.depth at ok
  rw [hn] at ok
  unfold Types.has at ok
  simp only [hk, hh] at ok
  rw [Bool.and_eq_true] at ok
  refine ⟨n, ?_, fun m u o hm => all2_at ok.2 hl hm⟩
  unfold Types.store Types.depth
  rw [hn]
  conv => lhs; unfold Types.encode
  simp only [hk, hh]

def tagT (ver k : Nat) : Tm := .load .i32 ver (adr (nookT k))

def holdPart (B : Tables) (cs : Array Ir.Block) (low cap : Nat) (S : Sym) (i : Ir.Inst) : Option Sym :=
  let T := B.types
  match i.op, i.args with
  | .enumGet v m, [.val r] => (S.held.lookup r).bind fun h => (variant T h.1 v).bind fun g => ((g.1.zip g.2)[m]?).bind fun f => (kind T f.1).bind fun sh =>
      if T.param i.op (i.ty.getD 0) (keysOf T i.tys) = false ∧ 0 < T.keys.size ∧ lined T 4 (g.1.zip g.2) = true ∧ (T.lay f.1).size = sh.size ∧ sh.size ≠ 0 ∧
          f.2 + sh.size ≤ (T.lay h.1).size ∧ S.pend = [] ∧ roomy T cs low cap h.2 (T.lay h.1).size S = true ∧ isEnum T h.1 = true ∧ 4 ≤ (T.lay h.1).size ∧ v < 2 ^ 32 ∧
          decideT S.facts (mkRel .i32 .eq (tagT S.ver h.2) (.const (BitVec.ofNat 64 v))) = some true then
        next? { S with mapd := spans (field (nookT h.2) f.2) sh ++ S.mapd } S.env i.res (some sh) (loadSV S.ver (field (nookT h.2) f.2) sh) S.facts
      else none
  | _, _ => none

theorem holdPart_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i)
    (hg : holdPart C.M.tab cs C.P.lo C.cap S i = some S') : Adv C S s a [S'] := by
  unfold holdPart at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i v m r m1 hq
  obtain ⟨⟨t, k⟩, k0, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨⟨us, os⟩, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨⟨u, o⟩, k2, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨sh, k3, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg k1 k2 k3
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := hc
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  obtain ⟨fr1, y, l1, l2, l3, l4, l5⟩ := h.held.find k0
  rw [e0] at l1
  cases l1
  rw [m8] at l5
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m9
  have hsz := hC.size
  obtain ⟨q, xs, rfl, q1, q2⟩ := isEnum_ok m10 l3
  have hqv : q = v := by
    have w1 := (decideT_eval h.facts m13).mpr rfl
    rw [mkRel_eval, relV_b2, b2_ne] at w1
    have w2 : lo (eval θ (tagT S.ver k)) = lo (BitVec.ofNat 64 v) := by simpa [IntRel.eval, eval] using w1
    have w3 : eval θ (tagT S.ver k) = BitVec.ofNat 64 q := by
      have hl : a.mem.slice (sp C.a0 - k) 4 = Ir.bytes 4 q := by
        refine List.ext_getElem? fun j => ?_
        rcases Nat.lt_or_ge j 4 with l | l
        · rw [slice_at _ l]
          cases hb : (Ir.bytes 4 q)[j]? with
          | none =>
            have := (List.getElem?_eq_none_iff.mp hb)
            rw [bytes_len] at this
            omega
          | some b' =>
            have e : a.mem.get (sp C.a0 - k + j) = b' := l5 j b' (q2 j b' l m11 hb)
            rw [e]
        · rw [List.getElem?_eq_none (by rw [slice_len]; exact l), List.getElem?_eq_none (by rw [bytes_len]; exact l)]
      unfold tagT
      simp only [eval]
      rw [h.ver, r1]
      show up (BitVec.ofNat 32 (Ir.nat (a.mem.slice (sp C.a0 - k) 4))) = _
      rw [hl, num_bytes]
      apply BitVec.eq_of_toNat_eq
      rw [up_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [w3] at w2
    have := congrArg BitVec.toNat w2
    simp only [lo_toNat, BitVec.toNat_ofNat] at this
    omega
  rw [hqv] at l2 l3 l4 l5
  obtain ⟨n, n1, n2⟩ := enum_parts k1 m3 l3
  dsimp only at n1 n2
  obtain ⟨x, n3, n4⟩ := n2 _ _ _ k2
  have hs : C.step c0 s = .next ⟨[fr.after i.res (some x)], s.mem⟩ := by
    rw [step_inst hb e0 e1 hn hi c0]
    unfold Ir.stepInst
    rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), hq]
    simp only [List.map_cons, List.map_nil]
    have hv : Ir.opnd C.W.toFixed C.M.tab fr.env (.val r) = .enm v xs := by
      show Ir.Env.val _ _ = _
      unfold Ir.Env.val
      rw [Std.TreeMap.getD_eq_getD_getElem?, l2]
      rfl
    rw [hv, m1]
    have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill (.enumGet v m) i.ty i.tys [.enm v xs] = .val (some x) s.mem := by
      unfold Ir.act
      dsimp only
      rw [ite_eq_right]
      · show (if v = v then (match xs[m]? with | some x => Act.val (some x) s.mem | none => .wrong .stuck) else _) = _
        rw [ite_eq_left rfl, n3]
      · rw [m1] at m2
        exact fun k => nomatch k.symm.trans m2
    rw [this]
    rfl
  have hA : (eval θ (field (nookT k) o)).toNat = sp C.a0 - k + o := by
    rw [field_eval (x := eval θ (nookT k)) rfl (by rw [r2]; omega), r2]
  have e4' : (Ir.cells (Ir.bytes 4 v)).length = 4 := by simp [Ir.cells, bytes_len]
  have hx : Is θ sh x (loadSV S.ver (field (nookT k) o) sh) := by
    have hl : C.M.tab.types.load u (fun j => a.mem.get (sp C.a0 - k + o + j)) = x := by
      refine Ir.Opt.Load.flat_store (scalar_flat k3 m5) (has_any k3 n x n4) fun j b' hj => ?_
      rw [← enc_store k3 n x] at hj
      obtain ⟨q0, q1⟩ := fields_at n m4 k2 n3 hj
      have hjs : j < sh.size := by
        have := encode_len (T := C.M.tab.types) n u x
        rcases Nat.lt_or_ge j (C.M.tab.types.encode (n + 1) u x).length with l | l
        · omega
        · rw [List.getElem?_eq_none l] at hj; cases hj
      have := l5 (o + j) b' (by
        rw [n1]
        unfold Ir.fit
        rw [List.getElem?_take, ite_eq_left (by omega)]
        rw [List.getElem?_append_left]
        · rw [List.getElem?_append_right (by rw [e4']; omega), e4', show o + j - 4 = o - 4 + j by omega]
          exact q1
        · rw [List.length_append, e4']
          rcases Nat.lt_or_ge (o - 4 + j) (Ir.fields (C.M.tab.types.encode (n + 1)) 4 ((us.zip os).zip xs)).length with l | l
          · omega
          · rw [List.getElem?_eq_none l] at q1; cases q1)
      rw [← Nat.add_assoc] at this
      exact this
    rw [← hl]
    refine load_ok k3 rfl (by rw [hA]; omega) fun j hj => ?_
    rw [h.ver, hA]
  have h1 : Rel C θ { S with mapd := spans (field (nookT k) o) sh ++ S.mapd } s a :=
    ⟨h.at_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts,
      (spans_ok (x := eval θ (field (nookT k) o)) rfl (by rw [hA]; omega) (by rw [hA]; omega) hsz m6).append h.mapd, h.base, h.held⟩
  obtain ⟨h10, h11, h12⟩ := rel_after h1 hat e0 (v := some x) (osh := some sh) ⟨_, rfl, hx⟩ h.facts hg
  exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c0, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩

def hold (B : Tables) (cs : Array Ir.Block) (L : Where) (hd : Ir.Head) (low cap : Nat) (rooms : List (Ir.Vid × Nat)) (S : Sym) : Option (List Sym) :=
  match S.at_ with
  | .run b p => (cs[b]?).bind fun blk =>
      match blk.insts[p]? with
      | none => (holdRet B cs hd low cap S blk p).map ([·])
      | some i => (((holdStore B cs L low cap S b p i).or ((holdGet B cs low cap S i).or ((holdTag B cs low cap S i).or (holdPart B cs low cap S i)))).or (i.res.bind fun r => i.ty.bind fun t => (rooms.lookup r).bind fun k =>
          if B.types.param i.op (i.ty.getD 0) (keysOf B.types i.tys) = false ∧ 0 < B.types.keys.size then
            (holdLoad B cs L low cap k S b p i r t).or ((holdMake B cs L low cap k S b p i r t).or (holdEnum B cs L low cap k S b p i r t)) else none)).map ([·])
  | _ => none

theorem holdLoad_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p k : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {r : Ir.Vid} {t : Ty} {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i) (hres : i.res = some r) (hty : i.ty = some t)
    (hd : 0 < C.M.tab.types.keys.size) (hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false)
    (hg : holdLoad C.M.tab cs C.P.places C.P.lo C.cap k S b p i r t = some S') : Adv C S s a [S'] := by
  unfold holdLoad at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i q hq
  obtain ⟨d', k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨d, k2, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m4, m5⟩ := hc
  cases hg
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  have hy := word_ok (opndP_ok (F := C.W.toFixed) hC.placed.fits e5 k1) k2
  have hs1 := step_load hb e0 e1 hn hi hq m1 hty hpar
    ⟨true, [], fun i => (doS θ S.pend a.mem).get ((Ir.opnd C.W.toFixed C.M.tab fr.env q).word.toNat + i)⟩
  generalize Ir.opnd C.W.toFixed C.M.tab fr.env q = y at hy hs1
  generalize hc0 : (⟨true, [], fun i => (doS θ S.pend a.mem).get (y.word.toNat + i)⟩ : Ir.Choice) = c0 at hs1
  have hfill : c0.fill = fun i => (doS θ S.pend a.mem).get (y.word.toNat + i) := by rw [← hc0]
  have hN0 := room_ne m5
  unfold Ir.loadAt at hs1
  cases hr : s.mem.reach y.word (C.M.tab.types.lay t).size false with
  | some w => rw [hr] at hs1; exact .inl (.wrong c0 w hs1)
  | none =>
    rw [hr] at hs1
    have h9 := reached hC h hr hN0
    have hsz := hC.size
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m5
    obtain ⟨g1, g2, g3⟩ := even_ok m4 hd (s.mem.raw y.word c0.fill)
    have hdn : (eval θ (adr d)).toNat = y.word.toNat := by rw [low_addr hy (by omega)]
    obtain ⟨q1, q3⟩ := hop_ok hC hb h h.mem m5 (src := adr d)
    rw [hfill] at g1 g2 g3 hs1
    have raws : ∀ i < (C.M.tab.types.lay t).size, s.mem.raw y.word (fun i => (doS θ S.pend a.mem).get (y.word.toNat + i)) i = (doS θ S.pend a.mem).get (y.word.toNat + i) :=
      fun i hi => raw_get h.mem.agree h.mem.ok hr hi
    generalize hv : C.M.tab.types.load t (s.mem.raw y.word fun i => (doS θ S.pend a.mem).get (y.word.toNat + i)) = v at hs1 g1 g2 g3
    have hs2 : C.step c0 s = .next ⟨[fr.after (some r) (some v)], s.mem⟩ := by rw [hs1, ← hres]; rfl
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, hold_rel hC hb h e0 e1 e2 e3 e4 e5 rfl q1 m5 g1 g2 (fun i b hb => ?_) (fun y hy => hop_out (by rw [r1]; exact hy)) ?_,
      .inr ⟨⟨c0, .inl hs2⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · have hi : i < (C.M.tab.types.lay t).size := by
        rcases Nat.lt_or_ge i (C.M.tab.types.store t v).length with l | l
        · omega
        · rw [List.getElem?_eq_none l] at hb; cases hb
      rw [← r1, q3 i hi, g3 i b hb, hdn, raws i hi]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · dsimp only; rw [r1]; omega
      · cases List.mem_singleton.mp hz
        dsimp only; rw [hdn]; exact h9

theorem holdMake_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p k : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {r : Ir.Vid} {t : Ty} {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i) (hres : i.res = some r)
    (hd : 0 < C.M.tab.types.keys.size) (hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false)
    (hg : holdMake C.M.tab cs C.P.places C.P.lo C.cap k S b p i r t = some S') : Adv C S s a [S'] := by
  unfold holdMake at hg
  dsimp only at hg
  obtain ⟨as, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨fs, k4, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨w, k5, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2, m3⟩ := hc
  cases hg
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  have hx := opndsP_ok (F := C.W.toFixed) hC.placed.fits e5 k1
  have hs1 : C.step c0 s = .next ⟨[fr.after (some r) (some (.agg (i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env))))], s.mem⟩ := by
    rw [step_inst hb e0 e1 hn hi c0]
    unfold Ir.stepInst
    rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), m1]
    generalize i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs
    have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .make i.ty i.tys xs = .val (some (.agg xs)) s.mem := by
      unfold Ir.act
      dsimp only
      rw [ite_eq_right]
      rw [m1] at hpar
      exact fun k => nomatch k.symm.trans hpar
    rw [this]
    show Ir.Out.next ⟨[fr.after i.res _], _⟩ = _
    rw [hres]
  generalize i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs at hx hs1
  have hN0 := room_ne m2
  have hsz := hC.size
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m2
  have hg0 : (doS θ S.pend a.mem).size = C.a0.mem.size := h.mem.size
  obtain ⟨g1, g2, g3, g4⟩ := make_ok (g := doS θ S.pend a.mem) (cap := C.cap) (A := nookT k) rfl (by omega) hd k4 k5 hx (by omega) (by omega)
  rw [r2] at g1 g3
  have hM := h.mem.below (g' := doS θ w.1 (doS θ S.pend a.mem)) (A := sp C.a0 - k) (N := (C.M.tab.types.lay t).size) (doS_size _ _ _) (fun x hx => by
    unfold Memory.fn
    rw [doS_size, g1 x.toNat hx]) ⟨r3, r5⟩ r7
  obtain ⟨n, hkn⟩ : ∃ n, C.M.tab.types.keys.size = n + 1 := ⟨C.M.tab.types.keys.size - 1, by omega⟩
  refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, hold_rel hC hb h e0 e1 e2 e3 e4 e5 rfl hM m2 ?_ g2 g3 g1 ?_, .inr ⟨⟨c0, .inl hs1⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · unfold Types.ok Types.depth
    rw [hkn]
    exact fills_deep m3 n hx
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · dsimp only; rw [r1]; omega
    · rw [hg0] at g4; exact g4 z hz

theorem holdStore_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p : Nat} {blk : Ir.Block} {j : Ir.Inst}
    {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hj : blk.insts[p]? = some j)
    (hg : holdStore C.M.tab cs C.P.places C.P.lo C.cap S b p j = some S') : Adv C S s a [S'] := by
  unfold holdStore at hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i q r hq
  obtain ⟨⟨t, k⟩, k0, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨d', k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨d, k2, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2, m3, m4, m5⟩ := hc
  cases hg
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hj
  obtain ⟨fr1, v, l1, l2, l3, l4, l5⟩ := h.held.find k0
  rw [e0] at l1
  cases l1
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  have hy := word_ok (opndP_ok (F := C.W.toFixed) hC.placed.fits e5 k1) k2
  have hs := step_store hb e0 e1 hn hj hq m1 m3 l2 c0
  rw [m4] at hs
  generalize Ir.opnd C.W.toFixed C.M.tab fr.env q = y at hy hs
  have hN0 := room_ne m5
  unfold Ir.storeAt at hs
  cases hr : s.mem.reach y.word (C.M.tab.types.lay t).size true with
  | some z => rw [hr] at hs; exact .inl (.wrong c0 z hs)
  | none =>
    rw [hr] at hs
    have h9 := reached hC h hr hN0
    have hsz := hC.size
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m5
    have hdn : (eval θ (adr d)).toNat = y.word.toNat := by rw [low_addr hy (by omega)]
    generalize hG : doS θ S.pend a.mem = G at l5
    have hGm : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem s.mem G := hG ▸ h.mem
    have hM := hGm.writeC hC.mine (a := y.word) (bs := G.slice (sp C.a0 - k) (C.M.tab.types.lay t).size)
      (cs := C.M.tab.types.store t v) (l4.trans (slice_len _ _ _).symm) (fun i b hb => by
        have hi : i < (C.M.tab.types.lay t).size := by
          rcases Nat.lt_or_ge i (C.M.tab.types.store t v).length with l | l
          · omega
          · rw [List.getElem?_eq_none l] at hb; cases hb
        rw [slice_at G hi, l5 i b hb]) (by rw [slice_len]; exact hr) (by rw [slice_len]; exact hN0)
    have hd1 : doS θ (S.pend ++ [.cp (adr d) (adr (nookT k)) (C.M.tab.types.lay t).size]) a.mem =
        G.put y.word.toNat (G.slice (sp C.a0 - k) (C.M.tab.types.lay t).size) := by
      rw [doS_append, hG, ← hdn, ← r1]
      rfl
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, ?_, .inr ⟨⟨c0, .inl hs⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, ?_, h.facts, ?_, h.base, ?_⟩
    · refine .run rfl e1 e2 e3 ?_ ?_
      · show fr.pos + 1 = _
        rw [e4]
      · rw [m2]
        exact e5
    · dsimp only
      rw [hd1]
      exact hM
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · dsimp only; rw [hdn]; exact h9
      · rcases List.mem_cons.mp hz with rfl | hz
        · dsimp only; rw [r1]; omega
        · exact h.mapd z hz
    · dsimp only
      rw [hd1]
      obtain ⟨_, u, u1, u2⟩ := reach_at h.mem.agree h.mem.ok hr hN0
      have hh : HeldOk C G ⟨[fr], s.mem⟩ S.held := by
        intro q hq
        obtain ⟨fr1, v1, k1, k2⟩ := h.held q hq
        exact ⟨fr1, v1, e0 ▸ k1, hG ▸ k2⟩
      have := (hh.put (y := y.word) (bs := G.slice (sp C.a0 - k) (C.M.tab.types.lay t).size) ⟨u, h.mem.live ▸ u1, by rw [slice_len]; exact u2⟩
        (by rw [slice_len]; omega) (s' := ⟨[fr], s.mem⟩) rfl).after (res := none) (v := none) (m' := s.mem.write y.word (C.M.tab.types.store t v))
      rw [m2]
      exact this

theorem holdRet_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {b p : Nat} {blk : Ir.Block}
    {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hg : holdRet C.M.tab cs C.h C.P.lo C.cap S blk p = some S') : Adv C S s a [S'] := by
  unfold holdRet at hg
  dsimp only at hg
  obtain ⟨r, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨⟨u, k⟩, k0, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨t, ht, hg⟩ := Option.bind_eq_some_iff.mp hg
  dsimp only at hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2, m3⟩ := hc
  cases hg
  rw [← m1] at k0
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at k1
  obtain ⟨fr1, v, l1, l2, l3, l4, l5⟩ := h.held.find k0
  rw [e0] at l1
  cases l1
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m3
  have hR := done_rel (s' := s) (ps := []) hC h rfl rfl h.mem ht m2 rfl (room_ne m3) (step_ret hb e0 e1 e2 hn k1 l2 c0) l3 l4
    (src := adr (nookT k)) (ms := [(adr (nookT k), (C.M.tab.types.lay t).size)]) (fun i b hb => by rw [r1]; exact l5 i b hb) (fun z hz => by
      cases List.mem_singleton.mp hz
      dsimp only; rw [r1]; omega)
  exact .inr ⟨_, List.mem_singleton.mpr rfl, θ, s, a, ⟨hR.at_, hR.frames, hR.globals, hR.left, hR.ver, hR.slots, hR.mem, hR.facts, hR.mapd, hR.base, hR.held⟩,
    .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem hold_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {rooms : List (Ir.Vid × Nat)} {l : List Sym}
    (hg : hold C.M.tab cs C.P.places C.h C.P.lo C.cap rooms S = some l) : Adv C S s a l := by
  unfold hold at hg
  split at hg <;> try (cases hg; done)
  rename_i b p hat
  obtain ⟨blk, hn, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg
  · obtain ⟨S', h1, h2⟩ := Option.map_eq_some_iff.mp hg
    subst h2
    exact holdRet_ok hC hb h hat hn h1
  · rename_i i hi
    obtain ⟨S', h1, h2⟩ := Option.map_eq_some_iff.mp hg
    subst h2
    rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
    · rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
      · exact holdStore_ok hC hb h hat hn hi h1
      · rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
        · exact holdGet_ok hC hb h hat hn hi h1
        · rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
          · exact holdTag_ok hC hb h hat hn hi h1
          · exact holdPart_ok hC hb h hat hn hi h1
    · obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨t, ht, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨k, _, h1⟩ := Option.bind_eq_some_iff.mp h1
      split at h1 <;> try (cases h1; done)
      rename_i hq
      rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
      · exact holdLoad_ok hC hb h hat hn hi hr ht hq.2 hq.1 h1
      · rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
        · exact holdMake_ok hC hb h hat hn hi hr hq.2 hq.1 h1
        · exact holdEnum_ok hC hb h hat hn hi hr hq.2 hq.1 h1

end WasmLeaf

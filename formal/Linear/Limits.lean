import Linear.Emitted
import Linear.Examples

open Checked Model

namespace Linear

open Checked.Examples (paramsOk_cons paramsOk_nil ok_u64 ok_bool ok_refSlice ok_refU64 frozenAll_cons frozenAll_nil
  frozen_not notFrozen init_of ja_nil tys)

section
variable {P : Prog} {C : CallRel} {σ₀ : Env}

theorem reach_any {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {x : Val} {r : Nat}
    (h : LReach .plain P C σ₀ (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I) (hm : I.op ≠ .other MUL)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .any) (hr : I.res = some r)
    (hb : BindOk P r x) : LReach .plain P C σ₀ (.run b (i + 1) (upd σ r (some x))) := by
  refine .step h ⟨⟨.inst hB hI hx (.anyVal hs hr hb), ?_⟩, fun e => by cases e⟩
  intro b' i' σ' B' I' _ _ _ _ e hB' hI' hop
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  exact absurd hop hm

theorem reach_unit {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val}
    (h : LReach .plain P C σ₀ (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I) (hm : I.op ≠ .other MUL)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .unit) (hr : I.res = none) :
    LReach .plain P C σ₀ (.run b (i + 1) σ) := by
  refine .step h ⟨⟨.inst hB hI hx (.unit hs hr), ?_⟩, fun e => by cases e⟩
  intro b' i' σ' B' I' _ _ _ _ e hB' hI' hop
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  exact absurd hop hm

theorem reach_silent {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val}
    (h : LReach .plain P C σ₀ (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I) (hm : I.op ≠ .other MUL)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .any) (hr : I.res = none) :
    LReach .plain P C σ₀ (.run b (i + 1) σ) := by
  refine .step h ⟨⟨.inst hB hI hx (.anyUnit hs hr), ?_⟩, fun e => by cases e⟩
  intro b' i' σ' B' I' _ _ _ _ e hB' hI' hop
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  exact absurd hop hm

end

theorem const_zero : (⟨0, 0⟩ : W128).toInt = 0 := by decide

theorem ev_val_const {fn : Fn} {σ : Env} {v c : Nat} {w : W128} {z k : Int} (hv : σ v = some (.int z))
    (hc : fn.consts[c]? = some (.int w)) (hw : w.toInt = k) : evalArgs fn σ [.val v, .const c] = some [.int z, .int k] := by
  simp [evalArgs, evalO, hv, hc, hw]

def findEntry : Env := bindAll [0, 1] [.slice 1, .int 0] (fun _ => none)

theorem find_init : Init findProg [.slice 1, .int 0] findEntry :=
  init_of (B0 := findBody[0]) rfl
    (paramsOk_cons ⟨3, rfl, ok_refSlice rfl 1⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil))
    (frozenAll_cons (frozen_not (t := 3) rfl (notFrozen _ rfl rfl 3 (by decide)))
      (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen _ rfl rfl 0 (by decide))) frozenAll_nil))

theorem find_reaches (C : CallRel) : ∃ σ, LReach .plain findProg C findEntry (.run 2 4 σ) ∧
    evalArgs findProg.fn σ [.val 8, .val 9] = some [.int 5, .int 1] := by
  have s1 := reach_inst (m := .plain) (P := findProg) (C := C) (σ₀ := findEntry) (B := findBody[0]) (xs := [.slice 1])
    (x := .int 1) (r := 2) .init rfl rfl rfl rfl rfl ⟨0, rfl, ok_u64 (z := 1) rfl (small (n := 1) (by decide))⟩
  have s2 := reach_term (B := findBody[0]) s1 rfl (.br rfl rfl ⟨_, [.int 0, .int 1], rfl,
    by simp [jumpArgs, jumpArg, evalO, isBoolTy, findProg, progOf, findBody, const_zero, tys, Checked.Examples.tU64, TK_BOOL,
      TK_INT, upd],
    paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil), rfl⟩)
  have s3 := reach_inst (B := findBody[1]) (xs := [.int 0, .int 1]) (x := .bool true) (r := 5) s2 rfl rfl
    rfl rfl rfl ⟨1, rfl, ok_bool rfl true⟩
  have s4 := reach_term (B := findBody[1]) s3 rfl (.cbrT rfl rfl rfl ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have s5 := reach_inst (B := findBody[2]) (xs := [.int 1, .int 0]) (x := .int 1) (r := 6) s4 rfl rfl
    rfl rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have s6 := reach_any (B := findBody[2]) (xs := [.int 1, .int 2]) (x := .int 5) (r := 7) s5 rfl rfl (by decide)
    (ev_val_const (v := 6) (c := 2) (w := ⟨0, 2⟩) rfl rfl (by decide)) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have s7 := reach_inst (B := findBody[2]) (xs := [.int 0, .int 5]) (x := .int 5) (r := 8) s6 rfl rfl
    rfl rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have s8 := reach_inst (B := findBody[2]) (xs := [.slice 1]) (x := .int 1) (r := 9) s7 rfl rfl
    rfl rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  exact ⟨_, s8, rfl⟩

theorem find_needs_words (c : Cert) (h : c.pre = []) (hc : 6 ∈ c.checks.map (·.inst)) :
    (accept findProg c).val = false := by
  cases hv : (accept findProg c).val with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨k, hk, e⟩ := List.mem_map.mp hc
    have hq : QuietAt .plain findProg noCall findEntry 6 := fun b j I σ xs h1 h2 h3 =>
      checks_pass (nothing_promised noCall) hv find_init (by rw [h]; intro r hr; cases hr) k hk b j I σ xs (by rw [e]; exact h1) h2 h3
    obtain ⟨σ, hr, hx⟩ := find_reaches noCall
    exact quiet_no_trap (xs := [.int 5, .int 1]) (k := .bounds) rfl hr hx rfl hq

def packEntry : Env := bindAll [0, 1] [.slice 1, .int 5] (fun _ => none)

theorem pack_init : Init packProg [.slice 1, .int 5] packEntry :=
  init_of (B0 := packBody[0]) rfl
    (paramsOk_cons ⟨3, rfl, ok_refSlice rfl 1⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil))
    (frozenAll_cons (frozen_not (t := 3) rfl (notFrozen _ rfl rfl 3 (by decide)))
      (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen _ rfl rfl 0 (by decide))) frozenAll_nil))

theorem pack_round (C : CallRel) {σ : Env} {n : Int} (h : LReach .plain packProg C packEntry (.run 1 0 σ)) (h0 : σ 0 = some (.slice 1))
    (h1 : σ 1 = some (.int 5)) (h2 : σ 2 = some (.int 1)) (h3 : σ 3 = some (.int 0)) (h4 : σ 4 = some (.int n)) :
    ∃ σ', LReach .plain packProg C packEntry (.run 4 1 σ') ∧ σ' 0 = some (.slice 1) ∧ σ' 1 = some (.int 5) ∧ σ' 2 = some (.int 1) ∧
      σ' 3 = some (.int 0) ∧ σ' 4 = some (.int n) ∧ σ' 8 = some (.int 0) ∧ σ' 11 = some (.int 1) := by
  have a1 := reach_inst (B := packBody[1]) (xs := [.int 0, .int 1]) (x := .bool true) (r := 5) h rfl rfl
    (by simp [evalArgs, evalO, h3, h2]) rfl rfl ⟨1, rfl, ok_bool rfl true⟩
  have a2 := reach_term (B := packBody[1]) a1 rfl (.cbrT rfl rfl (by simp [condVal, upd]) ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have a3 := reach_inst (B := packBody[2]) (xs := [.slice 1]) (x := .int 1) (r := 6) a2 rfl rfl
    (by simp [evalArgs, evalO, bindAll, upd, h0]) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have a4 := reach_unit (B := packBody[2]) (xs := [.int 0, .int 1]) a3 rfl rfl (by decide)
    (by simp [evalArgs, evalO, bindAll, upd, h3]) rfl rfl
  have a5 := reach_any (B := packBody[2]) (xs := [.slice 1, .int 0]) (x := .int 0) (r := 7) a4 rfl rfl (by decide)
    (by simp [evalArgs, evalO, bindAll, upd, h0, h3]) rfl rfl ⟨7, rfl, ok_refU64 rfl _⟩
  have a6 := reach_any (B := packBody[2]) (xs := [.int 0]) (x := .int 0) (r := 8) a5 rfl rfl (by decide)
    (by simp [evalArgs, evalO, upd]) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have a7 := reach_inst (B := packBody[2]) (xs := [.int 0, .int 5]) (x := .bool true) (r := 9) a6 rfl rfl
    (by simp [evalArgs, evalO, bindAll, upd, h1]) rfl rfl ⟨1, rfl, ok_bool rfl true⟩
  have a8 := reach_term (B := packBody[2]) a7 rfl (.cbrT rfl rfl (by simp [condVal, upd]) ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have a9 := reach_inst (B := packBody[4]) (xs := [.slice 1]) (x := .int 1) (r := 11) a8 rfl rfl
    (by simp [evalArgs, evalO, bindAll, upd, h0]) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  exact ⟨_, a9, by simp [bindAll, upd, h0], by simp [bindAll, upd, h1], by simp [bindAll, upd, h2], by simp [bindAll, upd, h3],
    by simp [bindAll, upd, h4], by simp [bindAll, upd], by simp [upd]⟩

theorem pack_reaches (C : CallRel) : ∃ σ, LReach .plain packProg C packEntry (.run 4 1 σ) ∧
    evalArgs packProg.fn σ [.val 4, .val 11] = some [.int 1, .int 1] := by
  have s1 := reach_inst (m := .plain) (P := packProg) (C := C) (σ₀ := packEntry) (B := packBody[0]) (xs := [.slice 1])
    (x := .int 1) (r := 2) .init rfl rfl rfl rfl rfl ⟨0, rfl, ok_u64 (z := 1) rfl (small (n := 1) (by decide))⟩
  have s2 := reach_term (B := packBody[0]) s1 rfl (.br rfl rfl ⟨_, [.int 0, .int 0], rfl,
    by simp [jumpArgs, jumpArg, evalO, isBoolTy, packProg, progOf, packBody, const_zero, tys, Checked.Examples.tU64, TK_BOOL,
      TK_INT],
    paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil), rfl⟩)
  obtain ⟨σ, r1, h0, h1, h2, h3, h4, h8, h11⟩ := pack_round C (n := 0) s2 rfl rfl rfl rfl rfl
  have b1 := reach_unit (B := packBody[4]) (xs := [.int 0, .int 1]) r1 rfl rfl (by decide)
    (by simp [evalArgs, evalO, h4, h11]) rfl rfl
  have b2 := reach_any (B := packBody[4]) (xs := [.slice 1, .int 0]) (x := .int 0) (r := 12) b1 rfl rfl (by decide)
    (by simp [evalArgs, evalO, h0, h4]) rfl rfl ⟨7, rfl, ok_refU64 rfl _⟩
  have b3 := reach_silent (B := packBody[4]) (xs := [.int 0, .int 0]) b2 rfl rfl (by decide)
    (by simp [evalArgs, evalO, upd, h8]) rfl rfl
  have b4 := reach_inst (B := packBody[4]) (xs := [.int 0, .int 1]) (x := .int 1) (r := 13) b3 rfl rfl
    (ev_val_const (v := 4) (c := 1) (w := ⟨0, 1⟩) (by simp [upd, h4]) rfl (by decide)) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have b5 := reach_term (B := packBody[4]) b4 rfl (.br rfl rfl ⟨_, [.int 1], rfl,
    by simp [jumpArgs, jumpArg, evalO, upd], paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil, rfl⟩)
  have b6 := reach_any (B := packBody[5]) (xs := [.int 0, .int 1]) (x := .int 0) (r := 15) b5 rfl rfl (by decide)
    (ev_val_const (v := 3) (c := 1) (w := ⟨0, 1⟩) (by simp [bindAll, upd, h3]) rfl (by decide)) rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have b7 := reach_term (B := packBody[5]) b6 rfl (.br rfl rfl ⟨_, [.int 0, .int 1], rfl,
    by simp [jumpArgs, jumpArg, evalO, bindAll, upd],
    paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil), rfl⟩)
  obtain ⟨σ', r2, _, _, _, _, h4', _, h11'⟩ := pack_round C (n := 1) b7 (by simp [bindAll, upd, h0]) (by simp [bindAll, upd, h1])
    (by simp [bindAll, upd, h2]) (by simp [bindAll, upd]) (by simp [bindAll, upd])
  exact ⟨σ', r2, by simp [evalArgs, evalO, h4', h11']⟩

theorem pack_needs_words (c : Cert) (h : c.pre = []) (hc : 8 ∈ c.checks.map (·.inst)) :
    (accept packProg c).val = false := by
  cases hv : (accept packProg c).val with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨k, hk, e⟩ := List.mem_map.mp hc
    have hq : QuietAt .plain packProg noCall packEntry 8 := fun b j I σ xs h1 h2 h3 =>
      checks_pass (nothing_promised noCall) hv pack_init (by rw [h]; intro r hr; cases hr) k hk b j I σ xs (by rw [e]; exact h1) h2 h3
    obtain ⟨σ, hr, hx⟩ := pack_reaches noCall
    exact quiet_no_trap (xs := [.int 1, .int 1]) (k := .bounds) rfl hr hx rfl hq

end Linear

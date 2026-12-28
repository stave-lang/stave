import Wasm.VecTry

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {most : Nat} {ls st : List Value} {m : Memory}

def judgeCode (trap : List Instr) (ts : List (List Instr)) : List Part := ts.flatMap fun t => [.do_ t, .when_ trap]

def Judged (most : Nat) (st : List Value) (m : Memory) : List Value → List (List Instr) → List Bool → List Value → Prop
  | ls, [], [], ls' => ls' = ls
  | ls, t :: ts, b :: bs, ls' => ∃ l1 v, line most t ⟨ls, st, m⟩ = some ⟨l1, .i32 v :: st, m⟩ ∧ (b = true ↔ v ≠ 0) ∧ Judged most st m l1 ts bs ls'
  | _, _, _, _ => False

theorem judge_run {trap : List Instr} (ht : trap.all Instr.open_ = true) (ps : List Part) : ∀ (ts : List (List Instr)) (bs : List Bool) {ls ls' : List Value}, Judged most st m ls ts bs ls' →
    if bs.any id then Stops most (judgeCode trap ts ++ ps) ⟨ls, st, m⟩ trap else run most (judgeCode trap ts ++ ps) ⟨ls, st, m⟩ = run most ps ⟨ls', st, m⟩
  | [], [], ls, ls', h => by cases h; rfl
  | t :: ts, b :: bs, ls, ls', ⟨l1, v, h1, h2, h3⟩ => by
    have ih := judge_run ht ps ts bs h3
    have e : judgeCode trap (t :: ts) ++ ps = .do_ t :: .when_ trap :: (judgeCode trap ts ++ ps) := by simp [judgeCode]
    rw [e, List.any_cons]
    cases b with
    | true => exact Stops.at_ _ h1 rfl (h2.mp rfl)
    | false =>
      have hv : v = 0 := by
        by_cases h : v = 0
        · exact h
        · exact absurd (h2.mpr h) (by decide)
      subst hv
      have e2 := run_two (most := most) (d := ⟨l1, st, m⟩) h1 rfl ht (judgeCode trap ts ++ ps)
      rw [show (id false || bs.any id) = bs.any id from Bool.false_or _]
      by_cases h : bs.any id = true
      · rw [ite_eq_left h] at ih ⊢
        obtain ⟨pre, post, c', v, st', e3, e4, e5, e6⟩ := ih
        refine ⟨.do_ t :: .when_ trap :: pre, post, c', v, st', by rw [e3]; rfl, ?_, e5, e6⟩
        exact (run_two (most := most) (d := ⟨l1, st, m⟩) h1 rfl ht pre).trans e4
      · rw [ite_eq_right h] at ih ⊢
        exact e2.trans ih
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

def reachLoad (ts : List (List Instr)) (addr : List Instr) (src fp off d len : Nat) (trap : List Instr) : List Part :=
  judgeCode trap ts ++ [.do_ (addr ++ ([.localSet src] ++ (frameCode fp off d ++ copyCode d src len)))]

def reachStore (ts : List (List Instr)) (addr : List Instr) (dst fp off a len : Nat) (trap : List Instr) : List Part :=
  judgeCode trap ts ++ [.do_ (addr ++ ([.localSet dst] ++ (frameCode fp off a ++ copyCode dst a len)))]

theorem reach_load {ts : List (List Instr)} {bs : List Bool} {addr trap : List Instr} {ls' : List Value} {src fp off d len p : Nat} {F pd : BitVec 32} (ht : trap.all Instr.open_ = true) (h : Judged most st m ls ts bs ls')
    (haddr : bs.any id = false → line most addr ⟨ls', st, m⟩ = some ⟨ls', .i32 (BitVec.ofNat 32 p) :: st, m⟩ ∧ p + len ≤ m.size) (hf : ls'[fp]? = some (.i32 F)) (hpd : pd = F + BitVec.ofNat 32 off)
    (hd : d < ls'.length) (hs : src < ls'.length) (hsd : src ≠ d) (hsf : src ≠ fp) (hms : m.size < 2 ^ 32) (hdm : pd.toNat + len ≤ m.size) :
    if bs.any id then Stops most (reachLoad ts addr src fp off d len trap) ⟨ls, st, m⟩ trap else
      ∃ m', run most (reachLoad ts addr src fp off d len trap) ⟨ls, st, m⟩ = some ⟨(ls'.set src (.i32 (BitVec.ofNat 32 p))).set d (.i32 pd), st, m'⟩ ∧ m.Wrote m' pd.toNat (m.slice p len) := by
  have q := judge_run ht [.do_ (addr ++ ([.localSet src] ++ (frameCode fp off d ++ copyCode d src len)))] ts bs h
  by_cases hb : bs.any id = true
  · rw [ite_eq_left hb] at q ⊢; exact q
  · rw [ite_eq_right hb] at q ⊢
    obtain ⟨h1, h2⟩ := haddr (by simpa using hb)
    have hp : (BitVec.ofNat 32 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨m.put pd.toNat (m.slice p len), ?_, m.put_wrote _ _⟩
    refine q.trans ?_
    rw [run_one, line_append, h1, Option.bind_some, line_append, line_set hs, Option.bind_some, line_append,
      frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact hd), Option.bind_some, ← hpd]
    have c := copy_line (most := most) (st := st) (m := m) (ls := (ls'.set src (.i32 (BitVec.ofNat 32 p))).set d (.i32 pd)) (d := d) (a := src) (len := len) (pd := pd)
      (List.getElem?_set_self (by rw [List.length_set]; exact hd)) (by rw [List.getElem?_set_ne hsd.symm]; exact List.getElem?_set_self hs) (by omega) (by rw [hp]; omega) hdm
    rw [hp] at c; exact c

theorem reach_store {ts : List (List Instr)} {bs : List Bool} {addr trap : List Instr} {ls' : List Value} {dst fp off a len p : Nat} {F pa : BitVec 32} (ht : trap.all Instr.open_ = true) (h : Judged most st m ls ts bs ls')
    (haddr : bs.any id = false → line most addr ⟨ls', st, m⟩ = some ⟨ls', .i32 (BitVec.ofNat 32 p) :: st, m⟩ ∧ p + len ≤ m.size) (hf : ls'[fp]? = some (.i32 F)) (hpa : pa = F + BitVec.ofNat 32 off)
    (ha : a < ls'.length) (hs : dst < ls'.length) (hsa : dst ≠ a) (hsf : dst ≠ fp) (hms : m.size < 2 ^ 32) (ham : pa.toNat + len ≤ m.size) :
    if bs.any id then Stops most (reachStore ts addr dst fp off a len trap) ⟨ls, st, m⟩ trap else
      ∃ m', run most (reachStore ts addr dst fp off a len trap) ⟨ls, st, m⟩ = some ⟨(ls'.set dst (.i32 (BitVec.ofNat 32 p))).set a (.i32 pa), st, m'⟩ ∧ m.Wrote m' p (m.slice pa.toNat len) := by
  have q := judge_run ht [.do_ (addr ++ ([.localSet dst] ++ (frameCode fp off a ++ copyCode dst a len)))] ts bs h
  by_cases hb : bs.any id = true
  · rw [ite_eq_left hb] at q ⊢; exact q
  · rw [ite_eq_right hb] at q ⊢
    obtain ⟨h1, h2⟩ := haddr (by simpa using hb)
    have hp : (BitVec.ofNat 32 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨m.put p (m.slice pa.toNat len), ?_, m.put_wrote _ _⟩
    refine q.trans ?_
    rw [run_one, line_append, h1, Option.bind_some, line_append, line_set hs, Option.bind_some, line_append,
      frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact ha), Option.bind_some, ← hpa]
    have c := copy_line (most := most) (st := st) (m := m) (ls := (ls'.set dst (.i32 (BitVec.ofNat 32 p))).set a (.i32 pa)) (d := dst) (a := a) (len := len) (pa := pa)
      (by rw [List.getElem?_set_ne hsa.symm]; exact List.getElem?_set_self hs) (List.getElem?_set_self (by rw [List.length_set]; exact ha)) (by omega) ham (by rw [hp]; omega)
    rw [hp] at c; exact c

theorem mask_mod {w : Nat} (v : BitVec w) {e : Nat} (he : e < w) : (v &&& BitVec.ofNat w (2 ^ e - 1)).toNat = v.toNat % 2 ^ e := by
  have h1 : 2 ^ e < 2 ^ w := Nat.pow_lt_pow_right (by decide) he
  have h0 := Nat.two_pow_pos e
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

def alignTest (i k : Nat) : List Instr := [.localGet i, .i32Const (BitVec.ofNat 32 (k - 1)), .intBin .i32 .and]
def alignTest64 (i k : Nat) : List Instr := [.localGet i, .i64Const (BitVec.ofNat 64 (k - 1)), .intBin .i64 .and, .i64Const 0, .intRel .i64 .ne]
def limitTest (idx : List Instr) (most : Nat) : List Instr := idx ++ [.i32Const (BitVec.ofNat 32 most), .intRel .i32 .gtU]
def limitTest64 (idx : List Instr) (most : Nat) : List Instr := idx ++ [.i64Const (BitVec.ofNat 64 most), .intRel .i64 .gtU]

theorem align_test {i e : Nat} {v : BitVec 32} (hi : ls[i]? = some (.i32 v)) (he : e < 32) :
    ∃ x, line most (alignTest i (2 ^ e)) ⟨ls, st, m⟩ = some ⟨ls, .i32 x :: st, m⟩ ∧ (decide (v.toNat % 2 ^ e ≠ 0) = true ↔ x ≠ 0) := by
  refine ⟨v &&& BitVec.ofNat 32 (2 ^ e - 1), ?_, ?_⟩
  · unfold alignTest; rw [line_cons (line_get (c := ⟨ls, st, m⟩) hi)]; rfl
  · rw [decide_eq_true_eq, ← mask_mod v he]
    exact not_congr ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

theorem align_test64 {i e : Nat} {v : BitVec 64} (hi : ls[i]? = some (.i64 v)) (he : e < 64) :
    line most (alignTest64 i (2 ^ e)) ⟨ls, st, m⟩ = some ⟨ls, bool (decide (v.toNat % 2 ^ e ≠ 0)) :: st, m⟩ := by
  unfold alignTest64
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hi), line_cons (c' := ⟨ls, .i64 (BitVec.ofNat 64 (2 ^ e - 1)) :: .i64 v :: st, m⟩) rfl,
    line_cons (c' := ⟨ls, .i64 (v &&& BitVec.ofNat 64 (2 ^ e - 1)) :: st, m⟩) rfl, line_cons (c' := ⟨ls, .i64 0 :: .i64 (v &&& BitVec.ofNat 64 (2 ^ e - 1)) :: st, m⟩) rfl]
  have h : IntRel.ne.eval (v &&& BitVec.ofNat 64 (2 ^ e - 1)) 0 = decide (v.toNat % 2 ^ e ≠ 0) := by
    rw [eval_ne, Bool.eq_iff_iff, decide_eq_true_eq, ← mask_mod v he, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact not_congr ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [← h]; rfl

theorem limit_test {idx : List Instr} {ls' : List Value} {v : BitVec 32} {top : Nat} (hi : line most idx ⟨ls, st, m⟩ = some ⟨ls', .i32 v :: st, m⟩) (ht : top < 2 ^ 32) :
    line most (limitTest idx top) ⟨ls, st, m⟩ = some ⟨ls', bool (decide (top < v.toNat)) :: st, m⟩ := by
  unfold limitTest
  rw [line_append, hi, Option.bind_some, line_cons (c' := ⟨ls', .i32 (BitVec.ofNat 32 top) :: .i32 v :: st, m⟩) rfl]
  have h : IntRel.gtU.eval v (BitVec.ofNat 32 top) = decide (top < v.toNat) := by
    rw [rel_num false (o := .gt) (r := .gtU) rfl]
    show decide (((BitVec.ofNat 32 top).toNat : Int) < (v.toNat : Int)) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    exact decide_eq_decide.mpr Int.ofNat_lt
  rw [← h]; rfl

theorem limit_test64 {idx : List Instr} {ls' : List Value} {v : BitVec 64} {top : Nat} (hi : line most idx ⟨ls, st, m⟩ = some ⟨ls', .i64 v :: st, m⟩) (ht : top < 2 ^ 64) :
    line most (limitTest64 idx top) ⟨ls, st, m⟩ = some ⟨ls', bool (decide (top < v.toNat)) :: st, m⟩ := by
  unfold limitTest64
  rw [line_append, hi, Option.bind_some, line_cons (c' := ⟨ls', .i64 (BitVec.ofNat 64 top) :: .i64 v :: st, m⟩) rfl]
  have h : IntRel.gtU.eval v (BitVec.ofNat 64 top) = decide (top < v.toNat) := by
    rw [rel_num false (o := .gt) (r := .gtU) rfl]
    show decide (((BitVec.ofNat 64 top).toNat : Int) < (v.toNat : Int)) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    exact decide_eq_decide.mpr Int.ofNat_lt
  rw [← h]; rfl

def spotCode (base idx : List Instr) (w off : Nat) : List Instr :=
  base ++ (idx ++ (scaleCode w ++ ([.intBin .i32 .add] ++ if off = 0 then [] else [.i32Const (BitVec.ofNat 32 off), .intBin .i32 .add])))

theorem spot_line {base idx : List Instr} {p i w off : Nat} (hb : line most base ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 p) :: st, m⟩)
    (hi : ∀ st, line most idx ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 i) :: st, m⟩) :
    line most (spotCode base idx w off) ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 (p + i * w + off)) :: st, m⟩ := by
  unfold spotCode
  rw [line_append, hb, Option.bind_some, line_append, hi, Option.bind_some, line_append, scale_line, Option.bind_some, line_append,
    show line most [.intBin .i32 .add] ⟨ls, .i32 (BitVec.ofNat 32 (i * w)) :: .i32 (BitVec.ofNat 32 p) :: st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 p + BitVec.ofNat 32 (i * w)) :: st, m⟩ from rfl,
    Option.bind_some, ← BitVec.ofNat_add]
  by_cases h : off = 0
  · rw [ite_eq_left h, h, Nat.add_zero]; rfl
  · rw [ite_eq_right h, BitVec.ofNat_add _ off]; rfl

def boundsTest (pre : List Instr) (idx : Instr) (l k : Nat) : List Instr :=
  pre ++ [.localGet l, .i64Const (BitVec.ofNat 64 k), .intRel .i64 .ltU, idx, .localGet l, .i64Const (BitVec.ofNat 64 k), .intBin .i64 .sub, .intRel .i64 .gtU, .intBin .i32 .or]

theorem bounds_test {pre : List Instr} {idx : Instr} {ls' : List Value} {i len : BitVec 64} {l k : Nat} (hp : line most pre ⟨ls, st, m⟩ = some ⟨ls', st, m⟩) (hk : k < 2 ^ 64)
    (hi : ∀ st m, line most [idx] ⟨ls', st, m⟩ = some ⟨ls', .i64 i :: st, m⟩) (hl : ls'[l]? = some (.i64 len)) :
    line most (boundsTest pre idx l k) ⟨ls, st, m⟩ = some ⟨ls', bool (decide (¬ i.toNat + k ≤ len.toNat)) :: st, m⟩ := by
  unfold boundsTest
  rw [line_append, hp, Option.bind_some, ← past_test len i hk, line_cons (line_get (c := ⟨ls', st, m⟩) hl), line_cons (c' := ⟨ls', .i64 (BitVec.ofNat 64 k) :: .i64 len :: st, m⟩) rfl,
    line_cons (c' := ⟨ls', bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl, line_cons (hi _ _), line_cons (line_get (c := ⟨ls', _, m⟩) hl),
    line_cons (c' := ⟨ls', .i64 (BitVec.ofNat 64 k) :: .i64 len :: .i64 i :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl,
    line_cons (c' := ⟨ls', .i64 (len - BitVec.ofNat 64 k) :: .i64 i :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl,
    line_cons (c' := ⟨ls', bool (IntRel.gtU.eval i (len - BitVec.ofNat 64 k)) :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl]
  exact orBools _ _

theorem judged_bool {t : List Instr} {ts : List (List Instr)} {b : Bool} {bs : List Bool} {l1 ls' : List Value} (h : line most t ⟨ls, st, m⟩ = some ⟨l1, bool b :: st, m⟩)
    (k : Judged most st m l1 ts bs ls') : Judged most st m ls (t :: ts) (b :: bs) ls' :=
  ⟨l1, if b then 1 else 0, h, by cases b <;> simp, k⟩

theorem alignedLoad_plain {i b l src fp off d e w : Nat} {v len ptr : BitVec 64} {F pd : BitVec 32} {trap : List Instr} (ht : trap.all Instr.open_ = true) (hi : ls[i]? = some (.i64 v)) (hb : ls[b]? = some (.i64 ptr))
    (hl : ls[l]? = some (.i64 len)) (hf : ls[fp]? = some (.i32 F)) (hpd : pd = F + BitVec.ofNat 32 off) (he : e < 64) (hd : d < ls.length) (hs : src < ls.length) (hsd : src ≠ d) (hsf : src ≠ fp) (hms : m.size < 2 ^ 32)
    (hr : ptr.toNat + len.toNat * w ≤ m.size) (hdm : pd.toNat + 2 ^ e * w ≤ m.size) :
    if v.toNat % 2 ^ e ≠ 0 ∨ ¬ v.toNat + 2 ^ e ≤ len.toNat then
      Stops most (reachLoad [alignTest64 i (2 ^ e), boundsTest [] (.localGet i) l (2 ^ e)] (spotCode [.localGet b, .cvt .wrap] [.localGet i, .cvt .wrap] w 0) src fp off d (2 ^ e * w) trap) ⟨ls, st, m⟩ trap
    else ∃ m', run most (reachLoad [alignTest64 i (2 ^ e), boundsTest [] (.localGet i) l (2 ^ e)] (spotCode [.localGet b, .cvt .wrap] [.localGet i, .cvt .wrap] w 0) src fp off d (2 ^ e * w) trap) ⟨ls, st, m⟩ =
        some ⟨(ls.set src (.i32 (BitVec.ofNat 32 (ptr.toNat + v.toNat * w)))).set d (.i32 pd), st, m'⟩ ∧ m.Wrote m' pd.toNat (m.slice (ptr.toNat + v.toNat * w) (2 ^ e * w)) := by
  have h1 := align_test64 (most := most) (st := st) (m := m) hi he
  have h2 := bounds_test (most := most) (st := st) (m := m) (pre := []) (idx := .localGet i) (i := v) (len := len) (l := l) (k := 2 ^ e) (ls' := ls) rfl (Nat.pow_lt_pow_right (by decide) he)
    (fun st m => line_get (c := ⟨ls, st, m⟩) hi) hl
  have q := reach_load (ts := [alignTest64 i (2 ^ e), boundsTest [] (.localGet i) l (2 ^ e)]) (bs := [decide (v.toNat % 2 ^ e ≠ 0), decide (¬ v.toNat + 2 ^ e ≤ len.toNat)]) (ls' := ls) (addr := spotCode [.localGet b, .cvt .wrap] [.localGet i, .cvt .wrap] w 0) (p := ptr.toNat + v.toNat * w)
    (len := 2 ^ e * w) ht (judged_bool h1 (judged_bool h2 (show Judged most st m ls [] [] ls from rfl))) (fun h => by
      simp only [List.any_cons, List.any_nil, Bool.or_false, id, Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at h
      have h3 : (v.toNat + 2 ^ e) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ h.2
      rw [Nat.add_mul] at h3
      exact ⟨spot_line (off := 0) (wrapped hb) fun st => wrapped hi, by omega⟩) hf hpd hd hs hsd hsf hms hdm
  have e1 : ([decide (v.toNat % 2 ^ e ≠ 0), decide (¬ v.toNat + 2 ^ e ≤ len.toNat)].any id = true) ↔ (v.toNat % 2 ^ e ≠ 0 ∨ ¬ v.toNat + 2 ^ e ≤ len.toNat) := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, id, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : v.toNat % 2 ^ e ≠ 0 ∨ ¬ v.toNat + 2 ^ e ≤ len.toNat
  · rw [ite_eq_left (e1.mpr h)] at q; rw [ite_eq_left h]; exact q
  · rw [ite_eq_right (fun c => h (e1.mp c))] at q; rw [ite_eq_right h]; exact q

end

end Wasm.VecIr

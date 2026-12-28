import Wasm.VecStops

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g ga gb : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def twoIn (R : Regs) (ga gb : Bool) (s : Shape) (al j : Nat) : List Instr :=
  (laneIn R.a (laneLoad ga s) al s.bytes j ++ [.localSet (R.x j)]) ++ (laneIn R.b (laneLoad gb s) al s.bytes j ++ [.localSet (R.y j)])

theorem twoIn_line (hf : Fits R N n) {b' : Nat} (ha : Room m pa pd (n * s.bytes) (n * b')) (hb : Room m pb pd (n * s.bytes) (n * b')) (hl : Held R N pa (.i32 pb) pd ls)
    {j al : Nat} (hj : j < n) (f : Nat → Nat) : ∃ ls', Held R N pa (.i32 pb) pd ls' ∧
      line most (twoIn R ga gb s al j) ⟨ls, st, m.puts pd.toNat b' f j⟩ = some ⟨ls', st, m.puts pd.toNat b' f j⟩ ∧
      ls'[R.x j]? = some ((laneLoad ga s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)) ∧
      ls'[R.y j]? = some ((laneLoad gb s).value (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)) := by
  have k1 := hl.set (hf.x j hj) ((laneLoad ga s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
  have k2 := k1.set (hf.y j hj) ((laneLoad gb s).value (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j))
  have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
  have sy : R.y j < (ls.set (R.x j) ((laneLoad ga s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))).length := by rw [k1.size]; exact (hf.y j hj).size
  refine ⟨_, k2, ?_, by rw [List.getElem?_set_ne (hf.xy j hj).symm, List.getElem?_set_self sx], by rw [List.getElem?_set_self sy]⟩
  unfold twoIn
  rw [line_append, line_append, laneIn_line hl.a (laneLoad_bytes ga s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_set sx, Option.bind_some,
    line_append, laneIn_line k1.b (laneLoad_bytes gb s) hj hb.a (hb.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_set sy]

theorem first_error {α ε : Type} (F : Nat → Except ε α) : ∀ n, (∀ i, i < n → ∃ y, F i = .ok y) ∨ ∃ k e, k < n ∧ F k = .error e ∧ ∀ i, i < k → ∃ y, F i = .ok y
  | 0 => .inl fun i hi => absurd hi (Nat.not_lt_zero i)
  | n + 1 => by
    rcases first_error F n with h | ⟨k, e, hk, he, h⟩
    · cases hn : F n with
      | ok y =>
        refine .inl fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
        · exact h i h'
        · exact ⟨y, hn⟩
      | error e => exact .inr ⟨n, e, Nat.lt_succ_self n, hn, h⟩
    · exact .inr ⟨k, e, Nat.lt_succ_of_lt hk, he, h⟩

def Lane2 (most : Nat) (s : Shape) (R : Regs) (j : Nat) (ga gb : Bool) (a b : Nat) (trap : TrapKind → List Instr) (code : List Part) (o : Except TrapKind Nat) : Prop :=
  ∀ (ls st : List Value) (m : Memory), ls[R.x j]? = some ((laneLoad ga s).value a) → ls[R.y j]? = some ((laneLoad gb s).value b) →
    match o with
    | .ok z => ∃ v z', run most code ⟨ls, st, m⟩ = some ⟨ls, v :: st, m⟩ ∧ (laneStore s).number v = some z' ∧ z' % 256 ^ s.bytes = z % 256 ^ s.bytes
    | .error e => Stops most code ⟨ls, st, m⟩ (trap e)

def Brings (R : Regs) (most N : Nat) (pa : BitVec 32) (w : Value) (pd : BitVec 32) (m : Memory) (st : List Value) (s : Shape) (ga gb : Bool) (A B : Nat → Nat) (inp : List Instr) (j : Nat) : Prop :=
  ∀ (f : Nat → Nat) ls, Held R N pa w pd ls → ∃ ls', Held R N pa w pd ls' ∧
    line most inp ⟨ls, st, m.puts pd.toNat (Shape.bytes s) f j⟩ = some ⟨ls', st, m.puts pd.toNat (Shape.bytes s) f j⟩ ∧
    ls'[R.x j]? = some ((laneLoad ga s).value (A j)) ∧ ls'[R.y j]? = some ((laneLoad gb s).value (B j))

theorem guarded_of {F : Nat → Except TrapKind Nat} {code : Nat → List Part} {inp : Nat → List Instr} {A B : Nat → Nat} {trap : TrapKind → List Instr} (hf : Fits R N n)
    {ar : Nat} (hd : pd.toNat + n * s.bytes ≤ m.size) (hi : ∀ j, j < n → Brings R most N pa w pd m st s ga gb A B (inp j) j) (hl : Held R N pa w pd ls)
    (h : ∀ j, j < n → Lane2 most s R j ga gb (A j) (B j) trap (code j) (F j)) :
    (∃ ls' m' bs, Held R N pa w pd ls' ∧
      run most ((List.range n).flatMap fun j => (.do_ (inp j) :: code j) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧ ((List.range n).mapM F).map (fun l => l.flatMap (Ir.bytes s.bytes)) = .ok bs) ∨
    ∃ e, Stops most ((List.range n).flatMap fun j => (.do_ (inp j) :: code j) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]) ⟨ls, st, m⟩ (trap e) ∧
      (List.range n).mapM F = .error e := by
  let f := fun j => match F j with | .ok z => z | .error _ => 0
  have one : ∀ j, j < n → (∃ y, F j = .ok y) → ∀ ls, Held R N pa w pd ls → ∃ ls' v z, Held R N pa w pd ls' ∧
      run most (.do_ (inp j) :: code j) ⟨ls, st, m.puts pd.toNat s.bytes f j⟩ = some ⟨ls', v :: st, m.puts pd.toNat s.bytes f j⟩ ∧
      (laneStore s).number v = some z ∧ z % 256 ^ s.bytes = f j % 256 ^ s.bytes := by
    intro j hj hy ls hl
    obtain ⟨y, hy⟩ := hy
    obtain ⟨l1, h1, e1, hx, hy'⟩ := hi j hj f ls hl
    have q := h j hj l1 st (m.puts pd.toNat s.bytes f j) hx hy'
    rw [hy] at q
    obtain ⟨v, z, e2, e3, e4⟩ := q
    refine ⟨l1, v, z, h1, by rw [run_do e1, e2], e3, ?_⟩
    have hfj : f j = y := by show (match F j with | .ok z => z | .error _ => 0) = y; rw [hy]
    rw [hfj]; exact e4
  rcases first_error F n with hok | ⟨c, e, hc, he, hok⟩
  · left
    obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (n := n) (ar := ar) (calc_ := fun j => .do_ (inp j) :: code j) (f := f) (laneStore_bytes s) hf.t hd
      (fun j hj => one j hj (hok j hj)) hl
    refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
    rw [mapM_ok (g := f) fun i hi => by
      obtain ⟨y, hy⟩ := hok i (List.mem_range.mp hi)
      show F i = .ok (match F i with | .ok z => z | .error _ => 0)
      rw [hy]]
    show Except.ok ((List.map f (List.range n)).flatMap (Ir.bytes s.bytes)) = _
    rw [List.flatMap_map]; rfl
  · right
    refine ⟨e, ?_, mapM_error hc he hok⟩
    refine calc_stops (f := f) (laneStore_bytes s) hf.t hd hc (fun j hj => one j (by omega) (hok j hj)) (fun ls hl => ?_) hl
    obtain ⟨l1, h1, e1, hx, hy'⟩ := hi c hc f ls hl
    have q := h c hc l1 st (m.puts pd.toNat s.bytes f c) hx hy'
    rw [he] at q
    exact Stops.after (xs := [.do_ (inp c)]) (by rw [run_one]; exact e1) q

theorem two_brings (hf : Fits R N n) (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {j al : Nat} (hj : j < n) :
    Brings R most N pa (.i32 pb) pd m st s ga gb (cell s.bytes (m.slice pa.toNat (n * s.bytes))) (cell s.bytes (m.slice pb.toNat (n * s.bytes))) (twoIn R ga gb s al j) j :=
  fun f _ hl => twoIn_line hf ha hb hl hj f

theorem run_two {xs : List Instr} {is : List Instr} {c d : Cfg} {st' : List Value} (h : line most xs c = some ⟨d.locals, .i32 0 :: st', d.mem⟩)
    (hd : d.stack = st') (ha : is.all Instr.open_ = true) (ps : List Part) : run most (.do_ xs :: .when_ is :: ps) c = run most ps d := by
  rw [run_do h]
  refine run_cons ?_
  show (if is.all Instr.open_ then _ else none) = _
  rw [ite_eq_left ha, ite_eq_right (by decide), ← hd]

end

end Wasm.VecIr

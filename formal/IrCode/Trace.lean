import IrCode.Place
import IrCode.Ranges
set_option autoImplicit false

namespace Ir.Code

def Block.size : Nat := 400
def Block.origin : Nat := 24
def Block.ring : Nat := 32
def Block.ringEnd : Nat := 160

structure InThread (m : Mem) : Prop where
  room : Room m m.thread Block.size
  this : ∀ (k : Nat) (b : UInt8), (bytes 8 m.thread.toNat)[k]? = some b → m.byte (m.thread + BitVec.ofNat 64 k) = some b

def InTrace (m : Mem) (x : Word) : Prop := Block.origin ≤ (x - m.thread).toNat ∧ (x - m.thread).toNat < Block.ringEnd

structure Traced (m n : Mem) : Prop where
  live : n.live = m.live
  thread : n.thread = m.thread
  rest : ∀ x, ¬ InTrace m x → n.byte x = m.byte x

theorem Traced.refl (m : Mem) : Traced m m := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Traced.trans {a b c : Mem} (h : Traced a b) (k : Traced b c) : Traced a c where
  live := k.live.trans h.live
  thread := k.thread.trans h.thread
  rest x hx := (k.rest x (by unfold InTrace at *; rw [h.thread]; exact hx)).trans (h.rest x hx)

theorem Traced.write {m : Mem} {k : Nat} {cs : Cells} (h1 : Block.origin ≤ k) (h2 : k + cs.length ≤ Block.ringEnd) :
    Traced m (m.write (m.thread + BitVec.ofNat 64 k) cs) where
  live := Mem.write_live _ _ _
  thread := write_thread _ _ _
  rest x hx := write_away (fun ⟨a, b⟩ => hx ⟨by omega, by omega⟩) (by unfold Block.ringEnd at h2; omega)

theorem InThread.keep {m n : Mem} (h : InThread m) (t : Traced m n) : InThread n where
  room := by rw [t.thread]; exact h.room.same t.live
  this k b hb := by
    rw [t.thread] at hb ⊢
    have hk : k < 8 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [bytes] using this
    rw [t.rest]
    · exact h.this k b hb
    · unfold InTrace Block.origin
      have := m.thread.isLt
      rw [dist, past]
      omega

theorem nat_bytes : ∀ (n z : Nat), nat (bytes n z) = z % 256 ^ n
  | 0, z => by simp [nat, bytes, Nat.mod_one]
  | n + 1, z => by
    have := nat_bytes n (z / 256)
    unfold nat at *
    simp only [bytes, List.foldr_cons, this]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    simp

theorem read_bytes {m : Mem} {a : Word} {fill : Raw} {n z : Nat}
    (h : ∀ (k : Nat) (b : UInt8), (bytes n z)[k]? = some b → m.byte (a + BitVec.ofNat 64 k) = some b) :
    (m.raw a fill).nat 0 n = z % 256 ^ n := by
  rw [← nat_bytes]
  unfold Raw.nat
  congr 1
  have len : ∀ n z, (bytes n z).length = n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro z; simp [bytes, ih]
  apply List.ext_getElem?
  intro i
  unfold Raw.at
  rw [List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi]
    have h1 : i < (bytes n z).length := by rw [len]; exact hi
    rw [List.getElem?_eq_getElem h1]
    simp only [Option.map_some, Mem.raw, Nat.zero_add]
    rw [h i _ (List.getElem?_eq_getElem h1)]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [len]; omega)]
    rfl

theorem rep64 (n : Nat) : (IT.mk false 64).rep (n : Int) = n % 2 ^ 64 := by
  show ((n : Int) % (2 ^ 64 : Nat)).toNat = _
  omega

theorem wrap_size (n : Nat) : (IT.mk false 64).wrap (n : Int) = ((n % 2 ^ 64 : Nat) : Int) := by
  show (if false = true ∧ _ then _ else _) = _
  rw [ite_eq_right (by simp)]
  exact congrArg _ (rep64 n)

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem act_thread {F : Fixed} {B : Tables} {fill : Raw} {t : Ty} (h : InThread m) (hs : B.selfThread = true)
    (hk : B.types.key t = .int false .size) (hl : (B.types.lay t).size = 8) :
    act F B m fill .threadBlock (some t) [] [] = .val (some (.int m.thread.toNat)) m := by
  show (if B.selfThread = true then loadAt B.types m fill m.thread t else _) = _
  rw [ite_eq_left hs]
  unfold loadAt
  rw [hl, h.room.start 8 (by decide) false]
  dsimp only
  unfold Types.load Types.depth Types.decode
  rw [hk]
  dsimp only
  show Act.val (some (Val.int ((IT.mk false 64).wrap ((m.raw m.thread fill).nat 0 8)))) m = _
  rw [read_bytes h.this]
  rw [Nat.mod_eq_of_lt m.thread.isLt, wrap_size, Nat.mod_eq_of_lt m.thread.isLt]

end

def ptrAt (T : Types) (t : Ty) : Bool := match T.key t with | .ptr _ _ | .ref _ _ => true | _ => false

theorem cast_ptr {T : Types} {t : Ty} {n : Nat} (h : ptrAt T t = true) :
    Cast.run T t .exact (.int (n : Int)) = .addr (BitVec.ofNat 64 n) := by
  unfold ptrAt at h
  unfold Cast.run
  cases hk : T.key t with
  | ptr w u => rfl
  | ref w u => rfl
  | _ => rw [hk] at h; cases h

theorem cast_ptr_addr {T : Types} {t : Ty} {a : Word} (h : ptrAt T t = true) : Cast.run T t .exact (.addr a) = .addr a := by
  unfold ptrAt at h
  unfold Cast.run
  cases hk : T.key t with
  | ptr w u => rfl
  | ref w u => rfl
  | _ => rw [hk] at h; cases h

theorem cast_size {T : Types} {t : Ty} {n : Nat} (h : T.key t = .int false .size) :
    Cast.run T t .exact (.int (n : Int)) = .int ((n % 2 ^ 64 : Nat) : Int) := by
  unfold Cast.run; rw [h]; exact congrArg Val.int (wrap_size n)

theorem cast_size_addr {T : Types} {t : Ty} {a : Word} (h : T.key t = .int false .size) :
    Cast.run T t .exact (.addr a) = .int (a.toNat : Int) := by
  unfold Cast.run; rw [h]
  refine congrArg Val.int ((wrap_size a.toNat).trans ?_)
  rw [Nat.mod_eq_of_lt a.isLt]

section
variable {T : Types} {t u : Ty} {a b : Nat}

theorem size_add (h : T.key t = .int false .size) : Total.run T t u .addWrap (.int a) (.int b) = .int (((a + b) % 2 ^ 64 : Nat) : Int) := by
  show (T.key t).val ((T.key t).it.wrap ((a : Int) + b)) = _
  rw [h]
  exact congrArg Val.int (wrap_size (a + b))

theorem size_mul (h : T.key t = .int false .size) : Total.run T t u .mulWrap (.int a) (.int b) = .int (((a * b) % 2 ^ 64 : Nat) : Int) := by
  show (T.key t).val ((T.key t).it.wrap ((a : Int) * b)) = _
  rw [h]
  exact congrArg Val.int (wrap_size (a * b))

theorem size_mul_lit (h : T.key t = .int false .size) {z : Int} (hz : 0 ≤ z) :
    Total.run T t u .mulWrap (.int a) (.int z) = .int (((a * z.toNat) % 2 ^ 64 : Nat) : Int) := by
  rw [← size_mul (u := u) h, Int.toNat_of_nonneg hz]

theorem size_and_lit (h : T.key t = .int false .size) {z : Int} (hz : 0 ≤ z) :
    Total.run T t u .and (.int a) (.int z) = .int (((a % 2 ^ 64) &&& (z.toNat % 2 ^ 64) : Nat) : Int) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep a) ((T.key t).it.rep z))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap (Nat.land ((IT.mk false 64).rep a) ((IT.mk false 64).rep z) : Nat)) = _
  have : Nat.land (a % 2 ^ 64) (z.toNat % 2 ^ 64) < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  rw [← Int.toNat_of_nonneg hz, rep64, rep64, wrap_size, Nat.mod_eq_of_lt this]
  rfl

theorem wrap32_lit (h : T.key t = .int false .w32) {z : Int} (hz : 0 ≤ z) :
    Total.run T t u .addWrap (.int a) (.int z) = .int (((a + z.toNat) % 2 ^ 32 : Nat) : Int) := by
  show (T.key t).val ((T.key t).it.wrap ((a : Int) + z)) = _
  rw [h]
  show Val.int ((IT.mk false 32).wrap _) = _
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  congr 1
  omega

end

section
variable {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)}

theorem act_addrField {i : Nat} {a : Word} : act F B m fill (.addrField i) ty tys [.addr a] =
    .val (some (.addr (a + BitVec.ofNat 64 (B.types.offset ((tys.getD 0 none).getD 0) 0 i)))) m := rfl
theorem act_store {a : Word} {v : Val} : act F B m fill .store ty tys [.addr a, v] =
    storeAt B.types m a (B.types.pointee ((tys.getD 0 none).getD 0)) v := rfl
theorem act_load {a : Word} : act F B m fill .load ty tys [.addr a] = loadAt B.types m fill a (ty.getD 0) := rfl

def within (T : Types) (t : Ty) (k s : Nat) : Bool := decide (k + (T.lay t).size ≤ s)

theorem store_in {T : Types} {n : Mem} {b : Word} {k s : Nat} {t : Ty} {v : Val} (h : Room n b s) (hl : m.live = n.live)
    (hk : within T t k s = true) : storeAt T m (b + BitVec.ofNat 64 k) t v = .val none (m.write (b + BitVec.ofNat 64 k) (T.store t v)) := by
  unfold storeAt
  rw [(h.same hl).reach k _ (of_decide_eq_true hk) true]

theorem load_in {T : Types} {n : Mem} {b : Word} {k s : Nat} {t : Ty} (h : Room n b s) (hl : m.live = n.live)
    (hk : within T t k s = true) : loadAt T m fill (b + BitVec.ofNat 64 k) t =
      .val (some (T.load t (m.raw (b + BitVec.ofNat 64 k) fill))) m := by
  unfold loadAt
  rw [(h.same hl).reach k _ (of_decide_eq_true hk) false]

theorem nat_lt : ∀ bs : List UInt8, nat bs < 256 ^ bs.length
  | [] => by simp [nat]
  | b :: bs => by
    have := nat_lt bs
    have hb := b.toNat_lt
    unfold nat at *
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    omega

def sized (T : Types) (t : Ty) (n : Nat) : Bool := (T.lay t).size == n

theorem plus_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

theorem store_at {T : Types} {t : Ty} {a : Word} {n : Nat} {v : Val} (h : m.reach a n true = none) (hs : sized T t n = true) :
    storeAt T m a t v = .val none (m.write a (T.store t v)) := by
  unfold sized at hs
  unfold storeAt
  rw [eq_of_beq hs, h]

theorem load_at {T : Types} {t : Ty} {a : Word} {n : Nat} (h : m.reach a n false = none) (hs : sized T t n = true) :
    loadAt T m fill a t = .val (some (T.load t (m.raw a fill))) m := by
  unfold sized at hs
  unfold loadAt
  rw [eq_of_beq hs, h]

theorem load_word {T : Types} {t : Ty} {r : Raw} (h : T.key t = .int false .w64) : T.load t r = word (UInt64.ofNat (r.nat 0 8)) := by
  unfold Types.load Types.depth Types.decode
  rw [h]
  show Val.int ((IT.mk false 64).wrap (r.nat 0 8 : Nat)) = Val.int _
  rw [wrap_size, UInt64.toNat_ofNat']

theorem cast_low {T : Types} {t : Ty} {x : UInt64} (h : T.key t = .int false .w32) : Cast.run T t .wrap (word x) = num (x.toNat % 2 ^ 32) := by
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 32).wrap (x.toNat : Int)) = Val.int _
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  rfl

theorem wrap_word (z : Int) : Val.int ((IT.mk false 64).wrap z) = word (UInt64.ofNat (z % 2 ^ 64).toNat) := by
  refine congrArg Val.int (wrap64 z _ ?_)
  rw [UInt64.toNat_ofNat']
  omega

def joined (a b : UInt64) : UInt64 := UInt64.ofNat (((IT.mk false 64).rep a.toNat ||| (IT.mk false 64).rep b.toNat : Nat) % 2 ^ 64 : Int).toNat
def moved (a b : UInt64) : UInt64 := UInt64.ofNat (((a.toNat : Int) * 2 ^ (IT.mk false 64).masked b.toNat) % 2 ^ 64).toNat

theorem run_or {T : Types} {t u : Ty} (h : T.key t = .int false .w64) (a b : UInt64) : Total.run T t u .or (word a) (word b) = word (joined a b) := by
  show (T.key t).val ((T.key t).it.wrap _) = _
  rw [h]
  exact wrap_word _

theorem run_shlWrap {T : Types} {t u : Ty} (h : T.key t = .int false .w64) (a b : UInt64) :
    Total.run T t u .shlWrap (word a) (word b) = word (moved a b) := by
  show (T.key t).val ((T.key t).it.wrap _) = _
  rw [h]
  exact wrap_word _

end

simproc_decl sizedOf (sized _ _ _) := closedValue
simproc_decl withinOf (within _ _ _ _) := closedValue
simproc_decl ptrOf (ptrAt _ _) := closedValue

macro "ir_mem" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ir_eval [act_addrField, act_store, act_load, ↓offsetOf, ↓pointeeOf, ↓layOf, ↓withinOf, ↓selfOf, ↓ptrOf, cast_ptr, cast_ptr_addr,
    cast_size, cast_size_addr, size_add, size_mul_lit, size_and_lit, wrap32_lit, Mem.write_live, write_thread, Nat.reduceLeDiff, $hs,*])

macro "ir_cell" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ir_mem [↓sizedOf, load_word, cast_low, run_or, run_shlWrap, plus_zero, $hs,*])

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem block_addr (a : Word) : BitVec.ofNat 64 a.toNat = a := by simp

theorem Callee.of {f : FnId} {as : List Val} {p : Post} {x : Fn} {bs : Array Block} (h : Spec W wcheck f as m p)
    (hx : wcheck.fn? f = some x) (hb : x.body = some bs) (ha : takes wcheck.tab.types x.head.params as = true)
    (hr : Fn.gives x ty = true) (hk : ∀ v n, p v n → K v n) : Callee W wcheck ty f as m K :=
  ⟨⟨x, bs, hx, hb, by unfold Head.fits; rw [ha]; exact hr⟩, h.mono hk⟩

theorem me.spec (h : InThread m) : Spec W wcheck wcheck.at.runtime.block.me [] m fun v n => v = some (.addr m.thread) ∧ n = m := by
  ir_open wcheck.runtime.block.me 10
  ir_cell [act_thread h, block_addr]

theorem me.call (h : InThread m) (hr : Fn.gives wcheck.runtime.block.me ty = true) :
    Callee W wcheck ty wcheck.at.runtime.block.me [] m K ↔ K (some (.addr m.thread)) m :=
  Callee.iff (me.spec h) rfl rfl rfl hr

theorem inside64.spec (a : Word) : Spec W wcheck wcheck.at.std.cell.UnsafeCell.get_u64 [.addr a] m
    fun v n => v = some (.addr a) ∧ n = m := by
  ir_open wcheck.std.cell.UnsafeCell.get_u64 10
  ir_cell []

theorem inside64.call {a : Word} (hr : Fn.gives wcheck.std.cell.UnsafeCell.get_u64 ty = true) :
    Callee W wcheck ty wcheck.at.std.cell.UnsafeCell.get_u64 [.addr a] m K ↔ K (some (.addr a)) m :=
  Callee.iff (inside64.spec a) rfl rfl rfl hr

theorem inside32.spec (a : Word) : Spec W wcheck wcheck.at.std.cell.UnsafeCell.get_u32 [.addr a] m
    fun v n => v = some (.addr a) ∧ n = m := by
  ir_open wcheck.std.cell.UnsafeCell.get_u32 10
  ir_cell []

theorem inside32.call {a : Word} (hr : Fn.gives wcheck.std.cell.UnsafeCell.get_u32 ty = true) :
    Callee W wcheck ty wcheck.at.std.cell.UnsafeCell.get_u32 [.addr a] m K ↔ K (some (.addr a)) m :=
  Callee.iff (inside32.spec a) rfl rfl rfl hr

theorem cells.spec (a : Word) : Spec W wcheck wcheck.at.std.cell.Cell.cells_u32_32 [.addr a] m
    fun v n => v = some (.addr a) ∧ n = m := by
  ir_open wcheck.std.cell.Cell.cells_u32_32 10
  ir_cell []

theorem cells.call {a : Word} (hr : Fn.gives wcheck.std.cell.Cell.cells_u32_32 ty = true) :
    Callee W wcheck ty wcheck.at.std.cell.Cell.cells_u32_32 [.addr a] m K ↔ K (some (.addr a)) m :=
  Callee.iff (cells.spec a) rfl rfl rfl hr

theorem set64.spec {a : Word} (x : UInt64) (h : m.reach a 8 true = none) : Spec W wcheck wcheck.at.std.cell.Cell.set_u64 [.addr a, word x] m
    fun r n => r = none ∧ n = m.write a (wcheck.types.store 0 (word x)) := by
  ir_open wcheck.std.cell.Cell.set_u64 10
  ir_cell [↓inside64.call, store_at h]
  rfl

theorem set64.call {a : Word} {x : UInt64} (h : m.reach a 8 true = none) (hr : Fn.gives wcheck.std.cell.Cell.set_u64 ty = true) :
    Callee W wcheck ty wcheck.at.std.cell.Cell.set_u64 [.addr a, word x] m K ↔ K none (m.write a (wcheck.types.store 0 (word x))) :=
  Callee.iff (set64.spec x h) rfl rfl (by ir_fits [wcheck.std.cell.Cell.set_u64, made]; rfl) hr

theorem set32.spec {a : Word} (s : Nat) (h : m.reach a 4 true = none) : Spec W wcheck wcheck.at.std.cell.Cell.set_u32 [.addr a, num s] m
    fun r n => r = none ∧ n = m.write a (wcheck.types.store 7 (num s)) := by
  ir_open wcheck.std.cell.Cell.set_u32 10
  ir_cell [↓inside32.call, store_at h]
  rfl

theorem set32.call {a : Word} {s : Nat} (hs : s < 2 ^ 32) (h : m.reach a 4 true = none) (hr : Fn.gives wcheck.std.cell.Cell.set_u32 ty = true) :
    Callee W wcheck ty wcheck.at.std.cell.Cell.set_u32 [.addr a, num s] m K ↔ K none (m.write a (wcheck.types.store 7 (num s))) :=
  Callee.iff (set32.spec s h) rfl rfl (by ir_fits [wcheck.std.cell.Cell.set_u32, made, num, hs]; rfl) hr

theorem get64.spec {a : Word} (h : m.reach a 8 false = none) : Spec W wcheck wcheck.at.std.cell.Cell.get_u64 [.addr a] m
    fun v n => (∃ x, v = some (word x)) ∧ n = m := by
  ir_open wcheck.std.cell.Cell.get_u64 10
  ir_cell [↓inside64.call, load_at h]
  exact fun _ => ⟨_, rfl⟩

theorem get64.call {a : Word} (h : m.reach a 8 false = none) (hr : Fn.gives wcheck.std.cell.Cell.get_u64 ty = true)
    (hk : ∀ x, K (some (word x)) m) : Callee W wcheck ty wcheck.at.std.cell.Cell.get_u64 [.addr a] m K :=
  Callee.of (get64.spec h) rfl rfl rfl hr fun _ _ ⟨⟨x, e⟩, f⟩ => e ▸ f ▸ hk x

theorem vias.spec {a : Word} (h : m.reach a 8 false = none) : Spec W wcheck wcheck.at.runtime.block.Trail.vias [.addr a] m
    fun v n => (∃ k, k < 2 ^ 32 ∧ v = some (num k)) ∧ n = m := by
  ir_open wcheck.runtime.block.Trail.vias 10
  ir_cell []
  refine get64.call h rfl fun x => ?_
  ir_cell []
  exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩

theorem vias.call {a : Word} (h : m.reach a 8 false = none) (hr : Fn.gives wcheck.runtime.block.Trail.vias ty = true)
    (hk : ∀ k, k < 2 ^ 32 → K (some (num k)) m) : Callee W wcheck ty wcheck.at.runtime.block.Trail.vias [.addr a] m K :=
  Callee.of (vias.spec h) rfl rfl rfl hr fun _ _ ⟨⟨x, l, e⟩, f⟩ => e ▸ f ▸ hk x l

theorem err_site.spec {a : Word} (h : m.reach a 8 false = none) : Spec W wcheck wcheck.at.runtime.block.Trail.err_site [.addr a] m
    fun v n => (∃ k, k < 2 ^ 32 ∧ v = some (num k)) ∧ n = m := by
  ir_open wcheck.runtime.block.Trail.err_site 10
  ir_cell []
  refine get64.call h rfl fun x => ?_
  ir_cell []
  exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩

theorem err_site.call {a : Word} (h : m.reach a 8 false = none) (hr : Fn.gives wcheck.runtime.block.Trail.err_site ty = true)
    (hk : ∀ k, k < 2 ^ 32 → K (some (num k)) m) : Callee W wcheck ty wcheck.at.runtime.block.Trail.err_site [.addr a] m K :=
  Callee.of (err_site.spec h) rfl rfl rfl hr fun _ _ ⟨⟨x, l, e⟩, f⟩ => e ▸ f ▸ hk x l

def Put (m : Mem) (a : Word) (v : Option Val) (n : Mem) : Prop := v = none ∧ ∃ x, n = m.write a (wcheck.types.store 0 (word x))

theorem renew.spec {a : Word} (s : Nat) (h : m.reach a 8 true = none) : Spec W wcheck wcheck.at.runtime.block.Trail.renew [.addr a, num s] m (Put m a) := by
  ir_open wcheck.runtime.block.Trail.renew 10
  ir_cell [num, ↓set64.call h]
  exact ⟨rfl, _, rfl⟩

theorem renew.call {a : Word} {s : Nat} (hs : s < 2 ^ 32) (h : m.reach a 8 true = none) (hr : Fn.gives wcheck.runtime.block.Trail.renew ty = true)
    (hk : ∀ x, K none (m.write a (wcheck.types.store 0 (word x)))) : Callee W wcheck ty wcheck.at.runtime.block.Trail.renew [.addr a, num s] m K :=
  Callee.of (renew.spec s h) rfl rfl (by ir_fits [wcheck.runtime.block.Trail.renew, fn, num, hs]; rfl) hr
    fun _ _ ⟨e, x, f⟩ => e ▸ f ▸ hk x

theorem retrace.spec {a : Word} (s k : Nat) (h : m.reach a 8 true = none) :
    Spec W wcheck wcheck.at.runtime.block.Trail.retrace [.addr a, num s, num k] m (Put m a) := by
  ir_open wcheck.runtime.block.Trail.retrace 10
  ir_cell [num, ↓set64.call h]
  exact ⟨rfl, _, rfl⟩

theorem retrace.call {a : Word} {s k : Nat} (hs : s < 2 ^ 32) (hk' : k < 2 ^ 32) (h : m.reach a 8 true = none)
    (hr : Fn.gives wcheck.runtime.block.Trail.retrace ty = true) (hk : ∀ x, K none (m.write a (wcheck.types.store 0 (word x)))) :
    Callee W wcheck ty wcheck.at.runtime.block.Trail.retrace [.addr a, num s, num k] m K :=
  Callee.of (retrace.spec s k h) rfl rfl (by ir_fits [wcheck.runtime.block.Trail.retrace, fn, num, hs, hk']; rfl) hr
    fun _ _ ⟨e, x, f⟩ => e ▸ f ▸ hk x

def inTrace (T : Types) (t : Ty) (k : Nat) : Bool := decide (Block.origin ≤ k) && decide (k + (T.lay t).size ≤ Block.ringEnd)

theorem Traced.next {T : Types} {t : Ty} {v : Val} {k : Nat} {n : Mem} (h : Traced m n) (hk : inTrace T t k = true) :
    Traced m (n.write (m.thread + BitVec.ofNat 64 k) (T.store t v)) := by
  unfold inTrace at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have := Traced.write (m := n) (k := k) (cs := T.store t v) hk.1 (by rw [store_length]; exact hk.2)
  rw [h.thread] at this
  exact h.trans this

def ringAt (c : Nat) : Nat := Block.ring + (c % 2 ^ 64 % 2 ^ 64 &&& 31 % 2 ^ 64) * 4

theorem ringAt_le (c : Nat) : Block.ring ≤ ringAt c ∧ ringAt c + 4 ≤ Block.ringEnd := by
  have : (c % 2 ^ 64 % 2 ^ 64 &&& 31 % 2 ^ 64) ≤ 31 := Nat.and_le_right
  unfold ringAt Block.ring Block.ringEnd
  omega

theorem ring_in {T : Types} {t : Ty} {c : Nat} (h : sized T t 4 = true) : inTrace T t (ringAt c) = true := by
  have := ringAt_le c
  unfold sized at h
  unfold inTrace
  rw [eq_of_beq h]
  unfold Block.ring at this
  unfold Block.origin
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem ring_elem (a : Word) (c : Nat) : a + BitVec.ofNat 64 Block.ring + BitVec.ofNat 64 ((c % 2 ^ 64 % 2 ^ 64 &&& 31 % 2 ^ 64) * 4) =
    a + BitVec.ofNat 64 (ringAt c) := by
  unfold ringAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem act_elem {F : Fixed} {B : Tables} {fill : Raw} {t : Option Ty} {tys : List (Option Ty)} {a : Word} {n : Nat} :
    act F B m fill .addrElem t tys [.addr a, .int (n : Int)] =
      .val (some (.addr (a + BitVec.ofNat 64 (n * B.types.elem ((tys.getD 0 none).getD 0))))) m := by
  show Act.val (some (Val.addr (a + BitVec.ofInt 64 ((n : Int) * (B.types.elem ((tys.getD 0 none).getD 0) : Nat))))) m = _
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]

theorem restart.spec {s : Nat} (hs : s < 2 ^ 32) (h : InThread m) : Spec W wcheck wcheck.at.runtime.errtrace.restart [num s] m
    fun v n => v = none ∧ Traced m n := by
  ir_open wcheck.runtime.errtrace.restart 10
  ir_cell [↓me.call h]
  exact renew.call hs (h.room.reach 24 8 (by decide) true) rfl fun x => (Traced.refl m).next (k := 24) rfl

theorem push.spec {s : Nat} (hs : s < 2 ^ 32) (h : InThread m) : Spec W wcheck wcheck.at.runtime.errtrace.push [num s] m
    fun v n => v = none ∧ Traced m n := by
  ir_open wcheck.runtime.errtrace.push 10
  ir_cell [↓me.call h]
  refine vias.call (h.room.reach 24 8 (by decide) false) rfl fun k hk => ?_
  ir_cell [num, ↓cells.call]
  ir_cell [act_elem, ↓elemOf]
  have at_ := ring_elem m.thread k
  unfold Block.ring at at_
  rw [at_]
  have t1 : Traced m (m.write (m.thread + BitVec.ofNat 64 (ringAt k)) (wcheck.types.store 7 (num s))) :=
    (Traced.refl m).next (ring_in rfl)
  refine (set32.call hs (h.room.reach (ringAt k) 4 (Nat.le_trans (ringAt_le k).2 (by decide)) true) (ty := none) rfl).mpr ?_
  generalize m.write (m.thread + BitVec.ofNat 64 (ringAt k)) (wcheck.types.store 7 (num s)) = n at t1 ⊢
  have room : ∀ w, n.reach (m.thread + 24#64) 8 w = none := fun w => by
    rw [← t1.thread]
    exact (h.keep t1).room.reach 24 8 (by decide) w
  refine err_site.call (room false) rfl fun j hj => ?_
  ir_cell [num]
  exact retrace.call hj (Nat.mod_lt _ (by decide)) (room true) rfl fun x => t1.next (k := 24) rfl

theorem site_nat {z : Int} (h : 0 ≤ z ∧ z < 2 ^ 32) : Val.int z = num z.toNat ∧ z.toNat < 2 ^ 32 :=
  ⟨by rw [num, Int.toNat_of_nonneg h.1], by omega⟩

theorem restart.call {z : Int} (h : InThread m) (hk : ∀ n, Traced m n → K none n) (hz : 0 ≤ z ∧ z < 2 ^ 32)
    (hr : Fn.gives wcheck.runtime.errtrace.restart ty = true) : Callee W wcheck ty wcheck.at.runtime.errtrace.restart [.int z] m K := by
  rw [(site_nat hz).1]
  exact Callee.of (restart.spec (site_nat hz).2 h) rfl rfl (by ir_fits [wcheck.runtime.errtrace.restart, fn, num, (site_nat hz).2]) hr
    fun _ _ ⟨a, b⟩ => a ▸ hk _ b

theorem push.call {z : Int} (h : InThread m) (hk : ∀ n, Traced m n → K none n) (hz : 0 ≤ z ∧ z < 2 ^ 32)
    (hr : Fn.gives wcheck.runtime.errtrace.push ty = true) : Callee W wcheck ty wcheck.at.runtime.errtrace.push [.int z] m K := by
  rw [(site_nat hz).1]
  exact Callee.of (push.spec (site_nat hz).2 h) rfl rfl (by ir_fits [wcheck.runtime.errtrace.push, fn, num, (site_nat hz).2]) hr
    fun _ _ ⟨a, b⟩ => a ▸ hk _ b

def Kept {α : Type} (r : Except Nat α) (m n : Mem) : Prop := match r with
  | .ok _ => n = m
  | .error _ => Traced m n

end

end Ir.Code

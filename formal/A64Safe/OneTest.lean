import A64Safe.OutEnd
import A64Safe.OutRow

set_option autoImplicit false
set_option linter.unusedVariables false

namespace A64Safe.OneTest

open A64 A64Run

def got_rw.fn : OFn where
  js := [4]
  room := 0
  globs := [4]
  gmap := [(0, 0, 0)]
  u := {
    code := [.page 0 1, .gotLo 0 0 1 0, .word 0xb9400001#32, .word 0xb9000001#32, .word 0x52800000#32, .word 0xd65f03c0#32]
    sig := ⟨[], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def got_rw.blocks : List Blk :=
  [⟨[.load 2 ⟨.w, false, .w⟩ (.var .x 0),
     .store 3 .w (.var .x 0) .w (.var .w 1)],
    .ret (.lit 0)⟩]

def got_rw.with (code : List Slot) : OFn := { got_rw.fn with u := { got_rw.fn.u with code := code } }

theorem got_rw.checked : got_rw.fn.checkG got_rw.blocks = true := by kernel_rfl

theorem got_rw.no_target : ({ got_rw.fn with gmap := [] }).checkG got_rw.blocks = false := by kernel_rfl

theorem got_rw.other_place : ({ got_rw.fn with gmap := [(0, 0, 4)] }).checkG got_rw.blocks = false := by kernel_rfl

theorem got_rw.slot_is_lent : ({ got_rw.fn with gmap := [(0, 0, 0), (1, 0, 0)] }).checkG got_rw.blocks = false := by kernel_rfl

theorem got_rw.other_slot :
    (got_rw.with [.page 0 1, .gotLo 0 0 2 0, .word 0xb9400001#32, .word 0xb9000001#32, .word 0x52800000#32, .word 0xd65f03c0#32, .gotLo 0 0 1 0]).checkG got_rw.blocks = false := by
  kernel_rfl

theorem got_rw.no_page :
    (got_rw.with [.word 0xd503201f#32, .gotLo 0 0 1 0, .word 0xb9400001#32, .word 0xb9000001#32, .word 0x52800000#32, .word 0xd65f03c0#32]).checkG got_rw.blocks = false := by
  kernel_rfl

theorem got_rw.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base got_rw.fn.u.code callee data) (hd : A64Run.Holds img got_rw.fn.u.data data)
    (g0 : BitVec 64) (hgmap : GMapOk got_rw.fn [g0] data)
    (s : State) (hp : Pre img base 0 s) (ha : ArgsAt s [] [])
    (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(g0, 4)] : A64Safe.Bufs) M) (k : Nat) :
    A64Safe.FineG got_rw.fn got_rw.blocks s [] [g0] M k [] := by
  have hst : ∀ h as, (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = g0 | _, _ => False) h as →
      A64Safe.BlkP ([(g0, 4)] : A64Safe.Bufs) (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = g0 | _, _ => False) (blockAt got_rw.blocks h) as := by
    intro h as hi
    cases h with
    | zero =>
      cases as with
      | nil => exact hi.elim
      | cons v rest =>
        cases v with
        | w _ => exact hi.elim
        | x y0 =>
          cases rest with
          | nil =>
            change y0 = g0 at hi
            subst y0
            refine ⟨Or.inl ?_, fun _ _ => ⟨Or.inl ?_, trivial⟩⟩ <;> simp [E.ev, envOf, Env.set, of64, Val.at64, MemWidth.bytes]
          | cons _ _ => exact hi.elim
    | succ _ => exact hi.elim
  exact A64Safe.fine_plain_g got_rw.checked rfl rfl ⟨data, hl, hd, hgmap⟩ hp rfl ha hM hst rfl hB k

#print axioms got_rw.outside

theorem dword_first {img : Mem} {a v : BitVec 64} (h : dwordAt img a = some v) : img a ≠ none := by
  intro h1
  have h2 : ({ State.empty with mem := img } : State).readU32 a = none := by
    show (img a).bind _ = none
    rw [h1]
    rfl
  have h3 : dwordAt img a = none := by
    show (({ State.empty with mem := img } : State).readU32 a).bind _ = none
    rw [h2]
    rfl
  rw [h3] at h
  exact nomatch h

theorem slot_apart {img M : Mem} {callee data : Nat → BitVec 64} {a : BitVec 64} {rt rn : Reg} {g k depth : Nat} {s : State}
    (h : SlotAt img callee data a (.gotLo rt rn g k)) (hM : Lends img depth s M) : M (data g) = none := by
  obtain ⟨w, imm, _, _, _, h4⟩ := h
  cases hb : M (data g) with
  | none => rfl
  | some b =>
    exact absurd (hM.code (data g) (by rw [hb]; rfl)) (dword_first h4)

theorem no_constant_in_lent {img M : Mem} {data : Nat → BitVec 64} {depth k n : Nat} {s : State} {l : List (BitVec 64)} {v : BitVec 64}
    (hd : A64Run.Holds img l data) (hk : l[k]? = some v) (hM : Lends img depth s M) (hB : A64Safe.Covers [(data k, n)] M) : n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact h
  · have h1 := hB (data k, n) List.mem_cons_self (data k) (by rw [BitVec.sub_self]; exact h)
    exact absurd (hM.code _ h1) (dword_first (hd k v hk))

#guard (OutRow.reqOf "fn f x 0 0 %page:0:0 %addlo:0:0:0 d65f03c0 $16 #0:0:0 =0:a,b:.rodata").map (fun r => (r.data, r.odd, r.tabs.map fun t => (t.1, t.2.names, t.2.sec))) == some ([], [], [(0, ["a", "b"], ".rodata")])
#guard (OutRow.reqOf "fn f x 0 0 %page:0:0 %addlo:0:0:0 d65f03c0 =10 $16 #1:0:0").map (fun r => (r.data, r.odd)) == some ([16#64], [])
#guard (OutRow.reqOf "fn f x 0 0 %page:0:0 %addlo:0:0:0 d65f03c0 =10 $16 #0:0:0").map (·.odd) == some ["!both:constant"]
#guard (OutRow.reqOf "fn f x 0 0 %page:0:0 %gotlo:0:0:0:1 d65f03c0 $16 #1:0:0").map (·.odd) == some []
#guard (OutRow.reqOf "fn f x 0 0 %page:0:0 %gotlo:0:0:0:1 d65f03c0 $16 #1:0:0 #0:0:0").map (·.odd) == some ["!both:constant"]

def lifts (code : String) : Bool :=
  match OutRow.reqOf ("fn f w 0 0 " ++ code) with
  | some r => match OutPlan.planO (OutRow.askOf r []) with
    | .ok _ => true
    | .error _ => false
  | none => false

#guard lifts "d10043ff 910003e9 b27e0128 b900011f 52800000 910043ff d65f03c0"
#guard !lifts "d10043ff 910003e9 b27c0128 b900011f 52800000 910043ff d65f03c0"
#guard !lifts "d10043ff 910013e9 b27e0128 b900011f 52800000 910043ff d65f03c0"

end A64Safe.OneTest

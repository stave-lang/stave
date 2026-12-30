import A64Safe.OutFillFind

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Lend.Test

open A64 A64Run A64Safe

def reader (n : Nat) : Deal := { name := "reader", args := [.x], spans := [{ at_ := 0, size := .lit n }], tidy := true }

def filler (n : Nat) : Deal := { name := "filler", args := [.x], spans := [{ at_ := 0, size := .lit n, wr := true }], tidy := true }

def maybe (n : Nat) : Deal := { name := "maybe", args := [.x], spans := [{ at_ := 0, size := .lit n, wr := true, fill := some (.lit 0) }], tidy := true }

def call (D : Deal) (o : Nat) : Beat := .move (.deal 8 1 D 0 [.own 32 (.lit o)])

def start (k : Q) : SBlk := ⟨[], .store 0 .x 32 (.lit 8) (.lit 0) (.store 4 .x 32 (.lit 16) (.lit 0) k)⟩

def after (ms : List Beat) (k : Q) : List SBlk := [start (.jump 1 []), ⟨ms, k⟩]

def done : Q := .ret (.lit 0)

def passed (bs : List SBlk) : Bool :=
  let t : All.Task := ⟨bs, [[], []], ⟨[], []⟩⟩
  let f := All.find t
  Find.whole f && All.certAll bs f.cfg t.pre

#guard passed (after [call (reader 16) 8] done)
#guard !passed (after [call (reader 17) 8] done)
#guard !passed (after [call (reader 16) 7] done)
#guard passed (after [call (filler 24) 8] done)
#guard !passed (after [call (filler 25) 8] done)
#guard !passed (after [call (filler 8) (2 ^ 64 - 4)] done)
#guard passed (after [call (filler 24) 8, call (reader 24) 8] done)
#guard !passed (after [call (filler 23) 8, call (reader 24) 8] done)
#guard passed (after [call (maybe 16) 8] done)
#guard !passed (after [call (maybe 24) 8] done)
#guard !passed (after [call (maybe 16) 8, call (reader 24) 8] done)
#guard passed (after [call (filler 24) 8] (.load 12 .x 32 (.lit 24) done))
#guard !passed (after [call (filler 16) 8] (.load 12 .x 32 (.lit 24) done))
#guard !passed (after [call (maybe 16) 8] (.load 12 .x 32 (.lit 24) done))

#guard !passed (after [.move (.ask 8 1), call (reader 24) 8] done)
#guard (All.lendOf 0 [.own 32 (.lit 8), .own 32 (.lit 12)] { reader 8 with spans := [{ at_ := 0, size := .lit 8, wr := true }, { at_ := 1, size := .lit 8 }], apart := [(0, 1)] }).isNone
#guard (All.lendOf 0 [.own 32 (.lit 8), .own 32 (.lit 16)] { reader 8 with spans := [{ at_ := 0, size := .lit 8, wr := true }, { at_ := 1, size := .lit 8 }], apart := [(0, 1)] }).isSome
#guard (All.lendOf 0 [.own 32 (.lit 8)] { reader 8 with spans := [{ at_ := 0, size := .str 0, zero := true }] }).isNone
#guard (All.lendOf 0 [.own 32 (.lit 8)] { reader 8 with cells := [(0, 0, .x)] }).isNone
#guard (All.lendOf 0 [.own 32 (.lit 8)] { reader 8 with spans := [{ at_ := 0, size := .lit 8, stop := true }] }).isNone
#guard (All.lendOf 0 [.own 32 (.lit 8), .val .w (.var .w 0)] { reader 8 with spans := [{ at_ := 0, size := .arg 1 }] }).isNone

def setBytes : Deal := { name := "memset", args := [.x, .w, .x], spans := [{ at_ := 0, size := .arg 2, wr := true }], back := .same 0, tidy := true }

def wipe (n : Nat) : List Blk := [⟨[.deal 4 1 setBytes 0 [.val .x (.var .x 0), .val .w (.lit 0), .val .x (.lit n)]], .ret (.lit 0)⟩]

def fillOne (bs : List Blk) (ps : List (List Width)) (ws : List Width) (size : Size) : Bool :=
  (Fill.tries ws bs (ps.map (ws ++ ·)) 0 size 3 (Fill.puts bs)).isSome

#guard fillOne (wipe 28) [[.x]] [.x] (.lit 28)
#guard !fillOne (wipe 27) [[.x]] [.x] (.lit 28)

def store4 (o : Nat) : Move := .store (4 * o) .w (.bin .add (.var .x 0) (.lit (4 * o))) .w (.lit 0)

#guard fillOne [⟨[store4 0, store4 1, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, .load 40 ⟨.w, false, .w⟩ (.bin .add (.var .x 0) (.lit 8)), store4 1, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, .load 40 ⟨.w, false, .w⟩ (.var .x 1), store4 1, store4 2], .ret (.lit 0)⟩] [[.x, .x]] [.x, .x] (.lit 12)
#guard fillOne [⟨[store4 0, .free (k := true), .free (k := false), store4 1, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, .free (k := true), .free (k := false), store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[.free (k := false), .store 0 .w (.var .x 1) .w (.lit 0), store4 1, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, .free (k := false), .load 40 ⟨.w, false, .w⟩ (.var .x 1), store4 1, store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0], .ite (.cmp .eq .w (.var .w 1) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.x, .var .x 0)])⟩, ⟨[store4 1, store4 2], .ret (.lit 0)⟩]
  [[.x, .w], [.x]] [.x, .w] (.lit 12)

#guard fillOne [⟨[store4 0, .free (k := false), .store 4 .x (.bin .add (.var .x 0) (.lit 4)) .x (.var .x 1)], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[store4 0, .free (k := false), store4 2], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 12)
#guard !fillOne [⟨[.load 0 ⟨.w, false, .w⟩ (.var .x 0), .free (k := true), store4 0, store4 1], .ret (.lit 0)⟩] [[.x]] [.x] (.lit 8)

def fillN (from_ : Nat) (bound : E) : List Blk :=
  [⟨[], .ite (.cmp .ult .w (.lit from_) bound) (.jump 1 [(.x, .var .x 0), (.w, .var .w 1), (.w, .lit from_)]) (.ret (.lit 0))⟩,
   ⟨[.store 8 .w (.bin .add (.var .x 0) (.shi .lsl (.low (.var .w 2)) 2)) .w (.lit 7)],
     .ite (.cmp .ult .w (.bin .add (.var .w 2) (.lit 1)) bound) (.jump 1 [(.x, .var .x 0), (.w, .var .w 1), (.w, .bin .add (.var .w 2) (.lit 1))]) (.ret (.lit 0))⟩]

#guard fillOne (fillN 0 (.lit 8)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.lit 32)
#guard !fillOne (fillN 0 (.lit 7)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.lit 32)
#guard !fillOne (fillN 1 (.lit 8)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.lit 32)
#guard fillOne (fillN 0 (.var .w 1)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.mul (.lit 4) (.arg 1))
#guard !fillOne (fillN 1 (.var .w 1)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.mul (.lit 4) (.arg 1))
#guard !fillOne (fillN 0 (.var .w 1)) [[.x, .w], [.x, .w, .w]] [.x, .w] (.mul (.lit 8) (.arg 1))
#guard !fillOne (fillN 0 (.bin .sub (.var .w 1) (.lit 1))) [[.x, .w], [.x, .w, .w]] [.x, .w] (.mul (.lit 4) (.arg 1))

def fillLeft (stop : Bool) (pace last : Nat) : List Blk :=
  let next : Prog := .ite (.cmp .ne .x (.var .x 1) (.lit last)) (.jump 1 [(.x, .bin .add (.var .x 0) (.lit pace)), (.x, .bin .sub (.var .x 1) (.lit 1)), (.w, .var .w 2)]) (.ret (.lit 0))
  [⟨[], .ite (.cmp .eq .w (.var .w 1) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.x, .var .x 0), (.x, .low (.var .w 1)), (.w, .var .w 2)])⟩,
   ⟨[.store 8 .w (.var .x 0) .w (.lit 7)], if stop then .ite (.cmp .eq .w (.var .w 2) (.lit 9)) (.ret (.lit 1)) next else next⟩]

def fillDown (bs : List Blk) : Bool := fillOne bs [[.x, .w, .w], [.x, .x, .w]] [.x, .w, .w] (.mul (.lit 4) (.arg 1))

#guard fillDown (fillLeft false 4 1)
#guard !fillDown (fillLeft true 4 1)
#guard !fillDown (fillLeft false 8 1)
#guard !fillDown (fillLeft false 4 2)

def copies (n : E) (skew last : Nat) : List Blk :=
  [⟨[], .jump 1 [(.w, .lit 0), (.w, n), (.x, .var .x 0)]⟩,
   ⟨[], .ite (.cmp .ule .w (.var .w 1) (.bin .add (.var .w 0) (.lit last))) (.ret (.lit 0))
     (.jump 2 [(.w, .bin .add (.var .w 0) (.lit skew)), (.w, .var .w 0), (.w, .var .w 1), (.x, .var .x 2), (.x, .var .x 2)])⟩,
   ⟨[.store 12 .w (.bin .add (.var .x 3) (.shi .lsl (.low (.var .w 0)) 2)) .w (.lit 7)],
     .jump 1 [(.w, .bin .add (.var .w 1) (.lit 1)), (.w, .var .w 2), (.x, .var .x 4)]⟩]

def fillCopies (bs : List Blk) (size : Size) : Bool := fillOne bs [[.x, .w], [.w, .w, .x], [.w, .w, .w, .x, .x]] [.x, .w] size

#guard fillCopies (copies (.var .w 1) 0 0) (.mul (.lit 4) (.arg 1))
#guard !fillCopies (copies (.var .w 1) 1 0) (.mul (.lit 4) (.arg 1))
#guard !fillCopies (copies (.var .w 1) 0 1) (.mul (.lit 4) (.arg 1))
#guard fillCopies (copies (.lit 6) 0 0) (.lit 24)
#guard !fillCopies (copies (.lit 6) 1 0) (.lit 24)
#guard !fillCopies (copies (.lit 6) 0 1) (.lit 24)
#guard !fillCopies (copies (.lit 6) 0 0) (.lit 28)

def out4 : Deal := { name := "f", args := [.x], spans := [{ at_ := 0, size := .lit 4 }, { at_ := 0, size := .lit 4, wr := true, fill := some (.lit 0) }], tidy := true }

#guard Fill.surely 0 (.lit 4) out4 && Fill.sure 0 out4 == { out4 with spans := [{ at_ := 0, size := .lit 4, wr := true }] }
#guard !Fill.surely 0 (.lit 8) out4
#guard !Fill.surely 0 (.lit 4) { out4 with spans := [{ at_ := 0, size := .lit 4, wr := true, when_ := .eq (.arg 1) (.lit 0) }] }

def countedBy (last : Option Fill.Tail) : Bool :=
  let ws := [Width.x, .w]
  let ps := [ws, [.x, .w, .w]].map (ws ++ ·)
  let size := Size.mul (.lit 4) (.arg 1)
  match Fill.search ws (fillN 0 (.var .w 1)) ps 0 size [8] with
  | some c => Fill.ok ws (fillN 0 (.var .w 1)) 0 size [8] { c with sk := [] } [] [] [{}, { to := last }]
  | none => false

def places (w : Width) (n c : Nat) : Option Fill.Tail := some (.times w (.var .w n) (.bin .add (.var .w 4) (.lit c)))

#guard countedBy (places .w 3 1)
#guard !countedBy (places .w 3 2)
#guard !countedBy (places .w 3 0)
#guard !countedBy (places .w 4 1)
#guard !countedBy (some (.room (.bin .add (.bin .mul (.var .w 4) (.lit 4)) (.lit 8))))
#guard !countedBy (some (.times .w (.var .w 3) (.low (.bin .add (.var .w 4) (.lit 1)))))

def copy (from_ : Nat) (n : Nat) (first : Nat) : List Blk :=
  [⟨[], .jump 1 [(.x, .var .x 0), (.x, .var .x 1), (.w, .lit first)]⟩,
   ⟨[.load 4 ⟨.x, false, .x⟩ (.bin .add (.bin .add (.var .x 1) (.shi .lsl (.low (.var .w 2)) 3)) (.lit from_)), .store 8 .x (.bin .add (.var .x 0) (.shi .lsl (.low (.var .w 2)) 3)) .x (.var .x 3)],
     .ite (.cmp .ult .w (.bin .add (.var .w 2) (.lit 1)) (.lit n)) (.jump 1 [(.x, .var .x 0), (.x, .var .x 1), (.w, .bin .add (.var .w 2) (.lit 1))]) (.ret (.lit 0))⟩]

def besideOne (bs : List Blk) (n : Nat) : Bool :=
  let ps := [[.x, .x], [.x, .x, .w]].map ([.x, .x] ++ ·)
  let ap := [(1, Size.lit n)]
  match Fill.lenE [.x, .x] (.lit n), Fill.apE [.x, .x] ap with
  | some len, some aps => (Fill.beside [.x, .x] bs ps (.lit n) ap 5 ⟨[.x, .x], 0, len, Fill.puts bs, aps, (Fill.gets bs).map (·, 0), []⟩).isSome
  | _, _ => false

#guard besideOne (copy 0 3 0) 24
#guard !besideOne (copy 8 3 0) 24
#guard !besideOne (copy 0 2 0) 24
#guard !besideOne (copy 0 3 1) 24
#guard !fillOne (copy 0 3 0) [[.x, .x], [.x, .x, .w]] [.x, .x] (.lit 24)

def copyN (from_ less : Nat) (stop : Bool) : List Blk :=
  let spot (b : Nat) : E := .bin .add (.var .x b) (.shi .lsl (.low (.var .w 3)) 2)
  let next : Prog := .ite (.cmp .ult .w (.bin .add (.var .w 3) (.lit 1)) (.bin .sub (.var .w 2) (.lit less)))
    (.jump 1 [(.x, .var .x 0), (.x, .var .x 1), (.w, .var .w 2), (.w, .bin .add (.var .w 3) (.lit 1))]) (.ret (.lit 0))
  [⟨[], .ite (.cmp .eq .w (.var .w 2) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.x, .var .x 0), (.x, .var .x 1), (.w, .var .w 2), (.w, .lit 0)])⟩,
   ⟨[.load 4 ⟨.w, false, .w⟩ (.bin .add (spot 1) (.lit from_)), .store 8 .w (spot 0) .w (.var .w 4)], if stop then .ite (.cmp .eq .w (.var .w 4) (.lit 0)) (.ret (.lit 1)) next else next⟩]

def besideN (bs : List Blk) (k : Nat) : Bool :=
  let ws := [Width.x, .x, .w]
  let ps := [ws, [.x, .x, .w, .w]].map (ws ++ ·)
  let size := Size.mul (.lit k) (.arg 2)
  let ap := [(1, Size.mul (.lit 4) (.arg 2))]
  match Fill.lenE ws size, Fill.apE ws ap with
  | some len, some aps => (Fill.beside ws bs ps size ap 5 ⟨ws, 0, len, Fill.puts bs, aps, (Fill.gets bs).map (·, 0), []⟩).isSome
  | _, _ => false

#guard besideN (copyN 0 0 false) 4
#guard !besideN (copyN 0 0 false) 8
#guard !besideN (copyN 4 0 false) 4
#guard !besideN (copyN 0 1 false) 4
#guard !besideN (copyN 0 0 true) 4

def two : Deal := { name := "f", args := [.x, .x], spans := [{ at_ := 1, size := .lit 24 }, { at_ := 0, size := .lit 24, wr := true, fill := some (.lit 0) }], tidy := true }

#guard Fill.parted 0 (.lit 24) (Fill.sure 0 two [(0, 1)]) [(1, .lit 24)]
#guard !Fill.parted 0 (.lit 24) (Fill.sure 0 two) [(1, .lit 24)]
#guard !Fill.parted 0 (.lit 24) (Fill.sure 0 two [(0, 1)]) [(1, .lit 32)]
#guard !Fill.surely 0 (.lit 24) { two with apart := [(0, 1)] }

def always : List Blk := [⟨[.store 0 .w (.var .x 0) .w (.lit 0)], .ret (.lit 0)⟩]

def early : List Blk := [⟨[], .ite (.cmp .eq .w (.var .w 1) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.x, .var .x 0)])⟩, ⟨[store4 0], .ret (.lit 0)⟩]

def writes4 (fill : Option Size) : Deal := { name := "f", args := [.x, .w], spans := [{ at_ := 0, size := .lit 4, wr := true, fill := fill }], tidy := true }

#guard fillOne always [[.x, .w]] [.x, .w] (.lit 4)
#guard !fillOne early [[.x, .w], [.x]] [.x, .w] (.lit 4)

theorem early_open : ¬ Fill.Fills .x [.x, .w] early 0 (.lit 4) := fun h =>
  h [.x 0#64, .w 0#32] rfl (by decide) 0#64 rfl (fun _ h => by cases h) 1 noMem [] 0#64 (show (0#64 - 0#64).toNat < 4 by decide)

theorem early_refused {o : OFn} (h1 : o.u.sig.ret = .x) (h2 : o.u.sig.args = [.x, .w]) : ¬ A64Safe.Pass.Each (Fill.Filled o early (writes4 none)) (writes4 none).spans := by
  rintro ⟨h | ⟨ap, h, h3⟩, _⟩
  · cases h
  · rw [h1, h2] at h3
    cases ap with
    | nil => exact early_open h3
    | cons q t => cases h

#guard Fill.counts { at_ := 0, size := .lit 4, wr := true }
#guard Fill.counts { at_ := 0, size := .lit 4, wr := true, fill := some (.lit 4) }
#guard !Fill.counts { at_ := 0, size := .lit 4, wr := true, fill := some (.lit 0) }
#guard !(writes4 none).spans.all fun p => !Fill.counts p
#guard (writes4 (some (.lit 0))).spans.all fun p => !Fill.counts p

example {img : Mem} {entry : BitVec 64} (h : A64Safe.Fill.Vouched img [] entry (writes4 none)) : ∃ (o : OFn) (bs : List Blk), o.checkG bs = true ∧ Fill.Fills o.u.sig.ret o.u.sig.args bs 0 (.lit 4) := by
  obtain ⟨o, bs, _, _, ap, _, _, _, h1, _, h2, h3⟩ := h.writes rfl List.mem_cons_self rfl
  cases ap with
  | nil => exact ⟨o, bs, h1, h3⟩
  | cons q t => cases h2

end A64Safe.Lend.Test

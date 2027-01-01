import A64Safe.OutFillFind
import A64Safe.PassText

set_option autoImplicit false

namespace A64Safe.PassCleanTest

open A64 A64Run A64Safe.Fill A64Safe.Pass

#guard A64Safe.Fill.known (.lit 12)
#guard A64Safe.Fill.known (.lit 0)
#guard A64Safe.Fill.known (.arg 1)
#guard A64Safe.Fill.known (.mul (.lit 4) (.arg 3))
#guard A64Safe.Fill.known (.mul (.lit 2) (.arg 1))
#guard A64Safe.Fill.known (.mul (.lit 1) (.arg 1))
#guard !A64Safe.Fill.known (.mul (.lit 0) (.arg 1))
#guard !A64Safe.Fill.known (.add (.arg 0) (.arg 1))
#guard !A64Safe.Fill.known (.str 0)

def sampleNoHap : String :=
  "theorem f.vc0 (hb0 : a0.toNat + 4 < 2 ^ 64) {y0 : BitVec 64} (h : y0 = a0 ∧ True) :\n  True := by\n  trivial\n\n" ++
  "theorem f.stays (a0 : BitVec 64) (hb0 : a0.toNat + 4 < 2 ^ 64) : ∀ h as, f.inv a0 h as → True := by\n" ++
  "  intro h as hi\n  unfold f.inv at hi\n  split at hi\n  · rename_i y0\n    kernel_exact f.vc0 (a0 := a0) (y0 := y0) hb0 hi\n  · exact hi.elim\n\n"

def sampleUnusedHap : String :=
  "theorem f.vc0 (hb0 : a0.toNat + 4 < 2 ^ 64) (hb1 : a1.toNat + 4 < 2 ^ 64) (hap0_1 : P) {y0 y1 : BitVec 64} (h : y0 = a0 ∧ y1 = a1 ∧ True) :\n  True := by\n  obtain ⟨h0, h1, _⟩ := h\n  trivial\n\n" ++
  "theorem f.vc1 (hb0 : a0.toNat + 4 < 2 ^ 64) (hb1 : a1.toNat + 4 < 2 ^ 64) (hap0_1 : P) {x0 x1 : BitVec 64} (h : x0 = a0 ∧ x1 = a1 ∧ True) :\n  True := by\n  have shape := 0\n  trivial\n\n" ++
  "theorem f.stays (a0 a1 : BitVec 64) (hb0 : a0.toNat + 4 < 2 ^ 64) (hb1 : a1.toNat + 4 < 2 ^ 64) (hap0_1 : P) : ∀ h as, f.inv a0 a1 h as → True := by\n" ++
  "  intro h as hi\n  unfold f.inv at hi\n  split at hi\n  · rename_i y0 y1\n    kernel_exact f.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hb1 hap0_1 hi\n  · rename_i x0 x1\n    kernel_exact f.vc1 (a0 := a0) (a1 := a1) (x0 := x0) (x1 := x1) hb0 hb1 hap0_1 hi\n  · exact hi.elim\n\n"

def sampleUsedHap : String :=
  "theorem f.vc0 (hb0 : a0.toNat + 4 < 2 ^ 64) (hb1 : a1.toNat + 4 < 2 ^ 64) (hap0_1 : P) {y0 y1 : BitVec 64} (h : y0 = a0 ∧ y1 = a1 ∧ True) :\n  True := by\n  have := hap0_1\n  trivial\n\n" ++
  "theorem f.stays (a0 a1 : BitVec 64) (hb0 : a0.toNat + 4 < 2 ^ 64) (hb1 : a1.toNat + 4 < 2 ^ 64) (hap0_1 : P) : ∀ h as, f.inv a0 a1 h as → True := by\n" ++
  "  intro h as hi\n  unfold f.inv at hi\n  split at hi\n  · rename_i y0 y1\n    kernel_exact f.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hb1 hap0_1 hi\n  · exact hi.elim\n\n"

def sampleHapInTuple : String :=
  sampleUsedHap.replace "have := hap0_1" "have := ⟨hap0_1, trivial⟩"

def sampleHapInList : String :=
  sampleUsedHap.replace "have := hap0_1" "have := [hap0_1]"

def sampleHapAfterNewline : String :=
  sampleUsedHap.replace "have := hap0_1" "have :=\n  hap0_1"

def sampleHappyNotHap : String :=
  sampleUnusedHap.replace "have shape := 0" "have happy := 0"

#guard (staysFreeOf "f" sampleNoHap).isNone
#guard (staysFreeOf "f" sampleUsedHap).isNone
#guard (staysFreeOf "f" sampleHapInTuple).isNone
#guard (staysFreeOf "f" sampleHapInList).isNone
#guard (staysFreeOf "f" sampleHapAfterNewline).isNone
#guard match staysFreeOf "f" sampleUnusedHap with
  | some s => (s.splitOn "exact (show True from by").length == 3 && (s.splitOn "hap0_1").length == 1
  | none => false
#guard match staysFreeOf "f" sampleHappyNotHap with
  | some s => (s.splitOn "exact (show True from by").length == 3 && (s.splitOn "hap0_1").length == 1
  | none => false

#guard usesHap "⟨hap0_1, h⟩"
#guard usesHap "[hap0_1]"
#guard usesHap "foo\nhap12_34"
#guard usesHap "hap0_1"
#guard !usesHap "have shape := 0"
#guard !usesHap "happy"
#guard !usesHap "hap0_1a"
#guard !usesHap "my_hap0_1"
#guard !usesHap "hap_1"
#guard !usesHap "hap0_"

#guard matchWholeAsk "f" " img a0 hs"
  "A64Safe.All.whole_ask f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k)" == some ("All", "", "")
#guard matchWholeAsk "f" " img a0 hs"
  "A64Safe.All.whole_ask_or f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k)" == some ("All", "_or", "")
#guard matchWholeAsk "f" " img a0 hs"
  "A64Safe.Ends.whole_ask f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k) (f.ended img a0 hs)" == some ("Ends", "", " (f.ended img a0 hs)")
#guard matchWholeAsk "f" " img a0 hs"
  "A64Safe.Ends.whole_ask_or f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k) (f.ended img a0 hs)" == some ("Ends", "_or", " (f.ended img a0 hs)")
#guard (matchWholeAsk "f" " img a0 hs"
  "A64Safe.Excl.whole_ask f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k)").isNone
#guard (matchWholeAsk "f" " img a0 hs"
  "A64Safe.All.whole_ask f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k) (f.ended img a0 hs)").isNone
#guard (matchWholeAsk "f" " img a0 hs"
  "A64Safe.Ends.whole_ask f.certified (by kernel_rfl) rfl hi "
  "f.outside img a0 hs k)").isNone
#guard (matchWholeAsk "f" " img a0 hs"
  "A64Safe.All.whole_ask f.certified (by kernel_rfl) rfl hi "
  "g.outside img a0 hs k)").isNone

end A64Safe.PassCleanTest

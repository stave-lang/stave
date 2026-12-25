import IrRun.Image
import IrRun.Patch
set_option autoImplicit false

namespace Ir

structure Setting where
  fixed : Fixed
  names : Array (Word × List UInt8)
  file : Array Nat
  fn : Array Nat
  extra : List Piece

def Setting.name (h : Setting) (ix : Array Nat) (i : Nat) : Word × List UInt8 := h.names.getD (ix.getD i 0) (0, [])

def Tables.staticPieces (B : Tables) (F : Fixed) : List Piece := B.statics.toList.zipIdx.map fun s =>
  ⟨F.staticAddr s.2, .static, s.1.image F (max 1 (B.types.lay s.1.ty).size)⟩

def Tables.strPieces (B : Tables) (F : Fixed) : List Piece := B.strs.toList.zipIdx.map fun s =>
  ⟨F.strAddr s.2, .text, s.1⟩

def Setting.sitePiece (h : Setting) (B : Tables) : Piece :=
  ⟨h.fixed.table .site, .text, siteTable B.sites.toList (fun i => (h.name h.file i).1) fun i => (h.name h.fn i).1⟩

def Setting.stackPiece (h : Setting) : Piece := ⟨h.fixed.table .stack, .text, List.replicate 24 0⟩

def Setting.pieces (h : Setting) (B : Tables) : List Piece :=
  B.staticPieces h.fixed ++ (h.names.toList.map (fun n => ⟨n.1, .text, n.2⟩) ++
    (h.sitePiece B :: h.stackPiece :: (B.strPieces h.fixed ++ h.extra)))

def Setting.names? (h : Setting) (B : Tables) : Bool := B.sites.toList.zipIdx.all fun s =>
  h.names[h.file.getD s.2 0]?.map (·.2) == some s.1.file && h.names[h.fn.getD s.2 0]?.map (·.2) == some s.1.fn

def Setting.check (h : Setting) (B : Tables) : Bool := ordered 1 (h.pieces B) && h.names? B

def Setting.mem (h : Setting) (B : Tables) : Mem := image (h.pieces B)

theorem Setting.name_piece {h : Setting} {B : Tables} {ix : Array Nat} {i : Nat} {s : List UInt8}
    (e : h.names[ix.getD i 0]?.map (·.2) = some s) : ⟨(h.name ix i).1, .text, s⟩ ∈ h.pieces B := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp e
  have hn : h.name ix i = p := by
    unfold Setting.name
    rw [Array.getD_eq_getD_getElem? (xs := h.names), hp]
    rfl
  rw [hn]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, ?_, rfl⟩))
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hp)

theorem Setting.init {h : Setting} {B : Tables} (hc : h.check B = true) : B.Init h.fixed (h.mem B) := by
  simp only [Setting.check, Bool.and_eq_true] at hc
  have L := image_laid (h.pieces B) 1 hc.1
  have static : ∀ i s, B.statics[i]? = some s →
      (⟨h.fixed.staticAddr i, .static, (List.range (max 1 (B.types.lay s.ty).size)).map (s.start h.fixed)⟩ : Piece) ∈ h.pieces B := by
    intro i s hs
    rw [← Static.image_eq]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(s, i), ?_, rfl⟩)
    exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)
  have str : ∀ i s, B.strs[i]? = some s → (⟨h.fixed.strAddr i, .text, s⟩ : Piece) ∈ h.pieces B := by
    intro i s hs
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨(s, i), ?_, rfl⟩)))))
    exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)
  refine ⟨L.ok, fun i s hs hne => ⟨L.live _ (str i s hs) hne, L.byte _ (str i s hs)⟩, fun i s hs => ⟨?_, fun k hk => ?_⟩,
    ⟨fun i => (h.name h.file i).1, fun i => (h.name h.fn i).1, ?_, fun i s hs => ?_⟩, ⟨0, 0, [], ?_⟩⟩
  · have := L.live _ (static i s hs) (by simp)
    simp only [List.length_map, List.length_range] at this
    exact this
  · refine L.byte _ (static i s hs) k _ ?_
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · exact L.holds (p := h.sitePiece B) (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  · have hn := List.all_eq_true.mp hc.2 (s, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs))
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    exact ⟨L.holds (Setting.name_piece hn.1), L.holds (Setting.name_piece hn.2)⟩
  · exact L.holds (p := h.stackPiece)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end Ir

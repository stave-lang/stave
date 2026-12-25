import IrRun.Setup
set_option autoImplicit false

namespace Ir

def Piece.span (p : Piece) : Nat × Nat := (p.base.toNat, p.data.length)

def rising : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | lo, (b, n) :: r => if n = 0 then rising lo r else decide (lo ≤ b) && decide (b + n ≤ 2 ^ 64) && rising (b + n) r

theorem rising_eq (ps : List Piece) : ∀ lo, rising lo (ps.map Piece.span) = ordered lo ps := by
  induction ps with
  | nil => intro lo; rfl
  | cons p ps ih =>
    intro lo
    show (if p.data.length = 0 then _ else _) = (if p.data = [] then _ else _)
    by_cases h : p.data = []
    · rw [ite_eq_left (List.length_eq_zero_iff.mpr h), ite_eq_left h]; exact ih lo
    · rw [ite_eq_right (mt List.length_eq_zero_iff.mp h), ite_eq_right h]
      exact congrArg _ (ih _)

def Setting.spans (h : Setting) (B : Tables) : List (Nat × Nat) :=
  B.statics.toList.zipIdx.map (fun s => ((h.fixed.staticAddr s.2).toNat, max 1 (B.types.lay s.1.ty).size)) ++
  (h.names.toList.map (fun n => (n.1.toNat, n.2.length)) ++
    (((h.fixed.table .site).toNat, 8 + 32 * B.sites.size) :: ((h.fixed.table .stack).toNat, 24) ::
      (B.strs.toList.zipIdx.map (fun s => ((h.fixed.strAddr s.2).toNat, s.1.length)) ++ h.extra.map Piece.span)))

theorem bytes_len (n : Nat) : ∀ z, (bytes n z).length = n := by
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; exact congrArg (· + 1) (ih _)

theorem Site.row_length (s : Site) (f g : Word) : (s.row f g).length = 32 := by
  simp only [Site.row, List.length_append, bytes_len]

theorem rows_length (f g : Nat → Word) (l : List (Site × Nat)) :
    (l.flatMap fun s => s.1.row (f s.2) (g s.2)).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.flatMap_cons, List.length_append, Site.row_length, ih, List.length_cons]; omega

theorem siteTable_length (l : List Site) (f g : Nat → Word) : (siteTable l f g).length = 8 + 32 * l.length := by
  rw [siteTable, List.length_append, bytes_len, rows_length, List.length_zipIdx]

theorem Static.image_length (F : Fixed) (s : Static) (n : Nat) : (s.image F n).length = n := by
  rw [Static.image_eq, List.length_map, List.length_range]

theorem Setting.site_span (h : Setting) (B : Tables) :
    (h.sitePiece B).span = ((h.fixed.table .site).toNat, 8 + 32 * B.sites.size) := by
  unfold Setting.sitePiece Piece.span
  rw [siteTable_length, Array.length_toList]

theorem Setting.stack_span (h : Setting) : h.stackPiece.span = ((h.fixed.table .stack).toNat, 24) := by
  unfold Setting.stackPiece Piece.span
  rw [List.length_replicate]

theorem Tables.static_spans (B : Tables) (F : Fixed) : (B.staticPieces F).map Piece.span =
    B.statics.toList.zipIdx.map fun s => ((F.staticAddr s.2).toNat, max 1 (B.types.lay s.1.ty).size) := by
  unfold Tables.staticPieces
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  unfold Function.comp Piece.span
  rw [Static.image_length]

theorem Tables.str_spans (B : Tables) (F : Fixed) : (B.strPieces F).map Piece.span =
    B.strs.toList.zipIdx.map fun s => ((F.strAddr s.2).toNat, s.1.length) := by
  unfold Tables.strPieces
  rw [List.map_map]
  exact List.map_congr_left fun s _ => rfl

theorem Setting.spans_eq (h : Setting) (B : Tables) : (h.pieces B).map Piece.span = h.spans B := by
  unfold Setting.pieces Setting.spans
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_append, List.map_map,
    Setting.site_span, Setting.stack_span, Tables.static_spans, Tables.str_spans]
  rfl

def Setting.light (h : Setting) (B : Tables) : Bool := rising 1 (h.spans B) && h.names? B

theorem Setting.light_eq (h : Setting) (B : Tables) : h.light B = h.check B := by
  unfold Setting.light Setting.check
  rw [← Setting.spans_eq, rising_eq]

end Ir

import LogstarSquare.ApparatusBlockGate
import LogstarSquare.PreparedColumnsSquare
import LogstarSquare.PreparationAnchorCoverage

/-! Typed membership of locally placed apparatus cells in the exact actual
constructed target. Normalizer and finisher coordinate conventions are kept
explicit; no absent target cell is used as a physical obstacle. -/

namespace LogstarSquare.NormalizerGeometry
open Compiler

theorem normalizer_cell_mem_constructedCore {n j : Nat} {P : Layout} {F R : Assembly}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) {a : Cell} (k : Kind)
    (ht : a.tile = tileId k + atomTileOffset n j) (hLoc : Occurs P k a.pos.x a.pos.y) :
    translateCell ⟨1,0⟩ a ∈ constructedCore n j P F R := by
  have hContains := completeCore_contains_normalizers
    (ids := fun k => tileId k + atomTileOffset n j) hW hH
    (F := normalizedColumn (fun k => tileId k + atomTileOffset n j) P .f F)
    (R := normalizedColumn (fun k => tileId k + atomTileOffset n j) P .r R)
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
  have hm : a ∈ completeCore (fun k => tileId k + atomTileOffset n j) P
      (normalizedColumn (fun k => tileId k + atomTileOffset n j) P .f F)
      (normalizedColumn (fun k => tileId k + atomTileOffset n j) P .r R) := by
    change (⟨a.pos,a.tile⟩ : Cell) ∈ _
    rw [ht]
    exact hContains k a.pos hLoc
  exact List.mem_map.mpr ⟨a, hm, rfl⟩

theorem normalizer_cell_mem_constructedSquare {n j : Nat} {P : Layout} {F R : Assembly}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) {a : Cell} (k : Kind)
    (ht : a.tile = tileId k + atomTileOffset n j) (hLoc : Occurs P k a.pos.x a.pos.y) :
    translateCell ⟨1,0⟩ a ∈ constructedSquare n j P F R :=
  List.mem_append_right _ (normalizer_cell_mem_constructedCore hW hH k ht hLoc)

theorem finisher_cell_mem_constructedSquare {n j : Nat} {P : Layout} {F R : Assembly}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) {a : Cell} (k : FinisherGeometry.Kind)
    (ht : a.tile = FinisherGeometry.tileId k + atomTileOffset n j)
    (hLoc : FinisherGeometry.Occurs (2 * P.W + 10) (P.H + 2) k a.pos.x a.pos.y) :
    a ∈ constructedSquare n j P F R :=
  List.mem_append_left _ ((FinisherGeometry.finisherCells_mem (by omega) (by omega) a).mpr
    ⟨k, ht, hLoc⟩)

end LogstarSquare.NormalizerGeometry

namespace LogstarSquare.ApparatusGate
open Compiler NormalizerGeometry

theorem located_mem_constructedSquare {n j : Nat} {P : Layout} {F R : Assembly}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) {a : Cell} (hLoc : Located n j P a) :
    translateCell shift a ∈ constructedSquare n j P F R := by
  rcases hLoc with ⟨k, ht, hl⟩ | ⟨k, ht, hl⟩
  · exact normalizer_cell_mem_constructedSquare hW hH k ht hl
  · exact finisher_cell_mem_constructedSquare hW hH k ht
      (by simpa only [shift, translateCell, Pos.add_x, Pos.add_y, Int.add_zero] using hl)

theorem located_subset_constructedSquare {n j : Nat} {P : Layout} {F R A : Assembly}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (hLoc : ∀ a ∈ A, Located n j P a) :
    translate shift A ⊆ constructedSquare n j P F R := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact located_mem_constructedSquare hW hH (hLoc b hb)

end LogstarSquare.ApparatusGate

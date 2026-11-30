import LogstarSquare.CompilerAnchoredHelpers
import LogstarSquare.PreparedColumnsSquare

/-! Concrete anchor neighborhoods in every completed frame and normalizer body. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace LogstarSquare.FinisherGeometry
open Generated Compiler TileEmbedding

theorem finisher_anchor_cases (k : Kind) (g : AnchorKind) (he : tileId k = g.tile) :
    (k = .eTerminalLow ∧ g = .terminalEast) ∨
    (k = .nTerminalLeft ∧ g = .terminalNorth) ∨ (k = .innerNE ∧ g = .innerNE) := by
  cases k <;> cases g <;> simp_all [tileId, AnchorKind.tile]

theorem finisherCells_anchors_closed (n j : Nat) {U V : Int} (hU : 4 ≤ U) (hV : 4 ≤ V) :
    AllAnchorsClosed n (finisherCells (fun k => tileId k + atomTileOffset n j) U V) := by
  intro level a ha g ht e he
  obtain ⟨k, htile, hpos⟩ := (finisherCells_mem hU hV a).mp ha
  obtain ⟨rfl, hsame⟩ := tile_offset_unique (tileId_valid k) g.tile_bound (htile.symm.trans ht)
  rcases finisher_anchor_cases k g hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Occurs] at hpos
    simp only [AnchorKind.cells, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.eTerminalLow, rfl, ?_⟩
      simpa only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y, Int.zero_add] using hpos
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.eTerminalTop, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.eEndpoint, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.eastBoundary, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
  · simp only [Occurs] at hpos
    simp only [AnchorKind.cells, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.nTerminalLeft, rfl, ?_⟩
      simpa only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y, Int.zero_add] using hpos
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.nEndpoint, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.nTerminalRight, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.northBoundary, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
  · simp only [Occurs] at hpos
    simp only [AnchorKind.cells, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.innerNE, rfl, ?_⟩
      simpa only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y, Int.zero_add] using hpos
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.frameNENorthAdj, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.frameNEEastAdj, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega
    · apply (finisherCells_mem hU hV _).mpr
      refine ⟨.frameNECorner, rfl, ?_⟩
      simp only [Occurs, translateCell, shiftCell, Pos.add_x, Pos.add_y]
      omega

end LogstarSquare.FinisherGeometry

namespace LogstarSquare.NormalizerGeometry
open Generated Compiler TileEmbedding

theorem normalizer_not_anchor (k : Kind) (g : AnchorKind) : tileId k ≠ g.tile := by
  cases k <;> cases g <;> decide +kernel

theorem phaseCells_anchors_covered (n j : Nat) (P : Layout) (ph : Phase) (T : Assembly) :
    AnchorsCovered n (phaseCells (fun k => tileId k + atomTileOffset n j) P ph) T := by
  intro level a ha g ht
  obtain ⟨placement, _, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
  have he := tile_offset_unique (tileId_valid c.1) g.tile_bound ht
  exact False.elim (normalizer_not_anchor c.1 g he.2)

end LogstarSquare.NormalizerGeometry

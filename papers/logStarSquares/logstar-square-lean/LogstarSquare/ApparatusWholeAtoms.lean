import LogstarSquare.WholeAtoms
import LogstarSquare.PreparedColumnsSquare

/-! Entire private templates in every completed normalizer and finisher body. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace LogstarSquare.NormalizerGeometry
open Generated Compiler PrivateAtoms TileEmbedding

theorem primitiveAssembly_frozen_whole (g : Primitive) :
    WholeAtoms frozenAtom frozenAtomAddress (primitiveAssembly tileId g Pos.zero) := by
  apply WholeAtoms.of_check
  cases g <;> decide +kernel

theorem primitiveAssembly_frozen_bounds (g : Primitive) :
    ∀ c ∈ primitiveAssembly tileId g Pos.zero, c.tile < 1549 := by
  have hb : (primitiveAssembly tileId g Pos.zero).all (fun c => decide (c.tile < 1549)) = true := by
    cases g <;> decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hb c hc)

theorem primitiveAssembly_whole (n j : Nat) (g : Primitive) (o : Pos) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (primitiveAssembly (fun k => tileId k + atomTileOffset n j) g o) := by
  have hw := compiler_whole_shift n j (primitiveAssembly_frozen_bounds g)
    (primitiveAssembly_frozen_whole g)
  rw [primitiveAssembly_shift] at hw
  rw [← primitiveAssembly_translate]
  exact hw.translate o

theorem phaseCells_whole (n j : Nat) (P : Layout) (ph : Phase) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (phaseCells (fun k => tileId k + atomTileOffset n j) P ph) :=
  WholeAtoms.flatMap (fun p _ => primitiveAssembly_whole n j p.1 p.2)

theorem normalizedColumn_whole (n j : Nat) (P : Layout) (d : Side) {H : Assembly}
    (hH : WholeAtoms (compilerAtom n) (compilerAtomAddress n) H) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (normalizedColumn (fun k => tileId k + atomTileOffset n j) P d H) :=
  (phaseCells_whole n j P (sidePhase d)).append hH

theorem completeCore_whole (n j : Nat) (P : Layout) {F R : Assembly}
    (hF : WholeAtoms (compilerAtom n) (compilerAtomAddress n) F)
    (hR : WholeAtoms (compilerAtom n) (compilerAtomAddress n) R) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (completeCore (fun k => tileId k + atomTileOffset n j) P F R) :=
  (phaseCells_whole n j P .joined).append (hF.append hR)

theorem constructedCore_whole (n j : Nat) (P : Layout) {F R : Assembly}
    (hF : WholeAtoms (compilerAtom n) (compilerAtomAddress n) F)
    (hR : WholeAtoms (compilerAtom n) (compilerAtomAddress n) R) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n) (constructedCore n j P F R) :=
  (completeCore_whole n j P (normalizedColumn_whole n j P .f hF)
    (normalizedColumn_whole n j P .r hR)).translate ⟨1, 0⟩

end LogstarSquare.NormalizerGeometry

namespace LogstarSquare.FinisherGeometry
open Generated Compiler PrivateAtoms TileEmbedding

theorem primitiveAssembly_frozen_whole (g : Primitive) :
    WholeAtoms frozenAtom frozenAtomAddress (primitiveAssembly tileId g Pos.zero) := by
  apply WholeAtoms.of_check
  cases g <;> decide +kernel

theorem primitiveAssembly_frozen_bounds (g : Primitive) :
    ∀ c ∈ primitiveAssembly tileId g Pos.zero, c.tile < 1549 := by
  have hb : (primitiveAssembly tileId g Pos.zero).all (fun c => decide (c.tile < 1549)) = true := by
    cases g <;> decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hb c hc)

theorem primitiveAssembly_whole (n j : Nat) (g : Primitive) (o : Pos) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (primitiveAssembly (fun k => tileId k + atomTileOffset n j) g o) := by
  have hw := compiler_whole_shift n j (primitiveAssembly_frozen_bounds g)
    (primitiveAssembly_frozen_whole g)
  rw [primitiveAssembly_shift] at hw
  rw [← primitiveAssembly_translate]
  exact hw.translate o

theorem finisherCells_whole (n j : Nat) (U V : Int) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n)
      (finisherCells (fun k => tileId k + atomTileOffset n j) U V) :=
  WholeAtoms.flatMap (fun p _ => primitiveAssembly_whole n j p.1 p.2)

end LogstarSquare.FinisherGeometry

namespace LogstarSquare.NormalizerGeometry
open Compiler PrivateAtoms

theorem constructedSquare_whole (n j : Nat) (P : Layout) {F R : Assembly}
    (hF : WholeAtoms (compilerAtom n) (compilerAtomAddress n) F)
    (hR : WholeAtoms (compilerAtom n) (compilerAtomAddress n) R) :
    WholeAtoms (compilerAtom n) (compilerAtomAddress n) (constructedSquare n j P F R) :=
  (FinisherGeometry.finisherCells_whole n j _ _).append (constructedCore_whole n j P hF hR)

end LogstarSquare.NormalizerGeometry

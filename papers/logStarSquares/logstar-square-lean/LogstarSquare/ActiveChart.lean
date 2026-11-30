import LogstarSquare.ExceptionalHostCut
import LogstarSquare.ExportJoinAncestry

/-!
# Highest active chart variants and actual export-state extraction

These are the concrete interface projections of the raw, single-column,
and joined stages. The source prefixes, recursive occurrence forest and
actual production histories are separate invariant data.

An actual E0 output forces both adjacent top J header tiles by physical
reader ancestry. Their literal IDs rule out a raw; their exact positions
rule out either single column. Consequently a child that has really been
entered retains the joined physical interfaces required to make all its
functional and J contacts inactive.
-/

namespace LogstarSquare.ActiveCharts
open Compiler Generated Ports GeometricSemantics RawContext PrivateAtoms ReaderAttachment
open ColumnPlan ColumnEnvelopes FunctionalFrontier ActiveInterfaceSeparation
open ColumnJoinGeometry HostedJoinCut JoinedJoinInactivity ExceptionalHostCut
open ExportJoinAncestry RecursiveOccurrences

/-- The additional column fields are already concrete local geometry: exact
normalizer positions and the fixed dimensions of this counter plan. They
contain no future-merger or target-cover assertion. -/
structure ColumnChart (n s j : Nat) (p : ColumnPlan.Plan) (d : SeedRole) (stage : Nat)
    (H : Assembly) where
  view : ColumnInterfaceView n s j p d stage H
  stageBound : stage≤p.q+p.r+2
  width : view.layout.W=p.width
  height : view.layout.H=p.height
  normalizers : NormalizerProjection n j view.layout view.localCells

inductive ActiveChart (n s j : Nat) (p : ColumnPlan.Plan) (H : Assembly) where
  | raw (view : RawInterfaceView n s j p.parameters H)
  | column (d : SeedRole) (stage : Nat) (chart : ColumnChart n s j p d stage H)
  | joined (functional : JoinedInterfaceView n s j p H)
      (layout : NormalizerGeometry.Layout) (joining : JoinedJView n s j layout H)

theorem ActiveChart.wellFormed {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (state : ActiveChart n s j p H) : wellFormedB (fullCompilerSystem n s) H=true := by
  cases state with
  | raw r => exact r.wellFormed
  | column _ _ c => rw [c.view.placed]; exact wellFormedB_translate c.view.wellFormed _
  | joined f _ _ => exact f.wellFormed

theorem ColumnChart.column_located {n s j : Nat} {p : ColumnPlan.Plan} {d : SeedRole}
    {stage : Nat} {H : Assembly} (c : ColumnChart n s j p d stage H) :
    ColumnLocated p c.view.layout d c.view.localCells := by
  intro a ha
  rcases c.view.chart a ha with ⟨i,hi,hsite⟩ | ⟨k,_,hside,hocc⟩
  · exact Or.inl ⟨i,by have := c.stageBound; change i<p.q+p.r+3; omega,hsite⟩
  · exact Or.inr ⟨k,hside,hocc⟩

theorem RawInterfaceView.no_joined_header {n s j : Nat} {p : RawContext.Parameters}
    {H : Assembly} (r : RawInterfaceView n s j p H) : ¬JoinedHeaderPresent n j H := by
  rintro ⟨f,hf,_,_,ht,_,_⟩
  have hh := (r.types f hf 1470 (by decide) ht).2
  omega

/-- The actual two header cells occupy opposite sides of the exact seam.
A single column's complete geometric envelope cannot contain both. -/
theorem ColumnChart.no_joined_header {n s j : Nat} {p : ColumnPlan.Plan} {d : SeedRole}
    {stage : Nat} {H : Assembly} (c : ColumnChart n s j p d stage H) :
    ¬JoinedHeaderPresent n j H := by
  rintro ⟨f,hf,r,hr,hft,hrt,_⟩
  rw [c.view.placed] at hf hr
  obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
  obtain ⟨r₀,hr₀,rfl⟩ := List.mem_map.mp hr
  have hfp := c.normalizers f₀ hf₀ .f_header_end_right (by
    simpa only [NormalizerGeometry.tileId,JFreeHelpers.emittedIds,atomTileOffset,
      Nat.add_assoc,translateCell_tile] using hft)
  have hrp := c.normalizers r₀ hr₀ .r_nw_u (by
    simpa only [NormalizerGeometry.tileId,JFreeHelpers.emittedIds,atomTileOffset,
      Nat.add_assoc,translateCell_tile] using hrt)
  have hfcol := column_horizontal c.width c.column_located f₀ hf₀
  have hrcol := column_horizontal c.width c.column_located r₀ hr₀
  simp only [NormalizerGeometry.Occurs,c.width] at hfp hrp
  cases d <;> simp only at hfcol hrcol <;> omega

/-- Actual export ancestry selects the joined alternative of an old valid
chart. The returned interface contains the actual retained final operands
and actual occupied J endpoints. -/
theorem ActiveChart.consumed_of_e0 {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (state : ActiveChart n s j p H) (hj : j<levelCount n)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    {pos : Pos} (hE : Supplies (fullCompilerSystem n s) H ⟨pos,.east,levelGlue (j+1) 231⟩) :
    Nonempty (ConsumedInterface n s j H) := by
  have hheader := (actual_e0_forces_joined_header hj state.wellFormed hSat hOwn hE).1
  cases state with
  | raw r => exact False.elim (RawInterfaceView.no_joined_header r hheader)
  | column _ _ c => exact False.elim (c.no_joined_header hheader)
  | joined f P joins => exact ⟨⟨p,f,P,joins⟩⟩

/-- A recorded nonbase entry already stores a physical E0 supply. Its
pre-entry native host therefore has consumed functional and J interfaces
as soon as its old active chart is known. -/
theorem RecordedEntry.consumed_before {n s j : Nat} {Q : SquareChart}
    (entry : RecordedEntry n s (j+1) Q) {p : ColumnPlan.Plan}
    (state : ActiveChart n s j p entry.before)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) entry.before)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) entry.before) :
    Nonempty (ConsumedInterface n s j entry.before) :=
  state.consumed_of_e0 (by have := entry.level; omega) hSat hOwn entry.e0

end LogstarSquare.ActiveCharts

import LogstarSquare.ColumnPrivateClosure
import LogstarSquare.ActualScheduledClosure
import LogstarSquare.HostedRowMerge

/-! Both physical docking modes preserve the active column. The final
legal-cut theorem uses the exhaustive physical helper classification;
reader, private, functional and join exclusions are not assumptions. -/

namespace LogstarSquare.ColumnPlan
open Compiler RawContext NativeSource Generated Ports PrivateAtoms ReaderAttachment PrimitiveDAG
open RecursiveOccurrences ColumnJoinGeometry ActiveCharts ActiveHelperExceptions
open ExceptionalHostCut ColumnEnvelopes FunctionalFrontier

theorem actual_helper_preserves_column {n s highest j k : Nat} {p : Plan}
    {d : SeedRole} {stage : Nat} {origins : List Pos} {index : Raw→Option Nat}
    {H A : Assembly}
    (forest : OccurrenceForest n s H highest) (hcovered : forest.TargetCovered)
    (hbelow : j<highest) (h : ScheduledSystemState p n s j k origins index H)
    (hsep : NativeOriginsSeparated k origins) (hs : stage<p.rowCount)
    (hOld : PreJoinLocated n j p p.layout d stage H)
    (hTypes : ∀a∈A,∃u,u<1549 ∧ a.tile=u+atomTileOffset n j)
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++A)=true)
    (hdock : ActualHelperDocking n s H A) :
    ScheduledSystemState p n s j k origins index (H++A) ∧
      PreJoinLocated n j p p.layout d stage (H++A) := by
  have hLevel : ∀a∈A,atomTileOffset n j≤a.tile := by
    intro a ha
    obtain ⟨u,_,ht⟩ := hTypes a ha
    omega
  obtain ⟨hNew,hNative⟩ := actual_helper_scheduled_state forest hcovered hbelow h hsep
    hLevel hWhole hdock
  have hOrigins := h.origins_in_stage hOld
  refine ⟨hNew,?_⟩
  cases hdock with
  | readers hcert hsup =>
      exact whole_helper_column_prejoin hNew hs hOrigins hOld hTypes hNative hcert hsup
  | @privateMate a b e addr hsingle _ _ _ _ haddr hown =>
      subst A
      exact private_mate_column_prejoin hNew hs hOrigins hOld
        (hTypes a (by simp)) hNative haddr hown

/-- The complete physical full-cut transition for a helper at the active
column's level. Every placement and phase restriction is derived. -/
theorem legal_same_level_helper_preserves_column {n s j k : Nat} {p : Plan}
    {d : SeedRole} {stage : Nat} {origins : List Pos} {index : Raw→Option Nat}
    {H A F : Assembly}
    (state : ActiveChart n s j p H) (hEnvelope : RawEnvelopeOf state)
    (forest : OccurrenceForest n s H (j+1)) (consumed : ConsumedDescendants forest)
    (hcovered : forest.TargetCovered)
    (h : ScheduledSystemState p n s j k origins index H)
    (hsep : NativeOriginsSeparated k origins) (hs : stage<p.rowCount)
    (hOld : PreJoinLocated n j p p.layout d stage H)
    (htau : 16*n≤2*s) (hPalette : ∀b∈H,b.tile<nativeTileLimit n (j+1))
    (hF : F∈freeInventory) (v : Pos)
    (hperm : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n j) F)))
    (hWA : wellFormedB (fullCompilerSystem n s) A=true)
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++A)=true)
    (hcut : (fullCompilerSystem n s).tau≤cut (fullCompilerSystem n s) A H) :
    ScheduledSystemState p n s j k origins index (H++A) ∧
      PreJoinLocated n j p p.layout d stage (H++A) := by
  have hdis : disjointB H A=true :=
    (disjointB_iff H A).mpr
      (List.pairwise_append.mp ((wellFormedB_iff _ _).mp hWhole).2.2).2.2
  have hdock := actual_helper_docking state hEnvelope forest consumed h.substrates.level
    h.substrates.level htau hPalette h.saturated h.owned hF v hperm hWA hdis hcut
  apply actual_helper_preserves_column forest hcovered (by omega) h hsep hs hOld ?_ hWhole hdock
  intro a ha
  have hi := SmallExceptionalBudget.placed_free_tile_interval hF v hperm a ha
  exact ⟨a.tile-atomTileOffset n j,by omega,by omega⟩

end LogstarSquare.ColumnPlan

namespace LogstarSquare.ActiveCharts
open Compiler RawContext NativeSource ColumnPlan ColumnEnvelopes FunctionalFrontier
open ActiveInterfaceSeparation HostedRowMerge RecursiveOccurrences

/-- Rebuild the actual translated column interface after a checked helper
transition. Previously committed physical rows are retained verbatim. -/
def ColumnChart.extend_scheduled {n s j k : Nat} {p : ColumnPlan.Plan} {d : SeedRole}
    {stage : Nat} {H A : Assembly} (c : ColumnChart n s j p d stage H)
    {origins : List Pos} {index : Raw→Option Nat}
    (h : ScheduledSystemState p n s j k origins index (mergedLocal c.view A))
    (hChart : PreJoinLocated n j p p.layout d stage (mergedLocal c.view A)) :
    ColumnChart n s j p d stage (H++A) where
  view := {
    localCells := mergedLocal c.view A
    origin := c.view.origin
    placed := mergedLocal_placed c.view A
    layout := p.layout
    northProfile := canonicalNorth p.parameters index
    southProfile := canonicalSouth p.parameters index
    wellFormed := h.substrates.wellformed
    chart := hChart
    committed := c.view.committed.mono (List.subset_append_left _ _)
    northLocated := h.preparation.north
    southLocated := h.preparation.south }
  stageBound := c.stageBound
  width := rfl
  height := rfl
  normalizers := h.normalizer

/-- The same whole-helper transition at an arbitrary actual chart origin.
The local docking evidence is merely the translated actual docking mode;
the output uses the original actual cells H++A. -/
theorem ColumnChart.actual_helper_extension {n s highest j k : Nat} {p : ColumnPlan.Plan}
    {d : SeedRole} {stage : Nat} {H A : Assembly}
    (c : ColumnChart n s j p d stage H) (hLayout : c.view.layout=p.layout)
    {origins : List Pos} {index : Raw→Option Nat}
    (forest : OccurrenceForest n s c.view.localCells highest) (hcovered : forest.TargetCovered)
    (hbelow : j<highest)
    (h : ScheduledSystemState p n s j k origins index c.view.localCells)
    (hsep : NativeOriginsSeparated k origins)
    (hTypes : ∀a∈unplace c.view.origin A,∃u,u<1549 ∧ a.tile=u+atomTileOffset n j)
    (hWhole : wellFormedB (fullCompilerSystem n s) (mergedLocal c.view A)=true)
    (hdock : ActualHelperDocking n s c.view.localCells (unplace c.view.origin A)) :
    ScheduledSystemState p n s j k origins index (mergedLocal c.view A) ∧
      Nonempty (ColumnChart n s j p d stage (H++A)) := by
  have hs : stage<p.rowCount := by
    have := c.stageBound
    simp only [ColumnPlan.Plan.rowCount]
    omega
  have hOld : PreJoinLocated n j p p.layout d stage c.view.localCells := by
    simpa only [hLayout] using c.view.chart
  obtain ⟨hNew,hChart⟩ := actual_helper_preserves_column forest hcovered hbelow h hsep hs
    hOld hTypes hWhole hdock
  exact ⟨hNew,⟨c.extend_scheduled hNew hChart⟩⟩

end LogstarSquare.ActiveCharts

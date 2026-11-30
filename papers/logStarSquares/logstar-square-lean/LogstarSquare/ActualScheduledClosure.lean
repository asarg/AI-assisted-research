import LogstarSquare.ActualHelperDocking
import LogstarSquare.NativePrivateDocking
import LogstarSquare.PrivateApparatusClosure

/-!
# Scheduled closure for both actual physical docking modes

Completed source words, all preparation cells, both apparatus projections,
reader saturation, and private ownership are preserved by every classified
whole helper. The private branch uses old owned supports directly.
-/

namespace LogstarSquare.ColumnPlan
open Compiler RawContext NativeSource Ports PrivateAtoms ReaderAttachment PrimitiveDAG
open RecursiveOccurrences ColumnJoinGeometry ActiveCharts ActiveHelperExceptions
open ExceptionalHostCut

theorem actual_helper_scheduled_state {n s highest j k : Nat} {p : Plan}
    {origins : List Pos} {index : Raw→Option Nat} {H A : Assembly}
    (forest : OccurrenceForest n s H highest) (hcovered : forest.TargetCovered)
    (hbelow : j<highest)
    (h : ScheduledSystemState p n s j k origins index H)
    (hsep : NativeOriginsSeparated k origins)
    (hOwnLevel : ∀a∈A,atomTileOffset n j≤a.tile)
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++A)=true)
    (hdock : ActualHelperDocking n s H A) :
    ScheduledSystemState p n s j k origins index (H++A) ∧ nativeCells n j A=[] := by
  have hInv := hdock.append_invariants hWhole
    (((wellFormedB_iff _ _).mp h.substrates.wellformed).1) h.saturated h.owned
  cases hdock with
  | readers hCert hSup =>
      exact whole_helper_scheduled_state forest hcovered hbelow h hsep hOwnLevel hWhole hCert hSup
  | @privateMate a b d addr hsingle hb hprivate hpositive hfree haddr ho =>
      have hdis : disjointB H A=true :=
        (disjointB_iff H A).mpr
          (List.pairwise_append.mp ((wellFormedB_iff _ _).mp hWhole).2.2).2.2
      obtain ⟨hNoNative,hNewNative⟩ := private_singleton_completed_projection
        h.substrates.level h.substrates.k_ge_four h.substrates.wellformed
        h.nativeFamily hsep h.complete hsingle hfree hOwnLevel hdis hb hprivate
        (contact_pos_adjacent hpositive) (of_decide_eq_true (positive_contact_facing hpositive)).1
      have hSub : H⊆H++A := List.subset_append_left _ _
      have hNewRoles := h.roles.retain_complete h.nativeFamily h.complete hSub
      have hNewInputs := h.substrates.append_without_native hWhole hOwnLevel hNoNative
      have hStop := hNewNative.stop_projection h.substrates.level h.substrates.k_ge_four
        h.substrates.width hNewRoles
      have hPrep := preparation_from_native_projection hNewInputs hStop hInv.1 hInv.2
      have hWest := h.childWest.append_own_level h.substrates.level hWhole hOwnLevel
      have hApp : NormalizerProjection n j p.layout (H++A) ∧
          FinisherProjection n j p.layout (H++A) := by
        subst A
        exact private_mate_apparatus_projection hPrep.context hPrep.south hPrep.north
          hWest h.normalizer h.finisher haddr ho
      exact ⟨⟨hNewInputs,hNewNative,h.complete.mono hSub,hNewRoles,hWest,
        hApp.1,hApp.2,hInv.1,hInv.2⟩,hNoNative⟩

/-- Complete same-level free-helper closure, starting with the actual full
legal cut and the actual active/recursive host evidence. No reader-port,
private-contact, or large-exception exclusion remains a premise. -/
theorem legal_same_level_helper_scheduled_state {n s j k : Nat} {p : Plan}
    {origins : List Pos} {index : Raw→Option Nat} {H A F : Assembly}
    (state : ActiveChart n s j p H) (hEnvelope : RawEnvelopeOf state)
    (forest : OccurrenceForest n s H (j+1)) (consumed : ConsumedDescendants forest)
    (hcovered : forest.TargetCovered)
    (h : ScheduledSystemState p n s j k origins index H)
    (hsep : NativeOriginsSeparated k origins) (htau : 16*n≤2*s)
    (hPalette : ∀b∈H,b.tile<nativeTileLimit n (j+1))
    (hF : F∈Generated.freeInventory) (v : Pos)
    (hperm : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n j) F)))
    (hWA : wellFormedB (fullCompilerSystem n s) A=true)
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++A)=true)
    (hcut : (fullCompilerSystem n s).tau≤cut (fullCompilerSystem n s) A H) :
    ScheduledSystemState p n s j k origins index (H++A) ∧ nativeCells n j A=[] := by
  have hdis : disjointB H A=true :=
    (disjointB_iff H A).mpr
      (List.pairwise_append.mp ((wellFormedB_iff _ _).mp hWhole).2.2).2.2
  have hdock := actual_helper_docking state hEnvelope forest consumed h.substrates.level
    h.substrates.level htau hPalette h.saturated h.owned hF v hperm hWA hdis hcut
  exact actual_helper_scheduled_state forest hcovered (by omega) h hsep
    (fun a ha=>(SmallExceptionalBudget.placed_free_tile_interval hF v hperm a ha).1)
    hWhole hdock

end LogstarSquare.ColumnPlan

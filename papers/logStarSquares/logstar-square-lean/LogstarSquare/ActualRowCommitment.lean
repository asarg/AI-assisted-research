import LogstarSquare.ScheduledRowInputs
import LogstarSquare.RawCompletionAncestry

/-!
# A physical legal row cut determines the complete next scheduled raw

The hypotheses are the concrete scheduled column, unseeded raw history,
and independently completed recursive children. Complete coating words,
the offered role, exact source index, and native completion are conclusions.
-/

namespace LogstarSquare.HostedActiveRowMerge
open Compiler RawContext NativeSource ColumnPlan ActiveCharts
open UnseededRawHelperClosure RecursiveOccurrences HostedForestGeometry
open Ports PrivateAtoms ReaderAttachment FunctionalFrontier ActiveInterfaceSeparation
open SparseCoatingSurfaces PartialWordTemplates CompleteWordFromAnchor
open PartialHostedTransition HostedRowSchedule CounterWordCuts CoatingWordProfiles
open FunctionalRowCut RawCompletionAncestry RawSeedPromotion

structure PhysicalRowCommitment {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} (c : ColumnChart n s j (compiledPlan n j) d stage H)
    (r : UnseededRawChart n s j k (compiledPlan n j).parameters B)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B) where
  north : List Nat
  south : List Nat
  commitment : RowCommitment c.view (r.view hSat hOwn) north south
  role : r.raw.role=(compiledPlan n j).role d (stage+1)
  index : r.index=(compiledPlan n j).rowIndex d (stage+1)
  northLength : (north.length : Int)=(compiledPlan n j).width
  southLength : (south.length : Int)=(compiledPlan n j).width
  complete : NativeOriginsComplete n j k [r.raw.origin.add ⟨(compiledPlan n j).x,1⟩] B

theorem raw_complete_of_A {n s j k : Nat} {p : RawContext.Parameters} {B : Assembly}
    (r : UnseededRawChart n s j k p B)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B)
    {b : Cell} (hb : b∈B)
    (he : (fullCompilerSystem n s).edge b.tile .south=levelGlue (j+1) 21) :
    (r.raw.role=.basic ∨ r.raw.role=.cap) ∧
      NativeOriginsComplete n j k [r.raw.origin.add ⟨p.x,1⟩] B := by
  obtain ⟨g,hg,ht,_,_,hr⟩ := raw_A_gate (r.view hSat hOwn) r.substrates.level hb he
  exact ⟨hr,south_raw_complete r.substrates.level r.substrates.wellformed
    r.substrates.width r.stopProjection hSat hOwn hb g hg ht⟩

theorem physical_row_commitment {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} (c : ColumnChart n s j (compiledPlan n j) d stage H)
    (r : UnseededRawChart n s j k (compiledPlan n j).parameters B)
    {origins : List Pos}
    (hState : ScheduledSystemState (compiledPlan n j) n s j k origins
      (compiledPlan n j).scheduledIndex c.view.localCells)
    (targets : ScheduledChildTargets n s j (compiledPlan n j) c.view.localCells)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B)
    (hPaletteH : ∀a∈H,a.tile<nativeTileLimit n (j+1))
    (hPaletteB : ∀a∈B,a.tile<nativeTileLimit n (j+1))
    (forest : OccurrenceForest n s B (j+1)) (hcovered : forest.ClosedTargetCovered)
    (hslots : RawSlots (compiledPlan n j).parameters r.raw forest)
    (hn : 0<n) (htau : 16*n≤2*s) (hs : 0<s)
    (hside : (compiledPlan n j).parameters.x=moduleSide n j)
    (hdis : disjointB H B=true)
    (hcut : (fullCompilerSystem n s).tau≤functionalCut n s j H B) :
    Nonempty (PhysicalRowCommitment c r hSat hOwn) := by
  let p := compiledPlan n j
  let rv := r.view hSat hOwn
  have hj := r.substrates.level
  have hp : Valid p := compiledPlan_valid hj
  have hx : 4≤p.x := by have := hp.x_bound; omega
  have hL : 8≤p.L := by have := hp.L_bound; omega
  have hC := c.scheduled_supports hState
  have hR : RawSupports rv := ⟨r.stopProjection,hSat,hOwn⟩
  have hNorth := c.scheduled_north_surface hState targets hPaletteH htau hs
  have hSouth := (r.substrates.unseeded_raw_surface_words_from_forest r.role
    hSat hOwn r.unseeded hPaletteB forest hcovered hslots hn htau hs hside).1
  change NorthSurfaceWord n s j p.parameters (placedRaw (p.raw d stage) c.view.origin)
    (rawNorthProfile p.x p.L (p.rowIndex d stage)) H at hNorth
  change SouthSurfaceWord n s j rv.raw (rawSouthProfile p.x p.L r.index) B at hSouth
  have hstage : stage<p.q+p.r+2 := by
    have hh : stage≤p.q+p.r+2 := c.stageBound
    by_cases hlt : stage<p.q+p.r+2
    · exact hlt
    exfalso
    have he : stage=p.q+p.r+2 := by omega
    have hz := final_column_functional_zero (he ▸ c.view) hj hdis
    have ht : (fullCompilerSystem n s).tau=2*s := rfl
    rw [hz,ht] at hcut
    omega
  have hi : stage+1<p.rowCount := by change stage+1<p.q+p.r+3; omega
  by_cases hbridge : stage=p.q+1
  · have hnidx : p.rowIndex d stage=none := by simp only [Plan.rowIndex,ite_eq_left (Or.inl hbridge)]
    have hnorth : NorthSurfaceWord n s j p.parameters
        (placedRaw (p.raw d stage) c.view.origin) (northCapProfile p.x p.L) H := by
      simpa only [hnidx,rawNorthProfile] using hNorth
    have hphase : p.context d stage=bridgeContext (sweep d) := by
      rw [hbridge]; exact bridge_context p d
    obtain ⟨a,ha,b,hb,he,hpos⟩ := bridge_cut_has_A c.view hj htau rfl rfl
      (sweep d) hx hL hphase hC.saturated r.substrates.wellformed hdis hnorth hcut
    have hface := (of_decide_eq_true (positive_contact_facing hpos)).1
    have hraw := raw_complete_of_A r hSat hOwn hb (hface.symm.trans he)
    cases hind : r.index with
    | none =>
      have hr : rv.raw.role=.cap := by
        change r.raw.role=.cap
        simpa only [hind,sourceRoleAt] using r.role
      have hsouth : SouthSurfaceWord n s j rv.raw (southCapProfile p.x p.L) B := by
        simpa only [hind,rawSouthProfile] using hSouth
      have hcommit := bridge_cap_commitment c.view rv hj htau rfl rfl (sweep d) hx hL
        hphase hr hC hR hdis hnorth hsouth hcut
      exact False.elim (hcommit.bridge_cap_impossible hj htau rfl rfl (sweep d) hx hL hdis hcut)
    | some offered =>
      have ho : offered≤p.L := by
        have hh := r.substrates.allowed r.raw (by simp)
        have ho' : offered≤nativeLength k := by simpa only [hind,AllowedIndex] using hh
        have hw : p.L=nativeLength k := r.substrates.width
        omega
      have hr : rv.raw.role=.basic := hraw.1.resolve_right (by
        intro hc
        have he := (sourceRoleAt_cap_iff k r.index).mp (r.role.symm.trans hc)
        rw [hind] at he
        cases he)
      have hsouth : SouthSurfaceWord n s j rv.raw (southBasicProfile p.x p.L offered) B := by
        simpa only [hind,rawSouthProfile] using hSouth
      have hcommit := bridge_basic_commitment c.view rv hj htau rfl rfl (sweep d) hx hL ho
        hphase hr hC hR hdis hnorth hsouth hcut
      have hsucc := hcommit.bridge_successor hj htau rfl rfl (sweep d) hx hL ho hdis hcut
      have hnext := bridge_next_schedule hp d hsucc
      have hn : stage+1=p.q+2 := by omega
      refine ⟨⟨_,_,hcommit,?_,?_,bridge_length p _ hx hL,
        offered_basic_length p offered hx ho,hraw.2⟩⟩
      · change r.raw.role=p.role d (stage+1)
        rw [hn]
        exact hr.trans hnext.1.symm
      · simpa only [hn] using hind.trans hnext.2.symm
  · have hprogress := ordinary_stage_progress_bound hp hstage hbridge
    have hindex : currentIndex p.L (p.progress stage) (sweep d)≤p.L :=
      currentIndex_le _ _ _ (by omega)
    have hnidx : p.rowIndex d stage=some (currentIndex p.L (p.progress stage) (sweep d)) := by
      simp only [Plan.rowIndex,ite_eq_right (by omega : ¬(stage=p.q+1 ∨ stage=p.q+p.r+2))]
    have hnorth : NorthSurfaceWord n s j p.parameters
        (placedRaw (p.raw d stage) c.view.origin)
        (northBasicProfile p.x p.L (currentIndex p.L (p.progress stage) (sweep d))) H := by
      simpa only [hnidx,rawNorthProfile] using hNorth
    have hphase := accepting_context p d hi hbridge
    obtain ⟨a,ha,b,hb,he,hpos⟩ := accepting_cut_has_A c.view hj htau rfl rfl
      (sweep d) (p.counterMode stage) hx hindex hphase hC.saturated
      r.substrates.wellformed hdis hnorth hcut
    have hface := (of_decide_eq_true (positive_contact_facing hpos)).1
    have hraw := raw_complete_of_A r hSat hOwn hb (hface.symm.trans he)
    cases hind : r.index with
    | none =>
      have hr : rv.raw.role=.cap := by
        change r.raw.role=.cap
        simpa only [hind,sourceRoleAt] using r.role
      have hsouth : SouthSurfaceWord n s j rv.raw (southCapProfile p.x p.L) B := by
        simpa only [hind,rawSouthProfile] using hSouth
      have hcommit := accepting_cap_commitment c.view rv hj htau rfl rfl (sweep d)
        (p.counterMode stage) hx hL hindex hphase hr hC hR hdis hnorth hsouth hcut
      have hnext := committed_cap_schedule hj htau hbridge hdis hcommit hcut
      exact ⟨⟨_,_,hcommit,hr.trans hnext.1.symm,hind.trans hnext.2.symm,
        accepting_length p _ _ _ hx hindex,offered_cap_length p hx hL,hraw.2⟩⟩
    | some offered =>
      have ho : offered≤p.L := by
        have hh := r.substrates.allowed r.raw (by simp)
        have ho' : offered≤nativeLength k := by simpa only [hind,AllowedIndex] using hh
        have hw : p.L=nativeLength k := r.substrates.width
        omega
      have hr : rv.raw.role=.basic := hraw.1.resolve_right (by
        intro hc
        have he := (sourceRoleAt_cap_iff k r.index).mp (r.role.symm.trans hc)
        rw [hind] at he
        cases he)
      have hsouth : SouthSurfaceWord n s j rv.raw (southBasicProfile p.x p.L offered) B := by
        simpa only [hind,rawSouthProfile] using hSouth
      have hcommit := accepting_basic_commitment c.view rv hj htau rfl rfl (sweep d)
        (p.counterMode stage) hx hindex ho hphase hr hC hR hdis hnorth hsouth hcut
      have hnext := committed_basic_schedule hj htau hbridge ho hdis hcommit hcut
      exact ⟨⟨_,_,hcommit,hr.trans hnext.1.symm,hind.trans hnext.2.symm,
        accepting_length p _ _ _ hx hindex,offered_basic_length p offered hx ho,hraw.2⟩⟩

end LogstarSquare.HostedActiveRowMerge

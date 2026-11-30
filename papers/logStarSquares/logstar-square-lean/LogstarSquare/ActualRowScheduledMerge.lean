import LogstarSquare.ActualRowCommitment
import LogstarSquare.CompletedRawScheduledState
import LogstarSquare.RawCoordinateTransport
import LogstarSquare.ScheduledStateUnion
import LogstarSquare.SlotTargetTransport

/-! The actual word-cut commitment composes both entire scheduled operands.
The offered raw is re-expressed in the old column frame only after the cut
has fixed its exact slot and numeric index. -/

namespace LogstarSquare.HostedActiveRowMerge
open Compiler RawContext NativeSource ColumnPlan ActiveCharts
open UnseededRawHelperClosure RecursiveOccurrences HostedForestGeometry
open Ports PrivateAtoms ReaderAttachment FunctionalFrontier ActiveInterfaceSeparation
open PartialWordTemplates HostedRowMerge RawSeedPromotion

private theorem pos_sub_add (a b : Pos) : (a.sub b).add b=a := by
  cases a
  cases b
  simp [Pos.sub,Pos.add]

private theorem pos_add_unplace (a b : Pos) : (a.add b).add (Pos.zero.sub b)=a := by
  cases a
  cases b
  simp [Pos.sub,Pos.add,Pos.zero]
  omega

private theorem raw_eq_of_origin_role {a b : Raw} (ho : a.origin=b.origin)
    (hr : a.role=b.role) : a=b := by
  cases a
  cases b
  simp_all

theorem PhysicalRowCommitment.placed_raw {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn) :
    r.raw=placedRaw ((compiledPlan n j).raw d (stage+1)) c.view.origin :=
  raw_eq_of_origin_role h.commitment.nextOrigin h.role

theorem PhysicalRowCommitment.local_raw {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn) :
    placedRaw r.raw (Pos.zero.sub c.view.origin)=(compiledPlan n j).raw d (stage+1) := by
  apply raw_eq_of_origin_role _ h.role
  change r.raw.origin.add (Pos.zero.sub c.view.origin)=_
  have ho := h.commitment.nextOrigin
  change r.raw.origin=((compiledPlan n j).raw d (stage+1)).origin.add c.view.origin at ho
  rw [ho]
  exact pos_add_unplace _ _

theorem PhysicalRowCommitment.row_sites {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn)
    (hPalette : ∀a∈B,a.tile<atomTileOffset n j+1549) :
    ∀b∈B,∃z,ColumnEnvelopes.RowSite (compiledPlan n j) d (stage+1) z ∧
      b.pos=z.add c.view.origin := by
  intro b hb
  refine ⟨b.pos.sub c.view.origin,
    raw_envelope_row_site (r.envelope hSat hOwn hPalette b hb) h.commitment.nextOrigin,?_⟩
  exact (pos_sub_add _ _).symm

def PhysicalRowCommitment.column {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn) (hdis : disjointB H B=true)
    (hPalette : ∀a∈B,a.tile<atomTileOffset n j+1549) :
    ColumnChart n s j (compiledPlan n j) d (stage+1) (H++B) :=
  mergeChart c (r.view hSat hOwn) h.commitment h.role hdis h.northLength h.southLength
    (h.row_sites hPalette)

theorem PhysicalRowCommitment.raw_scheduled {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn)
    (targets : ScheduledChildTargets n s j (compiledPlan n j) (unplace c.view.origin B)) :
    ScheduledSystemState (compiledPlan n j) n s j k
      [((compiledPlan n j).raw d (stage+1)).origin.add ⟨(compiledPlan n j).x,1⟩]
      (compiledPlan n j).scheduledIndex (unplace c.view.origin B) := by
  let v := Pos.zero.sub c.view.origin
  let rlocal := r.translate v
  have he : rlocal.raw=(compiledPlan n j).raw d (stage+1) := h.local_raw
  have hi : stage+1<(compiledPlan n j).rowCount := by
    have hh := h.commitment.stageBound
    change stage+1<(compiledPlan n j).q+(compiledPlan n j).r+3
    omega
  have hInputs := rlocal.substrates
  have hFamily := rlocal.family
  have hComplete := h.complete.translate v
  have hc : NativeOriginsComplete n j k
      [rlocal.raw.origin.add ⟨(compiledPlan n j).x,1⟩] (translate v B) := by
    have hop : (r.raw.origin.add ⟨(compiledPlan n j).x,1⟩).add v=
        rlocal.raw.origin.add ⟨(compiledPlan n j).x,1⟩ := native_offset_translate _ v _
    simpa only [List.map_cons,List.map_nil,hop] using hComplete
  have hTypes := rlocal.unseeded.preparedRawTypes rlocal.substrates.level
    rlocal.substrates.wellformed (hSat.translate v) (hOwn.translate v)
  change TypedSubstrateInputs (compiledPlan n j).parameters [rlocal.raw] n s j k
    (fun _=>r.index) (unplace c.view.origin B) at hInputs
  rw [he,h.index] at hInputs
  rw [he] at hFamily hc
  exact completed_raw_scheduled_state d ⟨stage+1,hi⟩ hInputs hFamily hc targets
    (hSat.translate v) (hOwn.translate v) hTypes

theorem PhysicalRowCommitment.scheduled_merge {n s j k : Nat} {d : SeedRole} {stage : Nat}
    {H B : Assembly} {c : ColumnChart n s j (compiledPlan n j) d stage H}
    {r : UnseededRawChart n s j k (compiledPlan n j).parameters B}
    {hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) B}
    {hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) B}
    (h : PhysicalRowCommitment c r hSat hOwn) {origins : List Pos}
    (old : ScheduledSystemState (compiledPlan n j) n s j k origins
      (compiledPlan n j).scheduledIndex c.view.localCells)
    (targets : ScheduledChildTargets n s j (compiledPlan n j) (mergedLocal c.view B))
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++B)=true) :
    ScheduledSystemState (compiledPlan n j) n s j k
      (origins++[((compiledPlan n j).raw d (stage+1)).origin.add ⟨(compiledPlan n j).x,1⟩])
      (compiledPlan n j).scheduledIndex (mergedLocal c.view B) := by
  have hRaw := h.raw_scheduled (targets.mono (List.subset_append_right _ _))
  have hWF := wellFormedB_translate hWhole (Pos.zero.sub c.view.origin)
  change wellFormedB (fullCompilerSystem n s) (unplace c.view.origin (H++B))=true at hWF
  rw [mergedLocal_unplaced] at hWF
  exact old.append hRaw targets hWF

end LogstarSquare.HostedActiveRowMerge

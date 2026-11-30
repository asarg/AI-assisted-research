import LogstarSquare.JoinedColumnSelection
import LogstarSquare.ColumnDockingTransport
import LogstarSquare.HostedJMerge

/-! A joined chart retains the common physical origin established by the
actual J attachment. Both original columns remain available as views;
pending preparation cells are allocated to their actual row and sweep. -/

namespace LogstarSquare.ActiveCharts
open Compiler RawContext NativeSource ColumnPlan ColumnEnvelopes FunctionalFrontier
open ActiveInterfaceSeparation ColumnJoinGeometry JoinedJoinInactivity HostedRowMerge
open HostedJMerge JoinedHelper

structure AlignedJoinedChart (n s j : Nat) (p : ColumnPlan.Plan) (H : Assembly) where
  functional : JoinedInterfaceView n s j p H
  joining : JoinedJView n s j p.layout H
  forwardOrigin : functional.forward.origin=joining.origin
  reverseOrigin : functional.reverse.origin=joining.origin

def AlignedJoinedChart.active {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (c : AlignedJoinedChart n s j p H) : ActiveChart n s j p H :=
  .joined c.functional p.layout c.joining

def AlignedJoinedChart.mergedLocal {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (c : AlignedJoinedChart n s j p H) (A : Assembly) : Assembly :=
  c.joining.localCells++unplace c.joining.origin A

theorem AlignedJoinedChart.merged_placed {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (c : AlignedJoinedChart n s j p H) (A : Assembly) :
    H++A=translate c.joining.origin (c.mergedLocal A) := by
  simp only [AlignedJoinedChart.mergedLocal,AssemblyOrder.translate_append,
    ←c.joining.placed,place_unplace]

theorem AlignedJoinedChart.unplace_host {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (c : AlignedJoinedChart n s j p H) : unplace c.joining.origin H=c.joining.localCells :=
  (congrArg (unplace c.joining.origin) c.joining.placed).trans (unplace_place _ _)

theorem AlignedJoinedChart.column_local_subset {n s j : Nat} {p : ColumnPlan.Plan}
    {H C : Assembly} {d : SeedRole} {stage : Nat} (c : AlignedJoinedChart n s j p H)
    (v : ColumnInterfaceView n s j p d stage C) (hSub : C⊆H)
    (hOrigin : v.origin=c.joining.origin) : v.localCells⊆c.joining.localCells := by
  have hh := AssemblyOrder.translate_mono hSub (Pos.zero.sub c.joining.origin)
  change unplace c.joining.origin C⊆unplace c.joining.origin H at hh
  have hv : unplace c.joining.origin C=v.localCells := by
    calc
      unplace c.joining.origin C = unplace c.joining.origin (translate v.origin v.localCells) :=
        congrArg (unplace c.joining.origin) v.placed
      _ = v.localCells := by rw [hOrigin,unplace_place]
  simpa only [hv,c.unplace_host] using hh

theorem AlignedJoinedChart.forward_local_subset {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} (c : AlignedJoinedChart n s j p H) :
    c.functional.forward.localCells⊆c.joining.localCells :=
  c.column_local_subset c.functional.forward c.functional.forwardPresent c.forwardOrigin

theorem AlignedJoinedChart.reverse_local_subset {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} (c : AlignedJoinedChart n s j p H) :
    c.functional.reverse.localCells⊆c.joining.localCells :=
  c.column_local_subset c.functional.reverse c.functional.reversePresent c.reverseOrigin

theorem retained_column_cells {n s j : Nat} {p : ColumnPlan.Plan} {d : SeedRole}
    {stage : Nat} {C incoming whole : Assembly}
    (v : ColumnInterfaceView n s j p d stage C) (origin : Pos)
    (hOrigin : v.origin=origin) (hSub : v.localCells⊆whole) :
    C⊆translate origin (selectedColumn p n j d v.localCells incoming whole) := by
  have hp : C=translate origin v.localCells :=
    v.placed.trans (congrArg (fun z => translate z v.localCells) hOrigin)
  intro a ha
  have hm : a∈translate origin v.localCells := by simpa only [←hp] using ha
  exact AssemblyOrder.translate_mono (old_subset_selectedColumn hSub) origin hm

def AlignedJoinedChart.extendedFunctional {n s j k : Nat} {p : ColumnPlan.Plan}
    {H A : Assembly} (c : AlignedJoinedChart n s j p H)
    {origins : List Pos} {index : Raw→Option Nat}
    (h : ScheduledSystemState p n s j k origins index (c.mergedLocal A))
    (hTypes : ∀a∈unplace c.joining.origin A,∃u,u<1549 ∧ a.tile=u+atomTileOffset n j)
    (hNative : nativeCells n j (unplace c.joining.origin A)=[]) :
    JoinedInterfaceView n s j p (H++A) := by
  let incoming := unplace c.joining.origin A
  let whole := c.mergedLocal A
  have hFSub : c.functional.forward.localCells⊆whole :=
    fun _ ha => List.mem_append_left _ (c.forward_local_subset ha)
  have hRSub : c.functional.reverse.localCells⊆whole :=
    fun _ ha => List.mem_append_left _ (c.reverse_local_subset ha)
  let f := selectedColumnView c.functional.forward h hFSub hTypes hNative c.joining.origin
  let r := selectedColumnView c.functional.reverse h hRSub hTypes hNative c.joining.origin
  have hFKeep := retained_column_cells (incoming:=incoming) c.functional.forward c.joining.origin c.forwardOrigin hFSub
  have hRKeep := retained_column_cells (incoming:=incoming) c.functional.reverse c.joining.origin c.reverseOrigin hRSub
  refine {
    forwardCells := translate c.joining.origin
      (selectedColumn p n j .forward c.functional.forward.localCells incoming whole)
    reverseCells := translate c.joining.origin
      (selectedColumn p n j .reverse c.functional.reverse.localCells incoming whole)
    laterCells := c.functional.laterCells++translate c.joining.origin (laterSelection n j incoming)
    forward := f
    reverse := r
    forwardPresent := ?_
    reversePresent := ?_
    cover := ?_
    laterTypes := ?_
    wellFormed := ?_ }
  · intro a ha
    have hh := AssemblyOrder.translate_mono
      (selectedColumn_subset (p:=p) (n:=n) (j:=j) (d:=.forward)
        (old:=c.functional.forward.localCells) (incoming:=incoming) (whole:=whole)) c.joining.origin ha
    simpa only [whole,←c.merged_placed A] using hh
  · intro a ha
    have hh := AssemblyOrder.translate_mono
      (selectedColumn_subset (p:=p) (n:=n) (j:=j) (d:=.reverse)
        (old:=c.functional.reverse.localCells) (incoming:=incoming) (whole:=whole)) c.joining.origin ha
    simpa only [whole,←c.merged_placed A] using hh
  · intro a ha
    rcases List.mem_append.mp ha with ho | hn
    · rcases c.functional.cover a ho with hf | hr | hl
      · exact Or.inl (hFKeep hf)
      · exact Or.inr (Or.inl (hRKeep hr))
      · exact Or.inr (Or.inr (List.mem_append_left _ hl))
    · have hA : a∈translate c.joining.origin incoming := by
        change a∈translate c.joining.origin (unplace c.joining.origin A)
        rw [place_unplace]
        exact hn
      obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp hA
      rcases incoming_selected_cover (oldF:=c.functional.forward.localCells)
        (oldR:=c.functional.reverse.localCells) (p:=p) (n:=n) (j:=j)
        (List.subset_append_right c.joining.localCells incoming) ha₀ with hf | hr | hl
      · exact Or.inl (List.mem_map.mpr ⟨a₀,hf,rfl⟩)
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨a₀,hr,rfl⟩))
      · exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨a₀,hl,rfl⟩)))
  · intro a ha
    rcases List.mem_append.mp ha with ho | hn
    · exact c.functional.laterTypes a ho
    · obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp hn
      exact laterSelection_types hTypes a₀ ha₀
  · have hh := wellFormedB_translate h.substrates.wellformed c.joining.origin
    simpa only [←c.merged_placed A] using hh

def AlignedJoinedChart.extend_scheduled {n s j k : Nat} {p : ColumnPlan.Plan}
    {H A : Assembly} (c : AlignedJoinedChart n s j p H)
    {origins : List Pos} {index : Raw→Option Nat}
    (h : ScheduledSystemState p n s j k origins index (c.mergedLocal A))
    (hTypes : ∀a∈unplace c.joining.origin A,∃u,u<1549 ∧ a.tile=u+atomTileOffset n j)
    (hNative : nativeCells n j (unplace c.joining.origin A)=[]) :
    AlignedJoinedChart n s j p (H++A) where
  functional := c.extendedFunctional h hTypes hNative
  joining := {
    localCells := c.mergedLocal A
    origin := c.joining.origin
    placed := c.merged_placed A
    wellFormed := h.substrates.wellformed
    normalizers := h.normalizer
    endpoints := fun d top => List.mem_append_left _ (c.joining.endpoints d top) }
  forwardOrigin := rfl
  reverseOrigin := rfl

/-- The common coordinate witness is established by the actual J merger,
not assumed anew at each later helper attachment. -/
def alignedJoinColumns {n s j : Nat} {p : ColumnPlan.Plan} {i k : Nat} {A B : Assembly}
    (a : ColumnChart n s j p .forward i A) (b : ColumnChart n s j p .reverse k B)
    (h : JoinCommitment a b) (hdis : disjointB A B=true)
    (hF : a.view.layout=p.layout) (hR : b.view.layout=p.layout) :
    AlignedJoinedChart n s j p (A++B) := by
  refine {
    functional := (joinColumns a b h hdis).functional
    joining := {
      localCells := a.view.localCells++b.view.localCells
      origin := a.view.origin
      placed := ?_
      wellFormed := wellFormed_append a.view.wellFormed b.view.wellFormed (joined_local_disjoint h hdis)
      normalizers := ?_
      endpoints := ?_ }
    forwardOrigin := ?_
    reverseOrigin := ?_ }
  · rw [AssemblyOrder.translate_append,←a.view.placed,←h.sameOrigin,←b.view.placed]
  · intro c hc g ht
    rcases List.mem_append.mp hc with hc | hc
    · simpa only [hF] using a.normalizers c hc g ht
    · simpa only [hR] using b.normalizers c hc g ht
  · intro d top
    cases d <;> cases top
    · exact List.mem_append_left _ (by simpa only [hF] using h.forwardBottom)
    · exact List.mem_append_left _ (by simpa only [hF] using h.forwardTop)
    · exact List.mem_append_right _ (by simpa only [hF] using h.reverseBottom)
    · exact List.mem_append_right _ (by simpa only [hF] using h.reverseTop)
  · cases h.finalForward
    rfl
  · cases h.finalReverse
    exact h.sameOrigin

end LogstarSquare.ActiveCharts

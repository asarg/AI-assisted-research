import LogstarSquare.HostedFunctionalJoin

/-!
# Physical separation of the active single-level interfaces

Canonical chart coordinates are explicitly translated to the actual
operand positions. Prepared raws expose functional faces only to the south;
committed rooted columns can expose them only at their north frontier.
Consequently raw/raw and column/column functional cuts vanish, while final
columns and joined apparatus have no live functional contribution at all.

These are interface projections of the highest active states. Native
histories and strict recursive occurrences are recorded separately.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LogstarSquare.ActiveInterfaceSeparation
open Generated Ports RawContext Compiler PrivateAtoms ReaderAttachment
open FunctionalFrontier FunctionalRowCut

structure RawInterfaceView (n s j : Nat) (p : RawContext.Parameters) (H : Assembly) where
  raw : Raw
  profile : Raw → Int → Nat
  wellFormed : wellFormedB (fullCompilerSystem n s) H=true
  types : PreparedRawTypes n j H
  southLocated : ∀ a ∈ H,∀ gate ∈ southGates,a.tile=gate.tile+atomTileOffset n j →
    SouthLocation p [raw] profile gate a.pos

structure ColumnInterfaceView (n s j : Nat) (p : ColumnPlan.Plan)
    (d : SeedRole) (stage : Nat) (H : Assembly) where
  localCells : Assembly
  origin : Pos
  placed : H=translate origin localCells
  layout : NormalizerGeometry.Layout
  northProfile : Raw → Int → Nat
  southProfile : Raw → Int → Nat
  wellFormed : wellFormedB (fullCompilerSystem n s) localCells=true
  chart : PreJoinLocated n j p layout d stage localCells
  committed : CommittedRows p d stage localCells
  northLocated : ∀ a ∈ localCells,∀ gate ∈ northGates,a.tile=gate.tile+atomTileOffset n j →
    ColumnPlan.NorthPlannedLocation p northProfile gate a.pos
  southLocated : ∀ a ∈ localCells,∀ gate ∈ southGates,a.tile=gate.tile+atomTileOffset n j →
    SouthLocation p.parameters p.raws southProfile gate a.pos

theorem disjoint_symm {A B : Assembly} (h : disjointB A B=true) : disjointB B A=true := by
  apply (disjointB_iff B A).mpr
  intro b hb a ha he
  exact (disjointB_iff A B).mp h a ha b hb he.symm

theorem disjoint_sub_left {A B C : Assembly} (h : disjointB A B=true) (hCA : C ⊆ A) :
    disjointB C B=true := by
  apply (disjointB_iff C B).mpr
  intro c hc b hb
  exact (disjointB_iff A B).mp h c (hCA hc) b hb

theorem occupied_neighbor_translate {H : Assembly} {a : Cell} (v : Pos) (e : Dir)
    (h : Occupied H (a.pos.add e.step)) :
    Occupied (translate v H) ((translateCell v a).pos.add e.step) := by
  obtain ⟨c,hc,hp⟩ := h
  refine ⟨translateCell v c,List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
  rw [translateCell_pos,hp,translateCell_pos]
  cases a.pos
  cases v
  cases e <;> simp [Pos.add,Dir.step,Int.add_assoc,Int.add_comm,Int.add_left_comm]

/-- The canonical frontier theorem remains valid for the actual translated
operand, without translating or idealizing the opposing assembly. -/
theorem ColumnInterfaceView.positive_functional {n s j : Nat} {p : ColumnPlan.Plan}
    {d : SeedRole} {stage : Nat} {H B : Assembly}
    (c : ColumnInterfaceView n s j p d stage H) (hj : j<levelCount n)
    (hdis : disjointB H B=true) {a b : Cell} (ha : a ∈ H) (hb : b ∈ B)
    (e : Dir) {g : Nat} (hg : functionalB g=true)
    (he : (fullCompilerSystem n s).edge a.tile e=levelGlue (j+1) g)
    (hpos : 0<contact (fullCompilerSystem n s) a b e) :
    e=.north ∧ stage<p.q+p.r+2 ∧ ∃ k : Int,
      0≤k ∧ k<p.width ∧ a.pos=(activePos p d stage k).add c.origin := by
  rw [c.placed] at ha hdis
  obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp ha
  have he₀ : (fullCompilerSystem n s).edge a₀.tile e=levelGlue (j+1) g := he
  rcases current_functional_position hj c.wellFormed c.chart c.northLocated c.southLocated
      ha₀ e hg he₀ with
    ⟨rfl,i,hi,hfinal,k,hk,hkw,hp⟩ | ⟨rfl,i,hi,hstage,k,hk,hkw,hp⟩
  · by_cases hs : i=stage
    · subst i
      exact ⟨rfl,hfinal,k,hk,hkw,by rw [translateCell_pos,hp]⟩
    · have hOcc : Occupied c.localCells (a₀.pos.add Dir.north.step) := by
        rw [hp,committed_north_neighbor]
        exact (c.committed i (by omega)).2 k hk hkw
      have hz := occupied_neighbor_contact_zero (S := fullCompilerSystem n s) hdis hb .north
        (occupied_neighbor_translate c.origin .north hOcc)
      omega
  · have hOcc : Occupied c.localCells (a₀.pos.add Dir.south.step) := by
      rw [hp,committed_south_neighbor p d hi]
      exact (c.committed (i-1) (by omega)).1 k hk hkw
    have hz := occupied_neighbor_contact_zero (S := fullCompilerSystem n s) hdis hb .south
      (occupied_neighbor_translate c.origin .south hOcc)
    omega

private theorem sum_zero (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs,f x=0) : (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,h a (by simp),
        ih (by intro x hx; exact h x (List.mem_cons_of_mem a hx))]

theorem functionalCut_zero_of_no_positive {n s j : Nat} {A B : Assembly}
    (h : ∀ a ∈ A,∀ b ∈ B,∀ e,∀ g,functionalB g=true →
      (fullCompilerSystem n s).edge a.tile e=levelGlue (j+1) g →
      ¬0<contact (fullCompilerSystem n s) a b e) : functionalCut n s j A B=0 := by
  apply sum_zero
  intro a ha
  apply sum_zero
  intro b hb
  apply sum_zero
  intro e _
  by_cases hm : functionalMask j ((fullCompilerSystem n s).edge a.tile e)=true
  · obtain ⟨g,hg,he⟩ := (functionalMask_spec _ _).mp hm
    have hn := h a ha b hb e g hg he
    have hz : contact (fullCompilerSystem n s) a b e=0 := by omega
    simp [ordinaryContact,hz]
  · simp [ordinaryContact,hm]

/-- Two prepared raws have south-only functional interfaces. Their full
current-level functional cut is zero at their actual arbitrary positions. -/
theorem raw_raw_functional_zero {n s j : Nat} {p : RawContext.Parameters} {A B : Assembly}
    (a : RawInterfaceView n s j p A) (b : RawInterfaceView n s j p B)
    (hj : j<levelCount n) : functionalCut n s j A B=0 := by
  apply functionalCut_zero_of_no_positive
  intro c hc d hd e g hg he hp
  have hleft := (prepared_functional_position hj a.wellFormed a.types a.southLocated hc e hg he).1
  have hface := (of_decide_eq_true (positive_contact_facing hp)).1
  have hright := (prepared_functional_position hj b.wellFormed b.types b.southLocated hd e.opposite hg
    (hface.symm.trans he)).1
  cases e <;> simp_all [Dir.opposite]

/-- Two rooted columns can expose only north-facing functional ports.
No positive functional contact can join them, at any chart translations. -/
theorem column_column_functional_zero {n s j : Nat} {p : ColumnPlan.Plan}
    {d e : SeedRole} {stageA stageB : Nat} {A B : Assembly}
    (a : ColumnInterfaceView n s j p d stageA A)
    (b : ColumnInterfaceView n s j p e stageB B)
    (hj : j<levelCount n) (hdis : disjointB A B=true) : functionalCut n s j A B=0 := by
  apply functionalCut_zero_of_no_positive
  intro c hc f hf dir g hg he hp
  have hleft := (a.positive_functional hj hdis hc hf dir hg he hp).1
  have hface := (of_decide_eq_true (positive_contact_facing hp)).1
  have hrev : 0<contact (fullCompilerSystem n s) f c dir.opposite := by
    rw [←contact_reverse]
    exact hp
  have hright := (b.positive_functional hj (disjoint_symm hdis) hf hc dir.opposite hg
    (hface.symm.trans he) hrev).1
  cases dir <;> simp_all [Dir.opposite]

/-- The final capped column has no current-level functional contribution
against any disjoint assembly, including partially completed descendants. -/
theorem final_column_functional_zero {n s j : Nat} {p : ColumnPlan.Plan}
    {d : SeedRole} {A B : Assembly}
    (a : ColumnInterfaceView n s j p d (p.q+p.r+2) A)
    (hj : j<levelCount n) (hdis : disjointB A B=true) : functionalCut n s j A B=0 := by
  apply functionalCut_zero_of_no_positive
  intro c hc f hf dir g hg he hp
  have hh := (a.positive_functional hj hdis hc hf dir hg he hp).2.1
  omega

/-- A joined interface contains the two actual retained final-column
operands. Every subsequently added own-level cell is normalization/finishing
apparatus, whose literal palette has no functional face. -/
structure JoinedInterfaceView (n s j : Nat) (p : ColumnPlan.Plan) (H : Assembly) where
  forwardCells : Assembly
  reverseCells : Assembly
  laterCells : Assembly
  forward : ColumnInterfaceView n s j p .forward (p.q+p.r+2) forwardCells
  reverse : ColumnInterfaceView n s j p .reverse (p.q+p.r+2) reverseCells
  forwardPresent : forwardCells ⊆ H
  reversePresent : reverseCells ⊆ H
  cover : ∀ a ∈ H,a ∈ forwardCells ∨ a ∈ reverseCells ∨ a ∈ laterCells
  laterTypes : ∀ a ∈ laterCells,∃ t,1463≤t ∧ t<1549 ∧ a.tile=t+atomTileOffset n j
  wellFormed : wellFormedB (fullCompilerSystem n s) H=true

/-- Functional inactivity is retained after the physical F/R join and all
subsequent normalization/finishing additions. -/
theorem joined_functional_zero {n s j : Nat} {p : ColumnPlan.Plan} {H B : Assembly}
    (h : JoinedInterfaceView n s j p H) (hj : j<levelCount n)
    (hdis : disjointB H B=true) : functionalCut n s j H B=0 := by
  apply functionalCut_zero_of_no_positive
  intro a ha b hb e g hg he hp
  rcases h.cover a ha with hf | hr | hl
  · have hh := (h.forward.positive_functional hj
      (disjoint_sub_left hdis h.forwardPresent) hf hb e hg he hp).2.1
    omega
  · have hh := (h.reverse.positive_functional hj
      (disjoint_sub_left hdis h.reversePresent) hr hb e hg he hp).2.1
    omega
  · obtain ⟨t,htlo,_,ht⟩ := h.laterTypes a hl
    have hat := ((wellFormedB_iff _ _).mp h.wellFormed).2.1 a ha
    have hsmall := (full_current_functional_face hj hat e hg he).1
    omega

end LogstarSquare.ActiveInterfaceSeparation

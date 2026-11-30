import LogstarSquare.ActiveAnchorGeometry
import LogstarSquare.ActiveJoinGeometry
import LogstarSquare.FrozenFunctionalIsolation

/-!
# Large exceptional contacts of a whole free component

This module reduces an actual translated, permuted complete-inventory
component to the physical A or J geometry. It covers all active host
variants and all strict retained recursive occurrences. No partial helper
production, output-only boundary model, or exceptional-cut equality is a
premise.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace LogstarSquare.ActiveHelperExceptions
open Generated Ports RawContext Compiler PrivateAtoms ReaderAttachment StrengthLift
open ActiveInterfaceSeparation ActiveCharts ExceptionalHostCut RecursiveOccurrences
open ActiveAnchorGeometry ActiveJoinGeometry JFreeHelpers RawSeedPromotion

def RawEnvelopeOf {n s j : Nat} {p : ColumnPlan.Plan} {H : Assembly}
    (state : ActiveChart n s j p H) : Prop :=
  match state with
  | .raw r => ∀a∈H,RawEnvelope p.parameters r.raw a.pos
  | _ => True

theorem inventory_tile_valid {F : Assembly} (hF : F∈freeInventory) {a : Cell} (ha : a∈F) :
    a.tile<1549 :=
  ((wellFormedB_iff _ _).mp (frozen_listed_producible F hF).wellFormed).2.1 a ha

theorem inventory_A_singleton {F : Assembly} (hF : F∈freeInventory)
    {a : Cell} (ha : a∈F) (d : Dir) (he : freeSystem.edge a.tile d=21) : F=[a] := by
  rcases frozen_functional_isolation F hF with hlen | hclean
  · cases F with
    | nil => cases ha
    | cons b F =>
        have hnil : F=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst F
        have hab := List.mem_singleton.mp ha
        simp only [hab]
  · rcases hclean a ha d with hz | hp
    · omega
    · rw [he] at hp
      change 0<0 at hp
      omega

theorem placed_eq_translate_shift (n j : Nat) (v : Pos) (k : JFreeHelpers.Kind) :
    placed (emittedIds n j) v k=translate v (TileEmbedding.shift (atomTileOffset n j) (body k)) := by
  simp only [placed,translate,TileEmbedding.shift,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  simp only [placeCell,translateCell,TileEmbedding.shiftCell,emittedIds,atomTileOffset,Nat.add_assoc]

theorem placed_free_face {n s j : Nat} {F A : Assembly}
    (hj : j<levelCount n) (hF : F∈freeInventory) (v : Pos)
    (hp : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n j) F)))
    {a : Cell} (ha : a∈A) (d : Dir) {g : Nat}
    (he : (fullCompilerSystem n s).edge a.tile d=levelGlue (j+1) g) :
    ∃ a₀∈F,a=translateCell v (TileEmbedding.shiftCell (atomTileOffset n j) a₀) ∧
      freeSystem.edge a₀.tile d=g := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
  obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp hb
  refine ⟨a₀,ha₀,rfl,?_⟩
  apply levelGlue_injective (by omega : 1≤j+1)
  simpa only [translateCell_tile,TileEmbedding.shiftCell_tile,
    fullCompilerSystem_atom_shift_edge hj (inventory_tile_valid hF ha₀)] using he

/-- Any positive current A/J contact of a whole free component makes its
entire cut subthreshold. Every occupied helper cell remains in the cut. -/
theorem current_large_contact_subthreshold {n s j : Nat} {p : ColumnPlan.Plan}
    {H A F : Assembly} (state : ActiveChart n s j p H)
    (hEnvelope : RawEnvelopeOf state) (hj : j<levelCount n) (htau : 16*n≤2*s)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hF : F∈freeInventory) (v : Pos)
    (hperm : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n j) F)))
    (hdis : disjointB H A=true) {a b : Cell} (ha : a∈A) (hb : b∈H) (d : Dir)
    {g : Nat} (hg : g∈([21,182,183] : List Nat))
    (he : (fullCompilerSystem n s).edge a.tile d=levelGlue (j+1) g)
    (hpos : 0<contact (fullCompilerSystem n s) a b d) :
    cut (fullCompilerSystem n s) A H<(fullCompilerSystem n s).tau := by
  have hface := (of_decide_eq_true (positive_contact_facing hpos)).1
  have hhost := hface.symm.trans he
  have hrev : 0<contact (fullCompilerSystem n s) b a d.opposite := by
    rw [←contact_reverse]
    exact hpos
  obtain ⟨a₀,ha₀,haeq,hlocal⟩ := placed_free_face hj hF v hperm ha d he
  have hJorA : g=21 ∨ g=182 ∨ g=183 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hg
  rcases hJorA with rfl | hJ
  · have hsingle := inventory_A_singleton hF ha₀ d hlocal
    have hA : A=[a] := by
      rw [hsingle] at hperm
      have hh : A.Perm [a] := by
        simpa only [TileEmbedding.shift,translate,List.map_cons,List.map_nil,←haeq] using hperm
      exact hh.eq_singleton
    obtain ⟨kind,htile,hdir⟩ := literal_anchor_kind (inventory_tile_valid hF ha₀) d hlocal
    have ht : a.tile=AAnchorSingleton.tileId kind+atomTileOffset n j := by
      rw [haeq]
      simp only [translateCell_tile,TileEmbedding.shiftCell_tile,htile]
    rw [hA] at hdis ⊢
    rw [hdir] at hpos
    rw [cut_comm]
    cases state with
    | raw r =>
        exact raw_bare_A_subthreshold r hj htau hSat hEnvelope kind a ht hdis hb hpos
    | column role stage c =>
        exact column_bare_A_subthreshold c hj htau hSat hOwn kind a ht hdis hb hpos
    | joined f P join =>
        have hc : ConsumedInterface n s j H := ⟨p,f,P,join⟩
        have hz := hc.contact_zero hj hdis hb (by simp : a∈[a]) d.opposite
          (by decide : frozenExceptional 21=true) hhost
        omega
  · have hcarries : carriesJoinB F=true :=
      (carriesJoinB_spec F (fun _ hc => inventory_tile_valid hF hc)).mpr ⟨a₀,ha₀,d,by omega⟩
    obtain ⟨kind,hkind⟩ := inventory_join_classification F hF hcarries
    have hPlaced : A.Perm (placed (emittedIds n j) v kind) := by
      rw [placed_eq_translate_shift,←hkind]
      exact hperm
    have haPlaced := hPlaced.mem_iff.mp ha
    cases state with
    | raw r => exact False.elim (raw_no_J_face r hj hb d.opposite hJ hhost)
    | column role stage c =>
        have hh := column_J_contact_subthreshold c hj htau kind v hb haPlaced d hJ he hpos
        rw [cut_perm_left (fullCompilerSystem n s) hPlaced H,cut_comm]
        exact hh
    | joined f P join =>
        have hc : ConsumedInterface n s j H := ⟨p,f,P,join⟩
        have hex : frozenExceptional g=true := by rcases hJ with rfl | rfl <;> decide
        have hz := hc.contact_zero hj hdis hb ha d.opposite hex hhost
        omega

/-- Every positive exceptional contact must use the highest active
namespace. Strict lower contacts are blocked by the actual retained joined
child interfaces; higher contacts contradict the actual host tile bound. -/
theorem positive_exceptional_highest {n s j k g : Nat} {H A : Assembly}
    (forest : OccurrenceForest n s H (j+1)) (consumed : ConsumedDescendants forest)
    (hj : j<levelCount n) (hk : k<levelCount n)
    (hPalette : ∀b∈H,b.tile<nativeTileLimit n (j+1))
    (hWF : wellFormedB (fullCompilerSystem n s) H=true) (hdis : disjointB H A=true)
    {a b : Cell} (ha : a∈A) (hb : b∈H) (d : Dir) (hg : frozenExceptional g=true)
    (he : (fullCompilerSystem n s).edge a.tile d=levelGlue (k+1) g)
    (hpos : 0<contact (fullCompilerSystem n s) a b d) : k=j := by
  have hface := (of_decide_eq_true (positive_contact_facing hpos)).1
  have hhost := hface.symm.trans he
  have hbt := ((wellFormedB_iff _ _).mp hWF).2.1 b hb
  have hinterval := (exceptional_face_tile_interval hk hbt hg d.opposite hhost).1
  have hupper := hPalette b hb
  have hkj : k≤j := by simp only [nativeTileLimit] at hinterval hupper; omega
  by_cases heq : k=j
  · exact heq
  · have hz := lower_exceptional_contact_zero forest consumed hj (by omega)
      hWF hdis hb ha d.opposite hg hhost
    have hrev : 0<contact (fullCompilerSystem n s) b a d.opposite := by
      rw [←contact_reverse]
      exact hpos
    omega

/-- A legal full free/host cut has no A or J contribution, at any emitted
helper level and any actual translation/permutation. This discharges the
large-exception premise in the finite small-residual budget theorem. -/
theorem legal_helper_no_large_contacts {n s j k : Nat} {p : ColumnPlan.Plan}
    {H A F : Assembly} (state : ActiveChart n s j p H)
    (hEnvelope : RawEnvelopeOf state)
    (forest : OccurrenceForest n s H (j+1)) (consumed : ConsumedDescendants forest)
    (hj : j<levelCount n) (hk : k<levelCount n) (htau : 16*n≤2*s)
    (hPalette : ∀b∈H,b.tile<nativeTileLimit n (j+1))
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hF : F∈freeInventory) (v : Pos)
    (hperm : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n k) F)))
    (hdis : disjointB H A=true)
    (hcut : (fullCompilerSystem n s).tau≤cut (fullCompilerSystem n s) A H) :
    ∀a∈A,∀b∈H,∀d,∀g∈([21,182,183] : List Nat),
      (fullCompilerSystem n s).edge a.tile d=levelGlue (k+1) g →
        contact (fullCompilerSystem n s) a b d=0 := by
  intro a ha b hb d g hg he
  apply Nat.eq_zero_of_not_pos
  intro hp
  have hex : frozenExceptional g=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  have hlevel := positive_exceptional_highest forest consumed hj hk hPalette state.wellFormed
    hdis ha hb d hex he hp
  subst k
  have hlt := current_large_contact_subthreshold state hEnvelope hj htau hSat hOwn
    hF v hperm hdis ha hb d hg he hp
  omega

end LogstarSquare.ActiveHelperExceptions

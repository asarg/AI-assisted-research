import LogstarSquare.HostedJMerge

/-!
# Actual translated J-helper exclusions

Every J face of any of the nine complete free components is its one
listed anchor face. A real match to an arbitrary translated column forces
the opposite column role and its exact seam. The whole helper/host cut is
then below temperature, including every private and ordinary face.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LogstarSquare.ActiveJoinGeometry
open Generated Ports RawContext Compiler PrivateAtoms ReaderAttachment
open JFreeHelpers ColumnJoinGeometry HostedJoinCut ActiveCharts HostedJMerge

private theorem helper_J_faces_checked (k : JFreeHelpers.Kind) :
    (body k).all (fun c => directions.all (fun d => decide
      ((freeSystem.edge c.tile d=182 ∨ freeSystem.edge c.tile d=183) →
        c=anchor k ∧ d=outward (side k))))=true := by
  cases k <;> decide +kernel

theorem helper_J_face (k : JFreeHelpers.Kind) {c : Cell} (hc : c∈body k) (d : Dir)
    (he : freeSystem.edge c.tile d=182 ∨ freeSystem.edge c.tile d=183) :
    c=anchor k ∧ d=outward (side k) := by
  have h := List.all_eq_true.mp (helper_J_faces_checked k) c hc
  exact (of_decide_eq_true (List.all_eq_true.mp h d (Dir.mem_directions d))) he

theorem placed_J_face {n s j g : Nat} (hj : j<levelCount n)
    (k : JFreeHelpers.Kind) (v : Pos) {c : Cell}
    (hc : c∈placed (emittedIds n j) v k) (d : Dir) (hg : g=182 ∨ g=183)
    (he : (fullCompilerSystem n s).edge c.tile d=levelGlue (j+1) g) :
    c=placeCell (emittedIds n j) v (anchor k) ∧ d=outward (side k) := by
  obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
  have he' : freeSystem.edge c₀.tile d=g := by
    apply levelGlue_injective (by omega : 1≤j+1)
    simpa only [placeCell,(compiler_realizes (s := s) hj).2 _ (helper_shape k _ hc₀).1 _] using he
  obtain ⟨rfl,hd⟩ := helper_J_face k hc₀ d (by omega)
  exact ⟨rfl,hd⟩

theorem column_J_helper_separated {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} {role : SeedRole} {stage : Nat}
    (c : ColumnChart n s j p role stage H) (hj : j<levelCount n)
    (k : JFreeHelpers.Kind) (v : Pos)
    (hSupply : Supplies (fullCompilerSystem n s) H
      (supportPort (fullCompilerSystem n s)
        (placeCell (emittedIds n j) v (anchor k)) (outward (side k)))) :
    SeparatedHost k v H := by
  obtain ⟨a,ha,hpos,hglue⟩ := hSupply
  have hJ : joinGlue k=182 ∨ joinGlue k=183 := by cases k <;> simp [joinGlue]
  have he : (fullCompilerSystem n s).edge a.tile (outward (side k)).opposite=
      levelGlue (j+1) (joinGlue k) := by
    change (fullCompilerSystem n s).edge a.tile (outward (side k)).opposite=
      (fullCompilerSystem n s).edge (emittedIds n j (anchor k).tile) (outward (side k)) at hglue
    rw [(compiler_realizes hj).2 _ (helper_shape k _ (anchor_mem k)).1 _,anchor_face] at hglue
    exact hglue
  have hdir := column_J_direction c hj ha _ hJ he
  have hrole : role=oppositeColumn k := by
    cases hs : side k <;> cases role <;>
      simp only [hs,outward,Dir.opposite,faceDir,reduceCtorEq] at hdir <;>
      simp only [oppositeColumn,hs]
  have ha' := ha
  rw [c.view.placed] at ha
  obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp ha
  have hSupply₀ : Supplies (fullCompilerSystem n s) c.view.localCells
      (supportPort (fullCompilerSystem n s)
        (placeCell (emittedIds n j) (v.sub c.view.origin) (anchor k)) (outward (side k))) := by
    refine ⟨a₀,ha₀,?_,hglue⟩
    have hx := congrArg Pos.x hpos
    have hy := congrArg Pos.y hpos
    change (translateCell c.view.origin a₀).pos=
      ((anchor k).pos.add v).add (outward (side k)).step at hpos
    have haPos : a₀.pos=⟨a₀.pos.x,a₀.pos.y⟩ := by cases a₀.pos; rfl
    change a₀.pos=((anchor k).pos.add (v.sub c.view.origin)).add (outward (side k)).step
    rw [haPos]
    simp only [supportPort,placeCell,translateCell_pos,Pos.add_x,Pos.add_y] at hx hy
    cases hs : side k <;>
      simp only [hs,outward,Dir.step,Pos.add,Pos.sub,Pos.mk.injEq] at hx hy ⊢ <;> omega
  have hChart : ColumnEnvelopes.ColumnLocated p c.view.layout (oppositeColumn k) c.view.localCells := by
    simpa only [←hrole] using c.column_located
  have hsep := column_J_supply_separated hj c.width c.view.wellFormed c.normalizers
    k (v.sub c.view.origin) hChart hSupply₀
  intro b hb
  rw [c.view.placed] at hb
  obtain ⟨b₀,hb₀,rfl⟩ := List.mem_map.mp hb
  have hh := hsep b₀ hb₀
  cases hs : side k <;>
    simp only [hs,Beyond,Pos.sub_x,translateCell_pos,Pos.add_x] at hh ⊢ <;> omega

theorem column_J_helper_subthreshold {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} {role : SeedRole} {stage : Nat}
    (c : ColumnChart n s j p role stage H) (hj : j<levelCount n) (htau : 16*n≤2*s)
    (k : JFreeHelpers.Kind) (v : Pos)
    (hSupply : Supplies (fullCompilerSystem n s) H
      (supportPort (fullCompilerSystem n s)
        (placeCell (emittedIds n j) v (anchor k)) (outward (side k)))) :
    cut (fullCompilerSystem n s) H (placed (emittedIds n j) v k)<(fullCompilerSystem n s).tau := by
  rw [cut_comm]
  apply fullCompiler_separated_J_helper_subthreshold hj htau k v H
  · rw [c.view.placed]
    exact wellFormedB_translate c.view.wellFormed _
  · exact column_J_helper_separated c hj k v hSupply

/-- The positive contact may name any actual cell and direction. The finite
literal face classification recovers the unique helper anchor automatically. -/
theorem column_J_contact_subthreshold {n s j g : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} {role : SeedRole} {stage : Nat}
    (c : ColumnChart n s j p role stage H) (hj : j<levelCount n) (htau : 16*n≤2*s)
    (k : JFreeHelpers.Kind) (v : Pos) {a b : Cell} (ha : a∈H)
    (hb : b∈placed (emittedIds n j) v k) (d : Dir) (hg : g=182 ∨ g=183)
    (he : (fullCompilerSystem n s).edge b.tile d=levelGlue (j+1) g)
    (hp : 0<contact (fullCompilerSystem n s) b a d) :
    cut (fullCompilerSystem n s) H (placed (emittedIds n j) v k)<(fullCompilerSystem n s).tau := by
  obtain ⟨rfl,rfl⟩ := placed_J_face hj k v hb d hg he
  apply column_J_helper_subthreshold c hj htau k v
  exact ⟨a,ha,contact_pos_adjacent hp,(of_decide_eq_true (positive_contact_facing hp)).1.symm⟩

end LogstarSquare.ActiveJoinGeometry

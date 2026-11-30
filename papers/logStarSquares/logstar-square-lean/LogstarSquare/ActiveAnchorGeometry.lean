import LogstarSquare.NormalizerHeaderAncestry
import LogstarSquare.ActiveChart
import LogstarSquare.CompleteWordFromAnchor
import LogstarSquare.RawSeedPromotion

/-!
# Bare A helpers at actual active charts

The full singleton cut is bounded using its actual residual neighbor sites.
Normalizers are allowed in a column chart: a normalizer entering the two
leftmost sites has actual final-row ancestry and therefore cannot coexist
with a live A frontier. Arbitrary translations and incomplete right-side
apparatus are retained throughout.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace LogstarSquare.ActiveAnchorGeometry
open Generated Ports RawContext Compiler PrivateAtoms ReaderAttachment
open FunctionalFrontier ActiveInterfaceSeparation ColumnEnvelopes ActiveCharts
open NormalizerJoinAncestry CompleteWordFromAnchor RawSeedPromotion
open PartialWordTemplates

theorem literal_anchor_kind {t : Nat} (ht : t<1549) (d : Dir)
    (he : freeSystem.edge t d=21) :
    ∃ k : AAnchorSingleton.Kind,t=AAnchorSingleton.tileId k ∧ d=AAnchorSingleton.anchorDir k := by
  have h := (AAnchorSingleton.literal_anchor_faces_exact t ht d).mp he
  simp only [AAnchorSingleton.literalAnchorPorts,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨.southBasic,h⟩
  · exact ⟨.southCap,h⟩
  · exact ⟨.northMainF,h⟩
  · exact ⟨.northAuxF,h⟩
  · exact ⟨.northBridgeF,h⟩
  · exact ⟨.northMainR,h⟩
  · exact ⟨.northAuxR,h⟩
  · exact ⟨.northBridgeR,h⟩

theorem full_anchor_kind {n s j t : Nat} (hj : j<levelCount n)
    (ht : t<(fullCompilerSystem n s).tiles.size) (d : Dir)
    (he : (fullCompilerSystem n s).edge t d=levelGlue (j+1) 21) :
    ∃ k : AAnchorSingleton.Kind,t=AAnchorSingleton.tileId k+atomTileOffset n j ∧
      d=AAnchorSingleton.anchorDir k := by
  obtain ⟨u,hu,htu,heq⟩ := full_local_label_producer hj ht d
    (by decide) (by decide) (Or.inl (by decide)) he
  obtain ⟨k,hk,hd⟩ := literal_anchor_kind hu d heq
  exact ⟨k,by simpa only [hk] using htu,hd⟩

theorem column_nonfinal_left_ceiling {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} {d : SeedRole} {stage : Nat}
    (c : ColumnChart n s j p d stage H) (hj : j<levelCount n)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hstage : stage<p.q+p.r+2) :
    AAnchorSingleton.LeftWindowCeiling H (p.columnX d+c.view.origin.x)
      (frontierY p stage+c.view.origin.y) := by
  have hWF : wellFormedB (fullCompilerSystem n s) H=true := by
    rw [c.view.placed]
    exact wellFormedB_translate c.view.wellFormed _
  intro a ha hx
  have ha' := ha
  rw [c.view.placed] at ha
  obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp ha
  have hx₀ : a₀.pos.x=p.columnX d ∨ a₀.pos.x=p.columnX d+1 := by
    simp only [translateCell_pos,Pos.add_x] at hx
    omega
  rcases c.view.chart a₀ ha₀ with ⟨row,hrow,hsite⟩ | ⟨k,ht,hside,hocc⟩
  · have hceil := rowSite_left_ceiling hsite hx₀
    have hm := ColumnPlan.bottom_mono p (show row+1≤stage+1 by omega)
    have hm' : (p.bottom (row+1) : Int)≤p.bottom (stage+1) := by exact_mod_cast hm
    simp only [translateCell_pos,Pos.add_y]
    unfold frontierY at hceil ⊢
    omega
  · have hfinal : ∃ role,FinalCoatingPresent n j role H := by
      rcases normalizer_in_left_window c.width hside hocc hx₀ with ⟨_,hk⟩ | ⟨_,hk⟩
      · exact ⟨.forward,f_header_forces_final hj hWF hSat hOwn ha' k hk ht⟩
      · exact ⟨.reverse,r_header_forces_final hj hWF hSat hOwn ha' k hk ht⟩
    obtain ⟨role,b,hb,hbt⟩ := hfinal
    rw [c.view.placed] at hb
    obtain ⟨b₀,hb₀,rfl⟩ := List.mem_map.mp hb
    have hh := final_coating_forces_stage c.view.chart c.view.northLocated role ⟨b₀,hb₀,hbt⟩
    omega

theorem bare_A_face {n s j : Nat} (hj : j<levelCount n)
    (k : AAnchorSingleton.Kind) {b : Cell}
    (ht : b.tile=AAnchorSingleton.tileId k+atomTileOffset n j) :
    (fullCompilerSystem n s).edge b.tile (AAnchorSingleton.anchorDir k)=levelGlue (j+1) 21 := by
  rw [ht,fullCompilerSystem_atom_shift_edge hj (AAnchorSingleton.tileId_valid k),
    AAnchorSingleton.literal_anchor]

/-- A bare A helper cannot use A plus an ordinary reader to attach above a
live column, even when arbitrary partial own-side normalizers are present. -/
theorem column_bare_A_subthreshold {n s j : Nat} {p : ColumnPlan.Plan}
    {H : Assembly} {d : SeedRole} {stage : Nat}
    (c : ColumnChart n s j p d stage H) (hj : j<levelCount n) (htau : 16*n≤2*s)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (k : AAnchorSingleton.Kind) (b : Cell)
    (ht : b.tile=AAnchorSingleton.tileId k+atomTileOffset n j)
    (hdis : disjointB H [b]=true) {a : Cell} (ha : a∈H)
    (hpos : 0<contact (fullCompilerSystem n s) b a (AAnchorSingleton.anchorDir k)) :
    cut (fullCompilerSystem n s) H [b]<(fullCompilerSystem n s).tau := by
  have hbe := bare_A_face (s := s) hj k ht
  have hf := (of_decide_eq_true (positive_contact_facing hpos)).1
  have hae := hf.symm.trans hbe
  have hp : 0<contact (fullCompilerSystem n s) a b (AAnchorSingleton.anchorDir k).opposite := by
    rw [←contact_reverse]
    exact hpos
  have hb : b∈[b] := by simp
  have hactive := c.view.positive_functional hj hdis ha hb _ (by decide : functionalB 21=true) hae hp
  have hk : AAnchorSingleton.anchorDir k=.south := by
    cases k <;> simp_all only [AAnchorSingleton.anchorDir,Dir.opposite,reduceCtorEq]
  have hAN : (fullCompilerSystem n s).edge a.tile .north=levelGlue (j+1) 21 := by
    simpa only [hk,Dir.opposite] using hae
  have hpN : 0<contact (fullCompilerSystem n s) a b .north := by
    simpa only [hk,Dir.opposite] using hp
  obtain ⟨g,hg,_,hctx,hup,hpa⟩ := column_A_gate c.view hj hdis ha hb hAN hpN
  have hpa' : a.pos=(activePos p d stage 0).add c.view.origin := by
    rw [hpa,hup,northPos_placed,north_active_pos]
  have hpb : b.pos=⟨p.columnX d+c.view.origin.x,frontierY p stage+c.view.origin.y+1⟩ := by
    rw [contact_pos_adjacent hpN,hpa']
    simp [activePos,Pos.add,Dir.step]
  have hempty := AAnchorSingleton.residual_empty_above H _ _ b k hk hpb
    (column_nonfinal_left_ceiling c hj hSat hOwn hactive.2.1)
  have hWF : wellFormedB (fullCompilerSystem n s) H=true := by
    rw [c.view.placed]
    exact wellFormedB_translate c.view.wellFormed _
  exact AAnchorSingleton.fullCompiler_bare_A_subthreshold hj htau H b k hWF
    ((compilerReaderSaturated_mask_iff hWF).mp hSat) hdis
    (by simpa only [atomTileOffset,Nat.add_assoc] using ht) hempty

theorem raw_floor {p : RawContext.Parameters} {raw : Raw} {H : Assembly}
    (hEnvelope : ∀ a∈H,RawEnvelope p raw a.pos) :
    AAnchorSingleton.LeftWindowFloor H raw.origin.x raw.origin.y := by
  intro a ha _
  rcases hEnvelope a ha with h | h <;> omega

/-- A bare north-A singleton meeting an offered raw lies below the raw's
actual occupied floor, so both remaining reader sites are empty. -/
theorem raw_bare_A_subthreshold {n s j : Nat} {p : RawContext.Parameters} {H : Assembly}
    (r : RawInterfaceView n s j p H) (hj : j<levelCount n) (htau : 16*n≤2*s)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hEnvelope : ∀ a∈H,RawEnvelope p r.raw a.pos)
    (k : AAnchorSingleton.Kind) (b : Cell)
    (ht : b.tile=AAnchorSingleton.tileId k+atomTileOffset n j)
    (hdis : disjointB H [b]=true) {a : Cell} (ha : a∈H)
    (hpos : 0<contact (fullCompilerSystem n s) b a (AAnchorSingleton.anchorDir k)) :
    cut (fullCompilerSystem n s) H [b]<(fullCompilerSystem n s).tau := by
  have hbe := bare_A_face (s := s) hj k ht
  have hf := (of_decide_eq_true (positive_contact_facing hpos)).1
  have hae := hf.symm.trans hbe
  have hdir := (prepared_functional_position hj r.wellFormed r.types r.southLocated ha _
    (by decide : functionalB 21=true) hae).1
  have hk : AAnchorSingleton.anchorDir k=.north := by
    cases k <;> simp_all only [AAnchorSingleton.anchorDir,Dir.opposite,reduceCtorEq]
  have hAS : (fullCompilerSystem n s).edge a.tile .south=levelGlue (j+1) 21 := by
    simpa only [hk,Dir.opposite] using hae
  obtain ⟨_,_,_,_,hpa,_⟩ := raw_A_gate r hj ha hAS
  have hbp : b.pos=⟨r.raw.origin.x,r.raw.origin.y-1⟩ := by
    have hp := contact_pos_adjacent hpos
    have hx := congrArg Pos.x hp
    have hy := congrArg Pos.y hp
    simp only [hpa,hk,southPos,Dir.step,Pos.add_x,Pos.add_y,Int.add_zero] at hx hy
    have hbpos : b.pos=⟨b.pos.x,b.pos.y⟩ := by cases b.pos; rfl
    rw [hbpos]
    simp only [Pos.mk.injEq]
    constructor <;> omega
  exact AAnchorSingleton.fullCompiler_bare_A_subthreshold hj htau H b k r.wellFormed
    ((compilerReaderSaturated_mask_iff r.wellFormed).mp hSat) hdis
    (by simpa only [atomTileOffset,Nat.add_assoc] using ht)
    (AAnchorSingleton.residual_empty_below H _ _ b k hk hbp (raw_floor hEnvelope))

end LogstarSquare.ActiveAnchorGeometry

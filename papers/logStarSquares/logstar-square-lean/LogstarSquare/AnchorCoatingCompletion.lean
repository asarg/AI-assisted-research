import LogstarSquare.CoatingRowCompletion
import LogstarSquare.AAnchorSingleton

/-!
# An actual A face certifies a complete physical coating word

The A-bearing tile is identified in the full compiler palette. Its physical
reader ancestors, concrete coating locations and scheduled context then
force every word position. The statement is uniform in the native profile;
the literal word/profile conversion is supplied separately.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LogstarSquare.AnchorCoatingCompletion
open Generated Ports RawContext Compiler PrivateAtoms ReaderAttachment CoatingRowCompletion

def NorthComplete (n j : Nat) (p : RawContext.Parameters) (raw : Raw)
    (ctx : Context) (upper : Bool) (profile : Raw → Int → Nat) (H : Assembly) : Prop :=
  ∀ k : Nat, (k : Int)<p.width → ∃ b ∈ H, ∃ g ∈ northGates,
    b.tile=g.tile+atomTileOffset n j ∧ g.context=ctx ∧ g.upper=upper ∧
      b.pos=northPos p raw upper k ∧ profile raw k=g.hostGlue

def SouthComplete (n j : Nat) (p : RawContext.Parameters) (raw : Raw)
    (mode : SouthMode) (profile : Raw → Int → Nat) (H : Assembly) : Prop :=
  (∀ k : Nat, (k : Int)<p.width-2 → ∃ b ∈ H, ∃ g ∈ southGates,
    b.tile=g.tile+atomTileOffset n j ∧ g.mode=mode ∧ b.pos=southPos raw k ∧
      profile raw k=g.substrate) ∧
  (⟨southPos raw (p.width-2),raw.role.hookFirst+atomTileOffset n j⟩ : Cell) ∈ H ∧
  (⟨southPos raw (p.width-1),raw.role.hookFoot+atomTileOffset n j⟩ : Cell) ∈ H

theorem literal_north_A_gate {t : Nat} (ht : t<1549) (he : freeSystem.edge t .north=21) :
    ∃ g ∈ northGates, t=g.tile ∧ g.endpoint=true ∧
      g.context≠.finalF ∧ g.context≠.finalR := by
  have hf := (AAnchorSingleton.literal_anchor_faces_exact t ht .north).mp he
  simp [AAnchorSingleton.literalAnchorPorts] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨northGate1403,by decide +kernel,rfl,rfl,by decide,by decide⟩
  · exact ⟨northGate1409,by decide +kernel,rfl,rfl,by decide,by decide⟩
  · exact ⟨northGate1418,by decide +kernel,rfl,rfl,by decide,by decide⟩
  · exact ⟨northGate1433,by decide +kernel,rfl,rfl,by decide,by decide⟩
  · exact ⟨northGate1439,by decide +kernel,rfl,rfl,by decide,by decide⟩
  · exact ⟨northGate1448,by decide +kernel,rfl,rfl,by decide,by decide⟩

theorem literal_south_A_gate {t : Nat} (ht : t<1549) (he : freeSystem.edge t .south=21) :
    ∃ g ∈ southGates, t=g.tile ∧ g.endpoint=true ∧ (g.mode=.basic ∨ g.mode=.cap) := by
  have hf := (AAnchorSingleton.literal_anchor_faces_exact t ht .south).mp he
  simp [AAnchorSingleton.literalAnchorPorts] at hf
  rcases hf with rfl | rfl
  · exact ⟨southGate1388,by decide +kernel,rfl,rfl,Or.inl rfl⟩
  · exact ⟨southGate1393,by decide +kernel,rfl,rfl,Or.inr rfl⟩

theorem fullCompiler_north_A_gate {n s j t : Nat} (hj : j<levelCount n)
    (ht : t<(fullCompilerSystem n s).tiles.size)
    (he : (fullCompilerSystem n s).edge t .north=levelGlue (j+1) 21) :
    ∃ g ∈ northGates, t=g.tile+atomTileOffset n j ∧ g.endpoint=true ∧
      g.context≠.finalF ∧ g.context≠.finalR := by
  obtain ⟨u,hu,htu,heq⟩ := full_local_label_producer hj ht .north
    (by decide) (by decide) (Or.inl (by decide)) he
  obtain ⟨g,hg,hu',hend,hf,hr⟩ := literal_north_A_gate hu heq
  exact ⟨g,hg,by simpa only [hu'] using htu,hend,hf,hr⟩

theorem fullCompiler_south_A_gate {n s j t : Nat} (hj : j<levelCount n)
    (ht : t<(fullCompilerSystem n s).tiles.size)
    (he : (fullCompilerSystem n s).edge t .south=levelGlue (j+1) 21) :
    ∃ g ∈ southGates, t=g.tile+atomTileOffset n j ∧ g.endpoint=true ∧
      (g.mode=.basic ∨ g.mode=.cap) := by
  obtain ⟨u,hu,htu,heq⟩ := full_local_label_producer hj ht .south
    (by decide) (by decide) (Or.inl (by decide)) he
  obtain ⟨g,hg,hu',hend,hm⟩ := literal_south_A_gate hu heq
  exact ⟨g,hg,by simpa only [hu'] using htu,hend,hm⟩

/-- Any actual north A belongs to a nonfinal scheduled row and forces its
entire physical north word. All root/bridge/auxiliary modes are included. -/
theorem fullCompiler_north_A_complete (p : ColumnPlan.Plan) {n s j : Nat}
    {profile : Raw → Int → Nat} {H : Assembly}
    (hj : j<levelCount n) (hx : 2≤p.x)
    (hH : wellFormedB (fullCompilerSystem n s) H=true)
    (hStop : StopProjection p.parameters p.raws n j H)
    (hWires : WiresLocalized p.parameters p.raws n j H)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSurface : NorthSurfaceProjection p.parameters p.raws profile n s j H)
    {a : Cell} (ha : a ∈ H)
    (hA : (fullCompilerSystem n s).edge a.tile .north=levelGlue (j+1) 21) :
    ∃ d i upper, i<p.q+p.r+2 ∧
      a.pos=northPos p.parameters (p.raw d i) upper 0 ∧
      NorthComplete n j p.parameters (p.raw d i) (p.context d i) upper profile H := by
  have ht := ((wellFormedB_iff _ _).mp hH).2.1 a ha
  obtain ⟨g,hg,ht',hend,hf,hr⟩ := fullCompiler_north_A_gate hj ht hA
  obtain ⟨d,i,hi,hctx,k,hk,hkw,hpos,_,hendpoint⟩ :=
    ColumnPlan.existing_north_coatings_planned p hj hx hH hStop hWires hSat hOwn hSurface a ha g hg ht'
  have hk0 : k=0 := hendpoint.mp hend
  subst k
  have hraw : p.raw d i ∈ p.raws := (ColumnPlan.mem_raws p _).mpr ⟨d,i,hi,rfl⟩
  have hfinal : i<p.q+p.r+2 := by
    have hi' : i<p.q+p.r+3 := hi
    by_cases heq : i=p.q+p.r+2
    · rw [heq,ColumnPlan.final_context] at hctx
      cases d
      · exact False.elim (hf hctx)
      · exact False.elim (hr hctx)
    · omega
  refine ⟨d,i,g.upper,hfinal,hpos,?_⟩
  have hLoc := existing_north_coatings_localized hj hH hWires hOwn hSat hSurface
    (ColumnPlan.plan_wide_rows_disjoint p)
  have hComplete := north_complete_with_profile hj hH hWires hSat hOwn
    (ColumnPlan.plan_wide_rows_disjoint p) hLoc hraw ha g hg ht' hpos
  simpa only [NorthComplete,hctx] using hComplete

/-- A physically present offered A similarly forces the entire south word,
including the final private-hook foot. Seed raws cannot supply this A. -/
theorem fullCompiler_south_A_complete {n s j : Nat} {p : RawContext.Parameters}
    {raws : List Raw} {profile : Raw → Int → Nat} {H : Assembly}
    (hj : j<levelCount n) (hH : wellFormedB (fullCompilerSystem n s) H=true)
    (hStop : StopProjection p raws n j H)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSurface : SouthSurfaceProjection p raws profile n s j H)
    (hSep : RawWideRowsDisjoint p raws) (hRows : RawRowsDisjoint p raws)
    {a : Cell} (ha : a ∈ H)
    (hA : (fullCompilerSystem n s).edge a.tile .south=levelGlue (j+1) 21) :
    ∃ raw ∈ raws, (raw.role=.basic ∨ raw.role=.cap) ∧ a.pos=southPos raw 0 ∧
      SouthComplete n j p raw (southMode raw.role) profile H := by
  have ht := ((wellFormedB_iff _ _).mp hH).2.1 a ha
  obtain ⟨g,hg,ht',hend,hm⟩ := fullCompiler_south_A_gate hj ht hA
  have hLoc := existing_south_coatings_localized hj hH hStop hOwn hSat hSurface hRows
  obtain ⟨raw,hraw,hmode,k,hk,hkw,hpos,_,hendpoint⟩ := hLoc a ha g hg ht'
  have hk0 : k=0 := hendpoint.mp hend
  subst k
  have hrole : raw.role=.basic ∨ raw.role=.cap := by
    rw [←hmode] at hm
    cases hrr : raw.role <;> simp [hrr,southMode] at hm ⊢
  refine ⟨raw,hraw,hrole,hpos,?_⟩
  have hComplete := south_complete_with_hook hj hH hStop hSat hOwn hSep hLoc hraw ha g hg ht' hpos
  simpa only [SouthComplete,hmode] using hComplete

end LogstarSquare.AnchorCoatingCompletion

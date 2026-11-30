import LogstarSquare.SparseCoatingGeometry

/-!
# Coating geometry uses only actual matching substrate faces

These interfaces are weaker than full sparse face typing: they apply only
to an actual supplier with the reader's actual literal glue. In particular,
unrelated preparation cells need not first be excluded from the source
rectangle in order to locate the coating cells.
-/

namespace LogstarSquare.RawContext
open Generated Ports PrivateAtoms Compiler ReaderAttachment PhysicalAncestry

def SouthReaderProfile (p : Parameters) (raws : List Raw) (profile : Raw→Int→Nat)
    (n s j : Nat) (H : Assembly) : Prop :=
  ∀ raw∈raws,∀ k:Int,0≤k→k<p.width-2→∀ a∈H,a.pos=southSurfacePos raw k→
    ∀ g∈southGates,(fullCompilerSystem n s).edge a.tile .south=levelGlue (j+1) g.substrate→
      (fullCompilerSystem n s).edge a.tile .south=levelGlue (j+1) (profile raw k)

def NorthReaderProfile (p : Parameters) (raws : List Raw) (profile : Raw→Int→Nat)
    (n s j : Nat) (H : Assembly) : Prop :=
  ∀ raw∈raws,∀ k:Int,0≤k→k<p.width→∀ a∈H,a.pos=northSurfacePos p raw k→
    ∀ g∈northGates,g.upper=false→
      (fullCompilerSystem n s).edge a.tile .north=levelGlue (j+1) g.substrate→
      (fullCompilerSystem n s).edge a.tile .north=levelGlue (j+1) (profile raw k)

theorem SouthSparseProfile.reader_profile {p : Parameters} {raws : List Raw}
    {profile : Raw→Int→Nat} {n s j : Nat} {H : Assembly}
    (h : SouthSparseProfile p raws profile n s j H) : SouthReaderProfile p raws profile n s j H :=
  fun raw hr k hk hkw a ha hp _ _ _ => h raw hr k hk hkw a ha hp

theorem NorthSparseProfile.reader_profile {p : Parameters} {raws : List Raw}
    {profile : Raw→Int→Nat} {n s j : Nat} {H : Assembly}
    (h : NorthSparseProfile p raws profile n s j H) : NorthReaderProfile p raws profile n s j H :=
  fun raw hr k hk hkw a ha hp _ _ _ _ => h raw hr k hk hkw a ha hp

private theorem south_from_east {raw : Raw} {q : Pos} {k : Int}
    (he : q.add Dir.east.step = southPos raw k) : q = southPos raw (k - 1) := by
  cases q
  cases raw with
  | mk origin role =>
    cases origin
    simp only [southPos, Dir.step, Pos.add, Pos.mk.injEq] at he ⊢
    omega

private theorem south_north (raw : Raw) (k : Int) :
    (southPos raw k).add Dir.north.step = southSurfacePos raw k := by
  cases raw with
  | mk origin role =>
    cases origin
    simp only [southPos, southSurfacePos, Dir.step, Pos.add, Pos.mk.injEq]
    omega

theorem south_gate_localization_readers {n s j : Nat} {p : Parameters} {raws : List Raw}
    {profile : Raw → Int → Nat} {H : Assembly} (hj : j < levelCount n)
    (hH : wellFormedB (fullCompilerSystem n s) H = true)
    (hStop : StopProjection p raws n j H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSurface : SouthReaderProfile p raws profile n s j H)
    (hEndpoints : SouthEndpointProfile p raws profile) (g : SouthGate) (hg : g ∈ southGates) (q : Pos)
    (hPrev : ∀ b ∈ H, ∀ g' ∈ southGates,
      b.tile = g'.tile + atomTileOffset n j → q.x < b.pos.x →
        SouthLocation p raws profile g' b.pos)
    (hEast : Supplies (fullCompilerSystem n s) H
      ⟨q.add Dir.east.step, .west, levelGlue (j + 1) g.mode.rowGlue⟩)
    (hNorth : Supplies (fullCompilerSystem n s) H
      ⟨q.add Dir.north.step, .south, levelGlue (j + 1) g.substrate⟩) :
    SouthLocation p raws profile g q := by
  obtain ⟨b, hb, hbp, hbg⟩ := hEast
  change b.pos = q.add Dir.east.step at hbp
  have hbt := ((wellFormedB_iff _ _).mp hH).2.1 b hb
  have located : ∃ raw ∈ raws, southMode raw.role = g.mode ∧ ∃ k : Int,
      0 ≤ k ∧ k < p.width - 2 ∧ q = southPos raw k := by
    rcases full_south_row_producer hj hbt g.mode hbg with ⟨r, hm, ht⟩ | ⟨g', hg', ht, hm, hend⟩
    · have haa : compilerAtomAddress n b.tile = some ⟨220 * j + r.hookAtom, ⟨0, 0⟩⟩ := by
        rw [ht, compilerAtomAddress_shift n (source_first_tile_bound r), source_first_address]
        rfl
      obtain ⟨raw, hraw, hrole, hp⟩ := owned_hook_tile_localization hj hH hStop hOwn hb r ⟨0, 0⟩ haa
      have hh : b.pos = southPos raw (p.width - 2) := by
        simpa only [hookOrigin, southPos, Pos.add, Int.add_zero] using hp
      refine ⟨raw, hraw, by simpa only [hrole] using hm, p.width - 3, ?_, by omega, ?_⟩
      · simp only [Parameters.width]; omega
      · have hsub : p.width - 2 - 1 = p.width - 3 := by omega
        simpa only [hsub] using south_from_east (hbp.symm.trans hh)
    · have hbefore : q.x < b.pos.x := by
        rw [hbp]
        simp only [Dir.step, Pos.add_x]
        omega
      obtain ⟨raw, hraw, hmode, k, hk, hkw, hp, _, hep⟩ := hPrev b hb g' hg' ht hbefore
      have hk0 : k ≠ 0 := by
        intro hk0
        have he := hep.mpr hk0
        rw [hend] at he
        cases he
      refine ⟨raw, hraw, hmode.trans hm, k - 1, by omega, by omega,
        south_from_east (hbp.symm.trans hp)⟩
  obtain ⟨raw, hraw, hmode, k, hk, hkw, hq⟩ := located
  obtain ⟨a, ha, hap, hag⟩ := hNorth
  change a.pos = q.add Dir.north.step at hap
  rw [hq,south_north] at hap
  have hcanonical := hSurface raw hraw k hk hkw a ha hap g hg hag
  have htag := levelGlue_injective (by omega : 1≤j+1) (hag.symm.trans hcanonical)
  have hep : g.endpoint=true ↔ k=0 := by
    rw [(south_gate_valid g hg).2.2.2.2.2.2.1,htag]
    exact hEndpoints raw hraw k hk hkw
  exact ⟨raw,hraw,hmode,k,hk,hkw,hq,htag.symm,hep⟩

/-- All existing south coat tiles, including every concrete child endpoint
and adjacent variant, are at their profile-determined typed sites. -/
theorem existing_south_coatings_localized_readers {n s j : Nat} {p : Parameters} {raws : List Raw}
    {profile : Raw → Int → Nat} {H : Assembly} (hj : j < levelCount n)
    (hH : wellFormedB (fullCompilerSystem n s) H = true)
    (hStop : StopProjection p raws n j H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hSurface : SouthReaderProfile p raws profile n s j H)
    (hEndpoints : SouthEndpointProfile p raws profile) :
    ∀ a ∈ H, ∀ g ∈ southGates, a.tile = g.tile + atomTileOffset n j →
      SouthLocation p raws profile g a.pos := by
  have hi := finite_coordinate_induction (fun a => -a.pos.x) H
    (fun _ => True)
    (fun a => ∀ g ∈ southGates, a.tile = g.tile + atomTileOffset n j →
      SouthLocation p raws profile g a.pos) ?_
  · intro a ha g hg ht
    exact hi a ha trivial g hg ht
  · intro a ha _ ih g hg ht
    have hv := south_gate_valid g hg
    have hrN : compilerReaderB n a.tile .north = true := by
      rw [ht, compilerReaderB_shift hj hv.1]
      exact hv.2.2.2.1
    have hrE : compilerReaderB n a.tile .east = true := by
      rw [ht, compilerReaderB_shift hj hv.1]
      exact hv.2.2.2.2.1
    have hsN := hSat a ha .north hrN
    have hsE := hSat a ha .east hrE
    simp only [supportPort, ht, fullCompilerSystem_atom_shift_edge hj hv.1,
      hv.2.1, hv.2.2.1, Dir.opposite] at hsN hsE
    exact south_gate_localization_readers hj hH hStop hOwn hSurface hEndpoints g hg a.pos
      (fun b hb g' hg' ht' hbefore => ih b hb trivial (by omega) g' hg' ht') hsE hsN

private theorem north_from_east {p : Parameters} {raw : Raw} {q : Pos} {k : Int}
    (he : q.add Dir.east.step = northPos p raw false k) :
    q = northPos p raw false (k - 1) := by
  cases q
  cases raw with
  | mk origin role =>
    cases origin
    simp only [northPos, Dir.step, Pos.add, Pos.mk.injEq, Bool.false_eq_true, ↓reduceIte] at he ⊢
    omega

private theorem north_south (p : Parameters) (raw : Raw) (k : Int) :
    (northPos p raw false k).add Dir.south.step = northSurfacePos p raw k := by
  cases raw with
  | mk origin role =>
    cases origin
    simp only [northPos, northSurfacePos, Dir.step, Pos.add, Pos.mk.injEq, Bool.false_eq_true, ↓reduceIte]
    omega

theorem north_lower_gate_localization_readers {n s j : Nat} {p : Parameters} {raws : List Raw}
    {profile : Raw → Int → Nat} {H : Assembly} (hj : j < levelCount n)
    (hH : wellFormedB (fullCompilerSystem n s) H = true)
    (hWires : WiresLocalized p raws n j H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSurface : NorthReaderProfile p raws profile n s j H)
    (hEndpoints : NorthEndpointProfile p raws profile) (g : NorthGate) (hg : g ∈ northGates)
    (hlow : g.upper = false) (q : Pos)
    (hPrev : ∀ b ∈ H, ∀ g' ∈ northGates, g'.upper = false →
      b.tile = g'.tile + atomTileOffset n j → q.x < b.pos.x →
        NorthLocation p raws profile g' b.pos)
    (hEast : Supplies (fullCompilerSystem n s) H
      ⟨q.add Dir.east.step, .west, levelGlue (j + 1) g.context.info.row1⟩)
    (hSouth : Supplies (fullCompilerSystem n s) H
      ⟨q.add Dir.south.step, .north, levelGlue (j + 1) g.substrate⟩) :
    NorthLocation p raws profile g q := by
  obtain ⟨b, hb, hbp, hbg⟩ := hEast
  change b.pos = q.add Dir.east.step at hbp
  have hbt := ((wellFormedB_iff _ _).mp hH).2.1 b hb
  have located : ∃ raw ∈ raws, g.context.allows raw.role ∧ ∃ k : Int,
      0 ≤ k ∧ k < p.width ∧ q = northPos p raw false k := by
    rcases full_north_row_producer hj hbt g.context hbg with ht | ⟨g', hg', ht, hctx, hl, hend⟩
    · have haa : compilerAtomAddress n b.tile =
          some ⟨220 * j + g.context.info.hookAtom, ⟨0, 0⟩⟩ := by
        rw [ht, compilerAtomAddress_shift n (context_h0_bound _), context_h0_address]
        rfl
      obtain ⟨raw, hraw, hrole, hp⟩ := owned_context_hook_tile_localized hj hH hWires hOwn hb _ _ haa
      have hh : b.pos = northPos p raw false p.width := by
        simpa only [contextHookOrigin, northPos, lanePos, Pos.add, Int.add_zero,
          Bool.false_eq_true, ↓reduceIte] using hp
      refine ⟨raw, hraw, hrole, p.width - 1, ?_, by omega, north_from_east (hbp.symm.trans hh)⟩
      simp only [Parameters.width]; omega
    · have hbefore : q.x < b.pos.x := by
        rw [hbp]
        simp only [Dir.step, Pos.add_x]
        omega
      obtain ⟨raw, hraw, hrole, k, hk, hkw, hp, _, hep⟩ := hPrev b hb g' hg' hl ht hbefore
      have hk0 : k ≠ 0 := by
        intro hk0
        have he := hep.mpr hk0
        rw [hend] at he
        cases he
      rw [hl] at hp
      refine ⟨raw, hraw, ?_, k - 1, by omega, by omega, north_from_east (hbp.symm.trans hp)⟩
      simpa only [hctx] using hrole
  obtain ⟨raw, hraw, hrole, k, hk, hkw, hq⟩ := located
  obtain ⟨a, ha, hap, hag⟩ := hSouth
  change a.pos = q.add Dir.south.step at hap
  rw [hq,north_south] at hap
  have hcanonical := hSurface raw hraw k hk hkw a ha hap g hg hlow hag
  have htag := levelGlue_injective (by omega : 1≤j+1) (hag.symm.trans hcanonical)
  have hv := north_gate_valid g hg
  have hhost : g.hostGlue=profile raw k := (hv.2.2.2.2.2.2.2.1 hlow).trans htag
  have hep : g.endpoint=true ↔ k=0 := by
    rw [hv.2.2.2.2.2.2.1,hhost]
    exact hEndpoints raw hraw k hk hkw
  exact ⟨raw,hraw,hrole,k,hk,hkw,by simpa only [hlow] using hq,hhost.symm,hep⟩

/-- Complete lower and upper north coating placement, for all258 productive
typed variants, with the underlying profile retained in the conclusion. -/
theorem existing_north_coatings_localized_readers {n s j : Nat} {p : Parameters} {raws : List Raw}
    {profile : Raw → Int → Nat} {H : Assembly} (hj : j < levelCount n)
    (hH : wellFormedB (fullCompilerSystem n s) H = true)
    (hWires : WiresLocalized p raws n j H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hSurface : NorthReaderProfile p raws profile n s j H)
    (hEndpoints : NorthEndpointProfile p raws profile) :
    ∀ a ∈ H, ∀ g ∈ northGates, a.tile = g.tile + atomTileOffset n j →
      NorthLocation p raws profile g a.pos := by
  have getSupport : ∀ a ∈ H, ∀ g ∈ northGates, a.tile = g.tile + atomTileOffset n j →
      Supplies (fullCompilerSystem n s) H
        ⟨a.pos.add Dir.south.step, .north, levelGlue (j + 1) g.substrate⟩ ∧
      Supplies (fullCompilerSystem n s) H
        ⟨a.pos.add Dir.east.step, .west, levelGlue (j + 1) g.rowGlue⟩ := by
    intro a ha g hg ht
    obtain ⟨hbound, hS, hE, hRS, hRE, _⟩ := north_gate_valid g hg
    have hrS : compilerReaderB n a.tile .south = true := by
      rw [ht, compilerReaderB_shift hj hbound]; exact hRS
    have hrE : compilerReaderB n a.tile .east = true := by
      rw [ht, compilerReaderB_shift hj hbound]; exact hRE
    have hsS := hSat a ha .south hrS
    have hsE := hSat a ha .east hrE
    simp only [supportPort, ht, fullCompilerSystem_atom_shift_edge hj hbound,
      hS, hE, Dir.opposite] at hsS hsE
    exact ⟨hsS, hsE⟩
  have hLow : ∀ a ∈ H, ∀ g ∈ northGates, g.upper = false →
      a.tile = g.tile + atomTileOffset n j → NorthLocation p raws profile g a.pos := by
    have hi := finite_coordinate_induction (fun a => -a.pos.x) H
      (fun _ => True)
      (fun a => ∀ g ∈ northGates, g.upper = false →
        a.tile = g.tile + atomTileOffset n j → NorthLocation p raws profile g a.pos) ?_
    · intro a ha g hg hl ht
      exact hi a ha trivial g hg hl ht
    · intro a ha _ ih g hg hl ht
      have hs := getSupport a ha g hg ht
      have hE := hs.2
      simp only [NorthGate.rowGlue, hl, Bool.false_eq_true, ↓reduceIte] at hE
      exact north_lower_gate_localization_readers hj hH hWires hOwn hSurface hEndpoints g hg hl a.pos
        (fun b hb g' hg' hl' ht' hbefore => ih b hb trivial (by omega) g' hg' hl' ht') hE hs.1
  intro a ha g hg ht
  cases hu : g.upper with
  | false => exact hLow a ha g hg hu ht
  | true =>
    have hs := getSupport a ha g hg ht
    exact north_upper_gate_localization hj hH hLow g hg hu a.pos hs.1

end LogstarSquare.RawContext

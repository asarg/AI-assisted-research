import LogstarSquare.CounterWordCompiler
import LogstarSquare.CompilerPorts

/-!
# Bare A tiles and the residual-neighbor obstruction

A+sigma exceeds the temperature in this construction. The exclusion must
therefore come from geometry. We prove the full physical cut bound when the
east and inward vertical neighboring sites are empty. The west face is an
ordinary output and is excluded by host reader saturation, with no geometric
emptiness assumption. The final corollary uses actual emitted A tile IDs.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace LogstarSquare.AAnchorSingleton
open Generated Compiler Ports CounterWordCuts

inductive Kind where
  | southBasic | southCap | northMainF | northAuxF | northBridgeF
  | northMainR | northAuxR | northBridgeR
  deriving DecidableEq, Repr

def tileId : Kind → Nat
  | .southBasic => 1388 | .southCap => 1393 | .northMainF => 1403
  | .northAuxF => 1409 | .northBridgeF => 1418 | .northMainR => 1433
  | .northAuxR => 1439 | .northBridgeR => 1448

def anchorDir : Kind → Dir
  | .southBasic | .southCap => .south
  | _ => .north

def innerDir (k : Kind) : Dir := (anchorDir k).opposite

theorem tileId_valid (k : Kind) : tileId k < 1549 := by cases k <;> decide

theorem literal_anchor (k : Kind) : freeSystem.edge (tileId k) (anchorDir k)=21 := by
  cases k <;> rfl

theorem literal_west_output (k : Kind) :
    frozenOrdinary (freeSystem.edge (tileId k) .west)=true ∧
      ¬frozenReader (tileId k) .west := by cases k <;> unfold frozenReader <;> decide +kernel

theorem literal_residual_readers (k : Kind) :
    frozenReader (tileId k) .east ∧ frozenReader (tileId k) (innerDir k) := by
  cases k <;> unfold frozenReader <;> decide +kernel

/-- Empty sites at the actual two remaining reader-neighbor positions. -/
def ResidualEmpty (H : Assembly) (c : Cell) (k : Kind) : Prop :=
  (∀ a ∈ H, a.pos ≠ c.pos.add Dir.east.step) ∧
  (∀ a ∈ H, a.pos ≠ c.pos.add (innerDir k).step)

private theorem contact_le_strength (S : System) (a b : Cell) (d : Dir) :
    contact S a b d ≤ S.strength (S.edge a.tile d) := by
  unfold contact
  split
  · dsimp only
    split <;> omega
  · omega

/-- A full one-face cut to a well-formed host has at most one contribution. -/
theorem one_face_sum_le (S : System) (c : Cell) (H : Assembly) (d : Dir)
    (hH : H.Pairwise (fun a b => a.pos ≠ b.pos)) :
    (H.map (fun a => contact S c a d)).sum ≤ S.strength (S.edge c.tile d) := by
  induction H with
  | nil => simp
  | cons a H ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hH
      by_cases hp : a.pos=c.pos.add d.step
      · have hz : (H.map (fun b => contact S c b d)).sum=0 := by
          apply List.sum_eq_zero_iff_forall_eq_nat.mpr
          intro w hw
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
          have hn : b.pos ≠ c.pos.add d.step := by
            intro he
            exact hhead b hb (hp.trans he.symm)
          simp [contact, hn]
        simp only [List.map_cons, List.sum_cons, hz, Nat.add_zero]
        exact contact_le_strength _ _ _ _
      · have hz : contact S c a d=0 := by simp [contact, hp]
        simpa only [List.map_cons, List.sum_cons, hz, Nat.zero_add] using ih htail

/-- An ordinary output on a disjoint singleton cannot bind to a reader-
saturated host. This uses the actual matching face, even if it is buried. -/
theorem output_face_contact_zero (S : System) (ordinary : Nat → Bool) (reader : ReaderRoles)
    (hpol : PhysicalPolarity S ordinary reader) (H : Assembly) (c a : Cell) (d : Dir)
    (hWH : wellFormedB S H=true) (hc : c.tile<S.tiles.size)
    (hH : ReaderSaturated S reader H) (hdis : disjointB H [c]=true) (ha : a ∈ H)
    (ho : ordinary (S.edge c.tile d)=true) (hr : ¬reader c.tile d) :
    contact S c a d=0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  have hm : S.edge c.tile d=S.edge a.tile d.opposite := by
    by_cases hm : S.edge c.tile d=S.edge a.tile d.opposite
    · exact hm
    · simp [contact, hm] at hp
  have ha' := ((wellFormedB_iff S H).mp hWH).2.1 a ha
  rcases hpol c.tile a.tile hc ha' d ho hm with hleft | hright
  · exact hr hleft.1
  · have hp' : 0 < contact S a c d.opposite := by rw [← contact_reverse]; exact hp
    exact saturated_reader_excludes_adjacent hH hdis ha (by simp) d.opposite hright.2
      (contact_pos_adjacent hp')

private theorem bond_eq_one_contact (S : System) (c a : Cell) (d : Dir)
    (hz : ∀ e, e≠d → contact S c a e=0) : bond S c a=contact S c a d := by
  cases d <;> simp [bond, directions, hz]

/-- Generic complete-cut statement; the two emptiness premises are real
geometric obligations and cannot be replaced by a strength calculation. -/
theorem bare_anchor_cut_le (S : System) (ordinary : Nat → Bool) (reader : ReaderRoles)
    (hpol : PhysicalPolarity S ordinary reader) (H : Assembly) (c : Cell) (k : Kind) (glue : Nat)
    (hWH : wellFormedB S H=true) (hc : c.tile<S.tiles.size)
    (hH : ReaderSaturated S reader H) (hdis : disjointB H [c]=true)
    (hanchor : S.edge c.tile (anchorDir k)=glue)
    (hwest : ordinary (S.edge c.tile .west)=true) (hwr : ¬reader c.tile .west)
    (hempty : ResidualEmpty H c k) : cut S [c] H ≤ S.strength glue := by
  have hz : ∀ a ∈ H, ∀ d, d≠anchorDir k → contact S c a d=0 := by
    intro a ha d hd
    have he : contact S c a .east=0 := by simp [contact, hempty.1 a ha]
    have hi : contact S c a (innerDir k)=0 := by simp [contact, hempty.2 a ha]
    have hw := output_face_contact_zero S ordinary reader hpol H c a .west
      hWH hc hH hdis ha hwest hwr
    cases k <;> cases d <;> simp only [anchorDir, innerDir, Dir.opposite] at * <;>
      first | exact he | exact hi | exact hw | exact False.elim (hd rfl)
  have hb : (H.map (bond S c)).sum = (H.map (fun a => contact S c a (anchorDir k))).sum := by
    congr 1
    apply List.map_congr_left
    intro a ha
    exact bond_eq_one_contact S c a _ (hz a ha)
  simp only [cut, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hb]
  rw [← hanchor]
  exact one_face_sum_le S c H _ ((wellFormedB_iff S H).mp hWH).2.2

/-- The useful local geometric condition on the two leftmost column sites. -/
def LeftWindowCeiling (H : Assembly) (x y : Int) : Prop :=
  ∀ a ∈ H, a.pos.x=x ∨ a.pos.x=x+1 → a.pos.y≤y

def LeftWindowFloor (H : Assembly) (x y : Int) : Prop :=
  ∀ a ∈ H, a.pos.x=x ∨ a.pos.x=x+1 → y≤a.pos.y

theorem residual_empty_above (H : Assembly) (x y : Int) (c : Cell) (k : Kind)
    (hk : anchorDir k=.south) (hc : c.pos=⟨x,y+1⟩) (hceil : LeftWindowCeiling H x y) :
    ResidualEmpty H c k := by
  constructor <;> intro a ha hp
  · have he := congrArg Pos.x hp
    have hv := congrArg Pos.y hp
    simp only [hc, Pos.add, Dir.step] at he hv
    have hb := hceil a ha (Or.inr he)
    omega
  · have he := congrArg Pos.x hp
    have hv := congrArg Pos.y hp
    simp only [hc, innerDir, hk, Dir.opposite, Pos.add, Dir.step, Int.add_zero] at he hv
    have hb := hceil a ha (Or.inl he)
    omega

theorem residual_empty_below (H : Assembly) (x y : Int) (c : Cell) (k : Kind)
    (hk : anchorDir k=.north) (hc : c.pos=⟨x,y-1⟩) (hfloor : LeftWindowFloor H x y) :
    ResidualEmpty H c k := by
  constructor <;> intro a ha hp
  · have he := congrArg Pos.x hp
    have hv := congrArg Pos.y hp
    simp only [hc, Pos.add, Dir.step] at he hv
    have hb := hfloor a ha (Or.inr he)
    omega
  · have he := congrArg Pos.x hp
    have hv := congrArg Pos.y hp
    simp only [hc, innerDir, hk, Dir.opposite, Pos.add, Dir.step, Int.add_zero] at he hv
    have hb := hfloor a ha (Or.inl he)
    omega



def literalAnchorPorts : List (Nat × Dir) :=
  [(1388,.south),(1393,.south),(1403,.north),(1409,.north),(1418,.north),
    (1433,.north),(1439,.north),(1448,.north)]

private def anchorFaceCheck (t : Tile) (i : Nat) : Bool :=
  directions.all (fun d => decide (t.edge d=21 ↔ (i,d) ∈ literalAnchorPorts))

private theorem anchor_faces_checked : freeSystem.tiles.toList.zipIdx.all
    (fun entry => anchorFaceCheck entry.1 entry.2)=true := by decide +kernel

/-- Every physical A face in the literal palette is one of the eight listed
south or north child-reader variants. -/
theorem literal_anchor_faces_exact (t : Nat) (ht : t<1549) (d : Dir) :
    freeSystem.edge t d=21 ↔ (t,d) ∈ literalAnchorPorts := by
  have hb : t < freeSystem.tiles.size := by exact ht
  have hv : freeSystem.tiles[t]?=some freeSystem.tiles[t] := Array.getElem?_eq_getElem hb
  have hm : (freeSystem.tiles[t],t) ∈ freeSystem.tiles.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa only [Array.getElem?_toList] using hv)
  have hc := List.all_eq_true.mp anchor_faces_checked (freeSystem.tiles[t],t) hm
  have hd := of_decide_eq_true (List.all_eq_true.mp hc d (Dir.mem_directions d))
  simpa only [System.edge, hv, Option.getD_some] using hd

theorem fullCompiler_A_strength {n s level : Nat} (hl : level<levelCount n) :
    (fullCompilerSystem n s).strength (levelGlue (level+1) 21) =
      2*s-4*(chooseParameters (stackTarget (planTargets n) level)).L := by
  have hb := levelGlue_lt_baseLabelOff (n := n) (j := level+1) (g := 21)
    (by omega) (by omega) (by decide)
  rw [fullCompilerSystem_old_strength n s _
    (by simpa only [stack_strengths_size_eq_baseLabelOff] using hb)]
  rw [stack_strength_on_level s (by simpa only [planTargets_size] using hl) (by decide)]
  exact ownLevel_A_strength s _

/-- Actual emitted A tiles cannot gain a west ordinary bond from any
reader-saturated mixed-level host. With the two residual sites empty, their
complete cut is strictly subthreshold at the concrete compiler temperature. -/
theorem fullCompiler_bare_A_subthreshold {n s level : Nat} (hl : level<levelCount n)
    (htau : 16*n ≤ 2*s) (H : Assembly) (c : Cell) (k : Kind)
    (hWH : wellFormedB (fullCompilerSystem n s) H=true)
    (hH : ReaderSaturated (fullCompilerSystem n s) (compilerReader n) H)
    (hdis : disjointB H [c]=true)
    (hc : c.tile=(tileId k+stackOffset level)+(baseTiles n).size)
    (hempty : ResidualEmpty H c k) :
    cut (fullCompilerSystem n s) H [c] < (fullCompilerSystem n s).tau := by
  have ht := tileId_valid k
  have hcvalid : c.tile<(fullCompilerSystem n s).tiles.size := by
    rw [hc, fullCompilerSystem_tile_count]
    simp only [stackOffset, baseTiles_size]
    omega
  have hanchor : (fullCompilerSystem n s).edge c.tile (anchorDir k)=levelGlue (level+1) 21 := by
    rw [hc, fullCompilerSystem_level_edge hl ht, literal_anchor]
  have hwest : compilerOrdinary n ((fullCompilerSystem n s).edge c.tile .west)=true := by
    rw [hc, fullCompilerSystem_level_edge hl ht,
      compilerOrdinary_levelGlue (by omega) (by omega) (frozen_system_edge_lt _ _)]
    exact (literal_west_output k).1
  have hwr : ¬compilerReader n c.tile .west := by
    rw [hc, compilerReader_level n ht]
    exact (literal_west_output k).2
  have hb := bare_anchor_cut_le (fullCompilerSystem n s) (compilerOrdinary n) (compilerReader n)
    (fullCompilerSystem_physical_polarity n s) H c k (levelGlue (level+1) 21)
    hWH hcvalid hH hdis hanchor hwest hwr hempty
  rw [fullCompiler_A_strength hl] at hb
  have hm := planTargets_target_mem (by simpa only [planTargets_size] using hl)
  obtain ⟨hL,hcap⟩ := level_capacity_temperature hm htau
  rw [cut_comm, fullCompilerSystem_tau]
  omega

end LogstarSquare.AAnchorSingleton

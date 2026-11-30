import LogstarSquare.PrimitiveNormalizerGate
import LogstarSquare.PrimitiveFinisherGate
import LogstarSquare.PrimitiveBlockTransport

/-!
# Mixed normalizer and finisher helper gates

The two physical envelopes coexist in their actual coordinate systems:
normalizer coordinates and the rectangle coordinates shifted by (1,0).
Every selected block is placed from old supports, and only selected cells
extend the envelopes. The support order is logical proof data, not an
additional physical assembly rule.
-/

namespace LogstarSquare.ApparatusGate
open Compiler Ports PrivateAtoms ReaderAttachment PrimitiveDAG Generated
open NormalizerGeometry

def shift : Pos := ⟨1,0⟩

def PortsLocated (n s j : Nat) (P : Layout) (H : Assembly) : Prop :=
  NormalizerGeometry.LevelPortsLocated n s j P H ∧
  FinisherGeometry.LevelPortsLocated n s j (2*P.W+10) (P.H+2)
    (LogstarSquare.translate shift H)

def ApparatusType (n j : Nat) (a : Cell) : Prop :=
  (∃ k : NormalizerGeometry.Kind,a.tile=NormalizerGeometry.tileId k+atomTileOffset n j) ∨
  (∃ k : FinisherGeometry.Kind,a.tile=FinisherGeometry.tileId k+atomTileOffset n j)

def Located (n j : Nat) (P : Layout) (a : Cell) : Prop :=
  (∃ k : NormalizerGeometry.Kind,a.tile=NormalizerGeometry.tileId k+atomTileOffset n j ∧
    NormalizerGeometry.Occurs P k a.pos.x a.pos.y) ∨
  (∃ k : FinisherGeometry.Kind,a.tile=FinisherGeometry.tileId k+atomTileOffset n j ∧
    FinisherGeometry.Occurs (2*P.W+10) (P.H+2) k (a.pos.x+1) a.pos.y)

theorem finisher_no_normalizer_output (k : FinisherGeometry.Kind) (d : Dir) :
    NormalizerGeometry.outputDir (freeSystem.edge (FinisherGeometry.tileId k) d)≠some d := by
  rw [FinisherGeometry.literal_tile]
  cases k <;> cases d <;> decide +kernel

theorem block_located {n s j : Nat} {P : Layout} {H : Assembly} {b : Block}
    (hj : j<levelCount n) (hW : 4≤P.W) (hH : 4≤P.H)
    (hPorts : PortsLocated n s j P H)
    (hB : BlockValid (fullCompilerSystem n s) (compilerReaderB n)
      (compilerAtom n) (compilerAtomAddress n) b)
    (h1 : Supplies (fullCompilerSystem n s) H b.support₁)
    (h2 : Supplies (fullCompilerSystem n s) H b.support₂)
    {a : Cell} (ha : a∈b.present) (ht : ApparatusType n j a) : Located n j P a := by
  rcases ht with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,hk,NormalizerGeometry.block_normalizer_localized
      hj hW hH hPorts.1 hB h1 h2 ha k hk⟩
  · right
    refine ⟨k,hk,?_⟩
    have hm : translateCell shift a∈(b.translate shift).present :=
      List.mem_map.mpr ⟨a,ha,rfl⟩
    have hl := FinisherGeometry.block_finisher_localized
      hj (by omega : 4≤2*P.W+10) (by omega : 4≤P.H+2)
      hPorts.2 (hB.translate shift) (h1.translate shift) (h2.translate shift) hm k hk
    simpa only [shift,translateCell_pos,Pos.add_x,Pos.add_y,Int.add_zero] using hl

theorem ports_append_located {n s j : Nat} {P : Layout} {H F : Assembly}
    (hj : j<levelCount n) (hW : 4≤P.W) (hH : 4≤P.H)
    (hPorts : PortsLocated n s j P H) (hLoc : ∀ a∈F,Located n j P a) :
    PortsLocated n s j P (H++F) := by
  constructor
  · intro a ha d g hd he
    rcases List.mem_append.mp ha with ho | hn
    · exact hPorts.1 a ho d g hd he
    · rcases hLoc a hn with ⟨k,hk,hl⟩ | ⟨k,hk,_⟩
      · rw [hk,fullCompilerSystem_atom_shift_edge hj (NormalizerGeometry.tileId_valid k)] at he
        have hg := levelGlue_injective (by omega : 1≤j+1) he
        rw [←hg] at hd ⊢
        exact NormalizerGeometry.physical_output_region hW hH k d hl hd
      · rw [hk,fullCompilerSystem_atom_shift_edge hj (FinisherGeometry.tileId_valid k)] at he
        have hg := levelGlue_injective (by omega : 1≤j+1) he
        exact False.elim (finisher_no_normalizer_output k d (hg ▸ hd))
  · intro a ha d g hd he
    obtain ⟨a₀,ha₀,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp ha₀ with ho | hn
    · exact hPorts.2 (translateCell shift a₀) (List.mem_map.mpr ⟨a₀,ho,rfl⟩) d g hd he
    · change (fullCompilerSystem n s).edge a₀.tile d=levelGlue (j+1) g at he
      change FinisherGeometry.OutputRegion (2*P.W+10) (P.H+2) g d (a₀.pos.x+1) (a₀.pos.y+0)
      rw [Int.add_zero]
      rcases hLoc a₀ hn with ⟨k,hk,hl⟩ | ⟨k,hk,hl⟩
      · rw [hk,fullCompilerSystem_atom_shift_edge hj (NormalizerGeometry.tileId_valid k)] at he
        have hg := levelGlue_injective (by omega : 1≤j+1) he
        rw [←hg] at hd ⊢
        exact FinisherGeometry.core_output_region
          (NormalizerGeometry.finisher_core_output hW hH k d hl hd)
      · rw [hk,fullCompilerSystem_atom_shift_edge hj (FinisherGeometry.tileId_valid k)] at he
        have hg := levelGlue_injective (by omega : 1≤j+1) he
        rw [←hg] at hd ⊢
        exact FinisherGeometry.physical_output_region k d hl hd

theorem block_preserves_ports {n s j : Nat} {P : Layout} {H : Assembly} {b : Block}
    (hj : j<levelCount n) (hW : 4≤P.W) (hH : 4≤P.H)
    (hPorts : PortsLocated n s j P H)
    (hB : BlockValid (fullCompilerSystem n s) (compilerReaderB n)
      (compilerAtom n) (compilerAtomAddress n) b)
    (h1 : Supplies (fullCompilerSystem n s) H b.support₁)
    (h2 : Supplies (fullCompilerSystem n s) H b.support₂)
    (hTypes : ∀ a∈b.present,ApparatusType n j a) :
    PortsLocated n s j P (H++b.present) ∧ ∀ a∈b.present,Located n j P a := by
  have hl := fun a ha=>block_located hj hW hH hPorts hB h1 h2 ha (hTypes a ha)
  exact ⟨ports_append_located hj hW hH hPorts hl,hl⟩

/-- Induction over the checked finite support order. Its steps are logical
localization steps; the incoming physical helper remains one whole operand. -/
theorem supportedBlocks_gate {n s j : Nat} {P : Layout} {H : Assembly} {blocks : List Block}
    (hj : j<levelCount n) (hW : 4≤P.W) (hH : 4≤P.H)
    (hSupp : SupportedBlocks (fullCompilerSystem n s) H blocks)
    (hPorts : PortsLocated n s j P H)
    (hValid : ∀ b∈blocks,BlockValid (fullCompilerSystem n s) (compilerReaderB n)
      (compilerAtom n) (compilerAtomAddress n) b)
    (hTypes : ∀ b∈blocks,∀ a∈b.present,ApparatusType n j a) :
    PortsLocated n s j P (H++blocks.flatMap Block.present) ∧
      ∀ a∈blocks.flatMap Block.present,Located n j P a := by
  induction hSupp with
  | nil =>
    constructor
    · simpa only [List.flatMap_nil,List.append_nil] using hPorts
    · intro a ha
      simp only [List.flatMap_nil,List.not_mem_nil] at ha
  | @cons A b rest h1 h2 htail ih =>
    obtain ⟨hNext,hLoc⟩ := block_preserves_ports hj hW hH hPorts
      (hValid b (by simp)) h1 h2 (hTypes b (by simp))
    obtain ⟨hFinal,hRest⟩ := ih hNext
      (fun c hc=>hValid c (by simp [hc])) (fun c hc=>hTypes c (by simp [hc]))
    refine ⟨?_,?_⟩
    · simpa only [List.flatMap_cons,List.append_assoc] using hFinal
    · intro a ha
      rcases List.mem_append.mp ha with hb | hr
      · exact hLoc a hb
      · exact hRest a hr

/-- A whole actual helper whose selected primitive cells are normalizer or
finisher types is correctly placed by its two supplied exterior ports. -/
theorem whole_helper_gate {n s j : Nat} {P : Layout} {H F : Assembly}
    {root : Block} {rest : List Block}
    (hj : j<levelCount n) (hW : 4≤P.W) (hH : 4≤P.H)
    (hPorts : PortsLocated n s j P H)
    (hCert : RootCertificate (fullCompilerSystem n s) (compilerReaderB n)
      (compilerAtom n) (compilerAtomAddress n) F root rest)
    (hSup : ∀ p∈externalReaderPorts (fullCompilerSystem n s) (compilerReaderB n) F,
      Supplies (fullCompilerSystem n s) H p)
    (hTypes : ∀ a∈F,ApparatusType n j a) :
    PortsLocated n s j P (H++F) ∧ ∀ a∈F,Located n j P a := by
  have hs := hCert.supported_by_host hSup
  have hc : ∀ a∈(root::rest).flatMap Block.present,a∈F := by
    intro a ha
    exact hCert.2.1.mem_iff.mp ha
  have hTypes' : ∀ b∈root::rest,∀ a∈b.present,ApparatusType n j a := by
    intro b hb a ha
    exact hTypes a (hc a (List.mem_flatMap.mpr ⟨b,hb,ha⟩))
  have hh := (supportedBlocks_gate hj hW hH hs hPorts hCert.1.sound hTypes').2
  have hl : ∀ a∈F,Located n j P a := by
    intro a ha
    exact hh a (hCert.2.1.mem_iff.mpr ha)
  exact ⟨ports_append_located hj hW hH hPorts hl,hl⟩

end LogstarSquare.ApparatusGate

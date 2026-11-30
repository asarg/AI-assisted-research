import LogstarSquare.WholeAtoms
import LogstarSquare.AtomViewCertificates

/-!
# Whole free helpers from one actual typed anchor

The atom expansion includes all private leaves. The additional patterns
are literal finite neighborhoods, whose containment in complete targets
is proved separately from arbitrary-history geometric closure.
-/

namespace LogstarSquare.AnchoredHelpers
open Ports PrivateAtoms AtomViewCertificates

def anchorBase (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress)
    (c : Cell) : Assembly :=
  [c] ++ (match address c.tile with
    | none => []
    | some a => translate (c.pos.sub a.offset) (atoms a.atom).cells)

def anchorExpansion (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress)
    (patterns : Nat → Assembly) (c : Cell) : Assembly :=
  let base := anchorBase atoms address c
  base ++ base.flatMap (fun a => translate a.pos (patterns a.tile))

def AnchoredCover (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress)
    (patterns : Nat → Assembly) (F : Assembly) : Prop :=
  ∃ c ∈ F, ∀ e ∈ F, e ∈ anchorExpansion atoms address patterns c

def PatternClosed (patterns : Nat → Assembly) (A : Assembly) : Prop :=
  ∀ c ∈ A, ∀ e ∈ patterns c.tile, translateCell c.pos e ∈ A

def patternClosedB (patterns : Nat → Assembly) (A : Assembly) : Bool :=
  A.all (fun c => (patterns c.tile).all (fun e => A.contains (translateCell c.pos e)))

theorem PatternClosed.of_check {patterns : Nat → Assembly} {A : Assembly}
    (h : patternClosedB patterns A = true) : PatternClosed patterns A := by
  intro c hc e he
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h c hc) e he)

theorem PatternClosed.translate {patterns : Nat → Assembly} {A : Assembly}
    (hA : PatternClosed patterns A) (v : Pos) : PatternClosed patterns (translate v A) := by
  intro c hc e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  have hm : translateCell v (translateCell f.pos e) ∈ LogstarSquare.translate v A :=
    List.mem_map.mpr ⟨_, hA f hf e he, rfl⟩
  simpa only [translateCell, Pos.add, Int.add_assoc] using hm

theorem PatternClosed.append {patterns : Nat → Assembly} {A B : Assembly}
    (hA : PatternClosed patterns A) (hB : PatternClosed patterns B) : PatternClosed patterns (A ++ B) := by
  intro c hc e he
  rcases List.mem_append.mp hc with hc | hc
  · exact List.mem_append_left _ (hA c hc e he)
  · exact List.mem_append_right _ (hB c hc e he)

theorem anchorBase_subset {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {A : Assembly} (hA : WholeAtoms atoms address A) {c : Cell} (hc : c ∈ A) :
    anchorBase atoms address c ⊆ A := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact List.mem_singleton.mp he ▸ hc
  · cases ha : address c.tile with
    | none => simp only [ha, List.not_mem_nil] at he
    | some a =>
      rw [ha] at he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact hA c hc a ha f hf

theorem expansion_subset {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {patterns : Nat → Assembly} {A : Assembly}
    (hA : WholeAtoms atoms address A) (hP : PatternClosed patterns A) {c : Cell} (hc : c ∈ A) :
    anchorExpansion atoms address patterns c ⊆ A := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact anchorBase_subset hA hc he
  · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact hP a (anchorBase_subset hA hc ha) f hf

def anchorViewBase (v : AtomCellView) : Assembly :=
  [v.base.cell] ++ (match v.address with
    | none => []
    | some a => translate (v.base.cell.pos.sub a.offset) v.template.cells)

def anchorViewExpansion (patterns : Nat → Assembly) (v : AtomCellView) : Assembly :=
  anchorViewBase v ++ (anchorViewBase v).flatMap (fun a => translate a.pos (patterns a.tile))

theorem anchorViewBase_eq {S : System} {reader : ReaderAttachment.ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {v : AtomCellView} (hv : AtomCellViewValid S reader atoms address v) :
    anchorViewBase v = anchorBase atoms address v.base.cell := by
  unfold anchorViewBase anchorBase
  rw [hv.2.2.1]
  cases ha : v.address with
  | none => rfl
  | some a => dsimp only; rw [hv.2.2.2 a ha]

theorem anchorViewExpansion_eq {S : System} {reader : ReaderAttachment.ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {v : AtomCellView} (hv : AtomCellViewValid S reader atoms address v) (patterns : Nat → Assembly) :
    anchorViewExpansion patterns v = anchorExpansion atoms address patterns v.base.cell := by
  unfold anchorViewExpansion anchorExpansion
  rw [anchorViewBase_eq hv]

theorem anchoredCover_of_view {S : System} {reader : ReaderAttachment.ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {patterns : Nat → Assembly} {v : AtomCellView} {F : Assembly}
    (hv : AtomCellViewValid S reader atoms address v) (hc : v.base.cell ∈ F)
    (hcheck : F.all (fun e => (anchorViewExpansion patterns v).contains e) = true) :
    AnchoredCover atoms address patterns F := by
  refine ⟨v.base.cell, hc, ?_⟩
  intro e he
  rw [← anchorViewExpansion_eq hv patterns]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hcheck e he)

end LogstarSquare.AnchoredHelpers

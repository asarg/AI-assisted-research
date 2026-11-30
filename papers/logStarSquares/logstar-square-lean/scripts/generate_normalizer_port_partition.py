#!/usr/bin/env python3
"""Serialize a finite partition; Lean checks all literal physical faces."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
literal = (ROOT / 'LogstarSquare/NormalizerLiteral.lean').read_text()
kinds = re.findall(r'^  \| (\w+)\s*$', literal.split('inductive Kind where', 1)[1].split('  deriving', 1)[0], re.M)
assert len(kinds) == 52
out = '''import LogstarSquare.NormalizerGeometry

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace LogstarSquare.ColumnPlan
open Ports Generated NormalizerGeometry

def normalizerKinds : List Kind := [''' + ', '.join('.' + k for k in kinds) + ''']

def preparationOutputLabels : List Nat :=
  [170, 171, 172, 173, 174, 175, 176, 177, 184, 185, 187, 188,
    190, 195, 196, 199, 200, 207, 212, 213, 214, 215, 216, 217, 218, 219]

def normalizerPortProducerCheck (T : Tile) (t : Nat) : Bool :=
  directions.all fun d =>
    if outputDir (T.edge d) = some d ∧ 20 < T.edge d then
      preparationOutputLabels.contains (T.edge d) ||
        normalizerKinds.any (fun k => t == tileId k)
    else true

theorem normalizer_port_producers_checked : freeSystem.tiles.toList.zipIdx.all
    (fun entry => normalizerPortProducerCheck entry.1 entry.2) = true := by
  decide +kernel

theorem literal_normalizer_port_partition {t : Nat} (ht : t < 1549) (d : Dir)
    (hd : outputDir (freeSystem.edge t d) = some d) (hg : 20 < freeSystem.edge t d) :
    freeSystem.edge t d ∈ preparationOutputLabels ∨ ∃ k : Kind, t = tileId k := by
  have hb : t < freeSystem.tiles.size := ht
  have hv : freeSystem.tiles[t]? = some freeSystem.tiles[t] := Array.getElem?_eq_getElem hb
  have hm : (freeSystem.tiles[t], t) ∈ freeSystem.tiles.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa only [Array.getElem?_toList] using hv)
  have hc := List.all_eq_true.mp normalizer_port_producers_checked (freeSystem.tiles[t], t) hm
  have hh := List.all_eq_true.mp hc d (Dir.mem_directions d)
  have he : freeSystem.tiles[t].edge d = freeSystem.edge t d := by
    simp only [System.edge, hv, Option.getD_some]
  simp only [he, hd, hg, and_self, ↓reduceIte, Bool.or_eq_true] at hh
  rcases hh with hp | hk
  · exact Or.inl (List.contains_iff_mem.mp hp)
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hk
    exact Or.inr ⟨k, by simpa only [beq_iff_eq] using hk⟩

theorem normalizer_output_limits {g : Nat} {d : Dir} (hd : outputDir g = some d) :
    g < 220 ∧ (g ≤ 20 → g ∈ [9, 10, 18, 19, 20] ∧ d = .west) := by
  unfold outputDir at hd
  split at hd <;> simp_all <;> omega

end LogstarSquare.ColumnPlan
'''
(ROOT / 'LogstarSquare/NormalizerPortPartition.lean').write_text(out)

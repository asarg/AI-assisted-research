#!/usr/bin/env python3
"""Serialize all 61 literal south coatings and their complete producers."""
import json
from pathlib import Path
from generate_private_atoms import source, save, chunk_every

ROOT = Path(__file__).resolve().parents[1]


def main():
    inp = ROOT / 'certificates/inputs'
    sys = json.loads((inp / 'system_713.json').read_text())
    mapping = json.loads((ROOT / 'certificates/serialization_map.json').read_text())
    labs = {g: i for i, g in enumerate(mapping['glue_id_to_label'])}
    own = [t for t in sys['tiles'] if t['level'] > 0]
    data = []
    for t, tile in enumerate(own):
        name = tile['name'].split(':', 1)[1]
        if name.startswith('SOUTH_') or name.startswith('CHILD_READ_S_'):
            role = name.split('_')[1] if name.startswith('SOUTH_') else name.split('_')[3]
            edges = [labs[g] if g else 0 for g in tile['edges']]
            data.append((t, role.lower(), edges[0], edges[0] == 16, edges[3]))
    assert len(data) == 61
    out = source(['LogstarSquare.Generated.FrozenAtomTemplates',
                  'LogstarSquare.Generated.FrozenAtomReaderViews12', 'LogstarSquare.RawContext'])
    out += 'open RawContext\n\n'
    out += '''inductive SouthMode where
  | basic | cap | seed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def southModes : List SouthMode := [.basic, .cap, .seed]

theorem SouthMode.mem_modes (m : SouthMode) : m ∈ southModes := by
  cases m <;> simp [southModes]

def SouthMode.rowGlue : SouthMode → Nat
  | .basic => 1047 | .cap => 1048 | .seed => 1049

def southMode : SourceRole → SouthMode
  | .basic => .basic | .cap => .cap | .green | .red => .seed

structure SouthGate where
  tile : Nat
  mode : SouthMode
  substrate : Nat
  endpoint : Bool
  deriving DecidableEq, Repr, Inhabited

def SouthGateValid (g : SouthGate) : Prop :=
  g.tile < 1549 ∧
  freeSystem.edge g.tile .north = g.substrate ∧
  freeSystem.edge g.tile .east = g.mode.rowGlue ∧
  frozenReaderB g.tile .north = true ∧
  frozenReaderB g.tile .east = true ∧
  (freeSystem.edge g.tile .west = g.mode.rowGlue ↔ g.endpoint = false) ∧
  (g.endpoint = true ↔ g.substrate = 16) ∧
  frozenAtomAddress g.tile = none

'''
    for t, mode, substrate, endpoint, west in data:
        out += f'def southGate{t:04d} : SouthGate := ⟨{t}, .{mode}, {substrate}, {str(endpoint).lower()}⟩\n'
        out += f'theorem southGate{t:04d}_valid : SouthGateValid southGate{t:04d} := by\n'
        out += '  refine ⟨by decide +kernel, rfl, rfl, ?_, ?_, by decide +kernel, by decide +kernel, ?_⟩\n'
        for d in ['north', 'east']:
            out += f'  · exact (frozenReaderB_iff {t} .{d}).mpr ((frozenReaderMask{t:04d}_valid .{d}).mpr rfl)\n'
        out += f'  · exact frozenAtomAddress{t:04d}_eq\n\n'
    out = chunk_every(out, 'southGates', 'SouthGateValid',
                      [f'southGate{t:04d}' for t, *_ in data], [f'southGate{t:04d}_valid' for t, *_ in data])
    out += '''theorem south_gate_valid (g : SouthGate) (hg : g ∈ southGates) : SouthGateValid g :=
  southGates_checked.sound g hg

theorem southGate_count : southGates.length = 61 := rfl

theorem south_gate_signature_unique {a b : SouthGate} (ha : a ∈ southGates) (hb : b ∈ southGates)
    (hm : a.mode = b.mode) (hg : a.substrate = b.substrate) : a.tile = b.tile := by
  have h : southGates.all (fun a => southGates.all (fun b => decide
      (a.mode = b.mode → a.substrate = b.substrate → a.tile = b.tile))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)) hm hg

def SouthProducerSpec (t : Nat) : Prop := ∀ m : SouthMode,
  freeSystem.edge t .west = m.rowGlue →
    (∃ r : SourceRole, southMode r = m ∧ t = r.hookFirst) ∨
    ∃ g ∈ southGates, t = g.tile ∧ g.mode = m ∧ g.endpoint = false

def southProducerViewB (t : Nat) (V : TileView) : Bool := southModes.all fun m =>
  decide (V.labels.edge .west = m.rowGlue →
    ((sourceRoles.any (fun r => decide (southMode r = m ∧ t = r.hookFirst))) ||
     (southGates.any (fun g => decide (t = g.tile ∧ g.mode = m ∧ g.endpoint = false)))) = true)

theorem southProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : southProducerViewB t V = true) : SouthProducerSpec t := by
  intro m he
  have hm := of_decide_eq_true (List.all_eq_true.mp h m m.mem_modes)
  simp only [hV.labels] at hm
  rcases Bool.or_eq_true_iff.mp (hm he) with hs | hs
  · obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hs
    exact Or.inl ⟨r, of_decide_eq_true hr⟩
  · obtain ⟨g, hg, hr⟩ := List.any_eq_true.mp hs
    exact Or.inr ⟨g, hg, of_decide_eq_true hr⟩

theorem south_row_range (m : SouthMode) : 239 < m.rowGlue ∧ m.rowGlue < 1187 := by
  cases m <;> decide +kernel

theorem source_first_tile_bound (r : SourceRole) : r.hookFirst < 1549 := by
  cases r <;> decide +kernel

theorem source_first_address (r : SourceRole) :
    frozenAtomAddress r.hookFirst = some ⟨r.hookAtom, ⟨0, 0⟩⟩ := by
  cases r
  · exact frozenAtomAddress0262_eq
  · exact frozenAtomAddress0278_eq
  · exact frozenAtomAddress0318_eq
  · exact frozenAtomAddress0325_eq

'''
    save('FrozenSouthGateData', out)
    previous = 'FrozenSouthGateData'
    for chunk, start in enumerate(range(0, 1549, 128)):
        name = f'FrozenSouthProducers{chunk:02d}'
        out = source(['LogstarSquare.Generated.' + previous])
        for t in range(start, min(start + 128, 1549)):
            out += f'theorem southProducerSpec{t:04d} : SouthProducerSpec {t} :=\n'
            out += f'  southProducerSpec_of_view tv{t:04d}_valid (by decide +kernel)\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous])
    out = chunk_every(out, 'southProducerIDs', 'SouthProducerSpec', list(map(str, range(1549))),
                      [f'southProducerSpec{t:04d}' for t in range(1549)])
    out += '''theorem southProducerIDs_eq : southProducerIDs = List.range freeSystem.tiles.size := rfl

theorem frozen_south_producers (t : Nat) (ht : t < freeSystem.tiles.size) : SouthProducerSpec t := by
  have h : Every SouthProducerSpec (List.range freeSystem.tiles.size) :=
    Eq.mp (congrArg (Every SouthProducerSpec) southProducerIDs_eq) southProducerIDs_checked
  exact h.sound t (List.mem_range.mpr ht)
'''
    save('FrozenSouthProducers', out)


if __name__ == '__main__':
    main()

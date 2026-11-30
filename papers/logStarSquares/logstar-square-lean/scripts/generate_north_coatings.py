#!/usr/bin/env python3
"""Serialize the 258 north copy/paint gates and all physical producers."""
import json
from pathlib import Path
from generate_context_geometry_data import CASES
from generate_private_atoms import source, save, chunk_every

ROOT = Path(__file__).resolve().parents[1]


def main():
    inp = ROOT / 'certificates/inputs'
    sys = json.loads((inp / 'system_713.json').read_text())
    mapping = json.loads((ROOT / 'certificates/serialization_map.json').read_text())
    labs = {g: i for i, g in enumerate(mapping['glue_id_to_label'])}
    own = [t for t in sys['tiles'] if t['level'] > 0]
    names = {t['name'].split(':', 1)[1]: i for i, t in enumerate(own)}
    edges = [[labs[g] if g else 0 for g in t['edges']] for t in own]
    data = []
    for name, t in names.items():
        if t < 262 and ('_paint_' in name or '_copy_' in name):
            cname = name.split('_paint_')[0].split('_copy_')[0]
            case = next(c for c, s in CASES if s == cname)
            upper = cname.startswith(('A_BASIC', 'FINAL')) and '_paint_' in name
            lower = names[name.replace('_paint_', '_copy_')] if upper else t
        elif name.startswith('CHILD_READ_N_'):
            case, cname = next((c, s) for c, s in CASES if s + '_OUT_' in name)
            upper = name.startswith('CHILD_READ_N_PAINT_')
            lower = names[name.replace('_PAINT_', '_COPY_')] if upper else t
        else:
            continue
        host = edges[lower][2]
        data.append((t, case, upper, edges[t][2], host, host == 7, lower))
    data.sort()
    assert len(data) == 258
    out = source(['LogstarSquare.Generated.FrozenContextFaces'])
    out += 'open RawContext\n\n'
    out += '''structure NorthGate where
  tile : Nat
  context : Context
  upper : Bool
  substrate : Nat
  hostGlue : Nat
  endpoint : Bool
  lowerTile : Nat
  deriving DecidableEq, Repr, Inhabited

def NorthGate.rowGlue (g : NorthGate) : Nat :=
  if g.upper then g.context.info.row2 else g.context.info.row1

def NorthGateValid (g : NorthGate) : Prop :=
  g.tile < 1549 ∧
  freeSystem.edge g.tile .south = g.substrate ∧
  freeSystem.edge g.tile .east = g.rowGlue ∧
  frozenReaderB g.tile .south = true ∧
  frozenReaderB g.tile .east = true ∧
  (freeSystem.edge g.tile .west = g.rowGlue ↔ g.endpoint = false) ∧
  (g.endpoint = true ↔ g.hostGlue = 7) ∧
  (g.upper = false → g.hostGlue = g.substrate) ∧
  (g.upper = true → g.context.auxiliary = true ∧
    20 < g.substrate ∧ g.substrate < 1187 ∧ (g.substrate < 220 ∨ 239 < g.substrate)) ∧
  frozenAtomAddress g.tile = none

'''
    for t, context, upper, substrate, host, endpoint, lower in data:
        out += f'def northGate{t:04d} : NorthGate := ⟨{t}, .{context}, {str(upper).lower()}, {substrate}, {host}, {str(endpoint).lower()}, {lower}⟩\n'
        out += f'theorem northGate{t:04d}_valid : NorthGateValid northGate{t:04d} := by\n'
        out += '  refine ⟨by decide +kernel, rfl, rfl, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩\n'
        for d in ['south', 'east']:
            out += f'  · exact (frozenReaderB_iff {t} .{d}).mpr ((frozenReaderMask{t:04d}_valid .{d}).mpr rfl)\n'
        out += f'  · exact frozenAtomAddress{t:04d}_eq\n\n'
    out = chunk_every(out, 'northGates', 'NorthGateValid',
                      [f'northGate{t:04d}' for t, *_ in data], [f'northGate{t:04d}_valid' for t, *_ in data])
    out += '''theorem north_gate_valid (g : NorthGate) (hg : g ∈ northGates) : NorthGateValid g :=
  northGates_checked.sound g hg

theorem northGate_count : northGates.length = 258 := rfl

def NorthLowerLink (g b : NorthGate) : Prop :=
  b.upper = false ∧ b.tile = g.lowerTile ∧ b.context = g.context ∧
    b.hostGlue = g.hostGlue ∧ b.endpoint = g.endpoint

instance (g b : NorthGate) : Decidable (NorthLowerLink g b) := by
  unfold NorthLowerLink
  infer_instance

theorem north_gate_lower_link {g : NorthGate} (hg : g ∈ northGates) (hu : g.upper = true) :
    ∃ b ∈ northGates, NorthLowerLink g b := by
  have h : northGates.all (fun g => decide (g.upper = true →
      northGates.any (fun b => decide (NorthLowerLink g b)) = true)) = true := by decide +kernel
  obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp ((of_decide_eq_true (List.all_eq_true.mp h g hg)) hu)
  exact ⟨b, hb, of_decide_eq_true hc⟩

theorem north_gate_signature_unique {a b : NorthGate} (ha : a ∈ northGates) (hb : b ∈ northGates)
    (hc : a.context = b.context) (hu : a.upper = b.upper) (hg : a.hostGlue = b.hostGlue) :
    a.tile = b.tile := by
  have h : northGates.all (fun a => northGates.all (fun b => decide
      (a.context = b.context → a.upper = b.upper → a.hostGlue = b.hostGlue → a.tile = b.tile))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)) hc hu hg

def NorthProducerSpec (t : Nat) : Prop :=
  (∀ c : Context, freeSystem.edge t .west = c.info.row1 →
    t = c.info.h0 ∨ ∃ g ∈ northGates,
      t = g.tile ∧ g.context = c ∧ g.upper = false ∧ g.endpoint = false) ∧
  (∀ g ∈ northGates, g.upper = true → freeSystem.edge t .north = g.substrate → t = g.lowerTile)

def northProducerViewB (t : Nat) (V : TileView) : Bool :=
  (contexts.all fun c => decide (V.labels.edge .west = c.info.row1 →
    (t == c.info.h0 || northGates.any (fun g => decide
      (t = g.tile ∧ g.context = c ∧ g.upper = false ∧ g.endpoint = false))) = true)) &&
  (northGates.all fun g => decide (g.upper = true → V.labels.edge .north = g.substrate → t = g.lowerTile))

theorem northProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : northProducerViewB t V = true) : NorthProducerSpec t := by
  have hh := Bool.and_eq_true_iff.mp h
  constructor
  · intro c he
    have hc := of_decide_eq_true (List.all_eq_true.mp hh.1 c c.mem_contexts)
    simp only [hV.labels] at hc
    rcases Bool.or_eq_true_iff.mp (hc he) with hs | hs
    · exact Or.inl (by simpa only [beq_iff_eq] using hs)
    · obtain ⟨g, hg, hr⟩ := List.any_eq_true.mp hs
      exact Or.inr ⟨g, hg, of_decide_eq_true hr⟩
  · intro g hg
    simpa only [hV.labels] using of_decide_eq_true (List.all_eq_true.mp hh.2 g hg)

theorem north_row1_range (c : Context) : 239 < c.info.row1 ∧ c.info.row1 < 1187 := by
  cases c <;> decide +kernel

'''
    save('FrozenNorthGateData', out)
    previous = 'FrozenNorthGateData'
    for chunk, start in enumerate(range(0, 1549, 128)):
        name = f'FrozenNorthProducers{chunk:02d}'
        out = source(['LogstarSquare.Generated.' + previous])
        for t in range(start, min(start + 128, 1549)):
            out += f'theorem northProducerSpec{t:04d} : NorthProducerSpec {t} :=\n'
            out += f'  northProducerSpec_of_view tv{t:04d}_valid (by decide +kernel)\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous])
    out = chunk_every(out, 'northProducerIDs', 'NorthProducerSpec', list(map(str, range(1549))),
                      [f'northProducerSpec{t:04d}' for t in range(1549)])
    out += '''theorem northProducerIDs_eq : northProducerIDs = List.range freeSystem.tiles.size := rfl

theorem frozen_north_producers (t : Nat) (ht : t < freeSystem.tiles.size) : NorthProducerSpec t := by
  have h : Every NorthProducerSpec (List.range freeSystem.tiles.size) :=
    Eq.mp (congrArg (Every NorthProducerSpec) northProducerIDs_eq) northProducerIDs_checked
  exact h.sound t (List.mem_range.mpr ht)
'''
    save('FrozenNorthProducers', out)


if __name__ == '__main__':
    main()

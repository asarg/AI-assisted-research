#!/usr/bin/env python3
"""Export the converse physical incidence of every private bond endpoint."""
import json
from pathlib import Path

from generate_private_atoms import source, save, chunk_every, DIR

ROOT = Path(__file__).resolve().parents[1]


def main():
    system = json.loads((ROOT / 'certificates/inputs/system_713.json').read_text())
    ann = json.loads((ROOT / 'certificates/inputs/system_713_annotations.json').read_text())
    labels = json.loads((ROOT / 'certificates/serialization_map.json').read_text())['glue_id_to_label']
    glue = {g: i for i, g in enumerate(labels)}
    ids = {t['id']: i for i, t in enumerate(t for t in system['tiles'] if t['level'] > 0)}
    bonds = sorted((glue[b['glue']], b['endpoints']) for b in ann['private_incidences'])
    out = source(['LogstarSquare.Generated.FrozenPrivateFaces'])
    out += '''def FrozenBondPhysical (b : PrivateBond) : Prop :=
  freeSystem.edge b.first.tile b.dir = b.glue ∧
    freeSystem.edge b.second.tile b.dir.opposite = b.glue

'''
    for g, (a, b) in bonds:
        t, u, d, e = ids[a['tile_id']], ids[b['tile_id']], a['side'], b['side']
        out += f'theorem frozenPrivateBond{g:04d}_physical : FrozenBondPhysical frozenPrivateBond{g:04d} :=\n'
        out += f'  ⟨(tv{t:04d}_valid.labels .{DIR[d]}).symm, (tv{u:04d}_valid.labels .{DIR[e]}).symm⟩\n\n'
    out = chunk_every(out, 'frozenBondPhysicalList', 'FrozenBondPhysical',
                      [f'frozenPrivateBond{g:04d}' for g, _ in bonds],
                      [f'frozenPrivateBond{g:04d}_physical' for g, _ in bonds])
    out += '''theorem frozenBondPhysicalList_eq : frozenBondPhysicalList = frozenPrivateBonds := rfl

theorem frozen_bond_physical {g : Nat} {b : PrivateBond}
    (h : frozenBond g = some b) : FrozenBondPhysical b := by
  have hs : Every FrozenBondPhysical frozenPrivateBonds :=
    Eq.mp (congrArg (Every FrozenBondPhysical) frozenBondPhysicalList_eq)
      frozenBondPhysicalList_checked
  exact hs.sound b (List.mem_of_find?_eq_some h)

theorem frozen_bond_glue {g : Nat} {b : PrivateBond}
    (h : frozenBond g = some b) : b.glue = g := by
  have hb : (b.glue == g) = true :=
    List.find?_some (p := fun e : PrivateBond => e.glue == g) h
  exact beq_iff_eq.mp hb

/-- Every private label occurs at exactly its two listed physical endpoints.
The converse verifies that neither endpoint is merely annotation data. -/
theorem frozen_private_label_endpoints {g : Nat} {b : PrivateBond}
    (h : frozenBond g = some b) (t : Nat) (ht : t < freeSystem.tiles.size) (d : Dir) :
    freeSystem.edge t d = g ↔ b.Endpoint t d := by
  constructor
  · intro hg
    exact (frozen_private_faces t ht d).2 b (hg ▸ h)
  · intro he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (frozen_bond_physical h).1.trans (frozen_bond_glue h)
    · exact (frozen_bond_physical h).2.trans (frozen_bond_glue h)

/-- Every physically private tile face has an assigned canonical atom offset.
This is exhaustive over the complete physical palette. -/
theorem frozen_private_face_has_address (t : Nat) (ht : t < freeSystem.tiles.size)
    (d : Dir) (hp : frozenPrivate (freeSystem.edge t d) = true) :
    ∃ a, frozenAtomAddress t = some a := by
  unfold frozenPrivate at hp
  cases hb : frozenBond (freeSystem.edge t d) with
  | none => simp only [hb, Option.isSome_none, Bool.false_eq_true] at hp
  | some b =>
    rcases (frozen_private_faces t ht d).2 b hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨_, (frozen_bond_addresses hb).2.2.1⟩
    · exact ⟨_, (frozen_bond_addresses hb).2.2.2⟩
'''
    save('FrozenPrivateIncidence', out)


if __name__ == '__main__':
    main()

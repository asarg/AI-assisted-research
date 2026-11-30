#!/usr/bin/env python3
"""Propose exact inventory representatives for all full atom templates."""
import json
from pathlib import Path
from generate_closure_certificates import load_data
from generate_private_atoms import source, save, chunk_every

ROOT = Path(__file__).resolve().parents[1]
aa, _, _ = load_data()
inventory = {tuple(map(tuple, a)): i for i, a in enumerate(aa)}
system = json.loads((ROOT / 'certificates/inputs/system_713.json').read_text())
ann = json.loads((ROOT / 'certificates/inputs/system_713_annotations.json').read_text())
own = [t for t in system['tiles'] if t['level'] > 0]
ids = {t['id']: i for i, t in enumerate(own)}
out = source(['LogstarSquare.Generated.FrozenAtomTemplates',
              'LogstarSquare.Generated.FrozenViews'])
proofs = []
for atom in ann['private_atoms']:
    k = atom['atom_id']
    coords = [(xy[0], xy[1], ids[int(t)]) for t, xy in atom['coordinates'].items()]
    mx, my = min(x for x, _, _ in coords), min(y for _, y, _ in coords)
    normal = tuple(sorted((x-mx, y-my, t) for x, y, t in coords))
    i = inventory[normal]
    assert i >= 1549
    out += f'''theorem frozen_atom_inventory_{k:03d} : normalize (frozenAtom {k}).cells ∈ freeInventory := by
  have he : normalize (frozenAtom {k}).cells = asm{i:04d} := by decide +kernel
  rw [he]
  exact asm{i:04d}_mem

'''
    proofs.append(f'frozen_atom_inventory_{k:03d}')
out = chunk_every(out, 'frozenAtomInventoryIDs',
                  'fun k => normalize (frozenAtom k).cells ∈ freeInventory',
                  list(map(str, range(220))), proofs)
out += '''theorem frozen_atom_normalized_mem (k : Nat) (hk : k < 220) :
    normalize (frozenAtom k).cells ∈ freeInventory := by
  have h : Every (fun k => normalize (frozenAtom k).cells ∈ freeInventory) (List.range 220) := by
    exact frozenAtomInventoryIDs_checked
  exact h.sound k (List.mem_range.mpr hk)
'''
save('FrozenAtomInventory', out)

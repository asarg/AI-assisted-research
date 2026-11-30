#!/usr/bin/env python3
"""Check every literal tile against exact raw-east output producer roles."""
from generate_private_atoms import source, save, chunk_every


def main():
    out = source(['LogstarSquare.Generated.TileViews24', 'LogstarSquare.RawContext',
                  'LogstarSquare.LocalClosure'])
    out += 'open RawContext\n\n'
    out += '''def RawProducerSpec (t : Nat) : Prop := ∀ r : SourceRole,
  (freeSystem.edge t .south = r.southCorner → t = r.stopTile) ∧
  (freeSystem.edge t .east = r.eastCorner → t = r.stopTile) ∧
  (freeSystem.edge t .east = r.postBottom → t = r.hookFoot) ∧
  (freeSystem.edge t .north = r.postUp → t = r.hookShoulder ∨ t = r.postTile)

def rawProducersViewB (t : Nat) (V : TileView) : Bool := sourceRoles.all fun r => decide (
  (V.labels.edge .south = r.southCorner → t = r.stopTile) ∧
  (V.labels.edge .east = r.eastCorner → t = r.stopTile) ∧
  (V.labels.edge .east = r.postBottom → t = r.hookFoot) ∧
  (V.labels.edge .north = r.postUp → t = r.hookShoulder ∨ t = r.postTile))

theorem rawProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : rawProducersViewB t V = true) : RawProducerSpec t := by
  intro r
  have hr := of_decide_eq_true (List.all_eq_true.mp h r r.mem_roles)
  simpa only [hV.labels] using hr

'''
    save('FrozenRawProducerCommon', out)
    previous = 'FrozenRawProducerCommon'
    for chunk, start in enumerate(range(0, 1549, 128)):
        name = f'FrozenRawProducers{chunk:02d}'
        out = source(['LogstarSquare.Generated.' + previous])
        for t in range(start, min(start + 128, 1549)):
            out += f'theorem rawProducerSpec{t:04d} : RawProducerSpec {t} :=\n'
            out += f'  rawProducerSpec_of_view tv{t:04d}_valid (by decide +kernel)\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous, 'LogstarSquare.Generated.FrozenAtomTemplates'])
    out += 'open RawContext\n\n'
    out = chunk_every(out, 'rawProducerTileIDs', 'RawProducerSpec', list(map(str, range(1549))),
                      [f'rawProducerSpec{t:04d}' for t in range(1549)])
    out += '''theorem rawProducerTileIDs_eq : rawProducerTileIDs = List.range freeSystem.tiles.size := rfl

/-- Exhaustive physical producer classification, with no exposed-face test. -/
theorem frozen_raw_producers (t : Nat) (ht : t < freeSystem.tiles.size) : RawProducerSpec t := by
  have h : Every RawProducerSpec (List.range freeSystem.tiles.size) :=
    Eq.mp (congrArg (Every RawProducerSpec) rawProducerTileIDs_eq) rawProducerTileIDs_checked
  exact h.sound t (List.mem_range.mpr ht)

theorem frozen_source_hook_support₁ (r : SourceRole) :
    (frozenAtom r.hookAtom).support₁ = ⟨⟨0, 1⟩, .south, r.southCorner⟩ := by
  cases r <;> rfl

theorem frozen_source_hook_support₂ (r : SourceRole) :
    (frozenAtom r.hookAtom).support₂ = ⟨⟨0, 1⟩, .east, r.eastCorner⟩ := by
  cases r <;> rfl

theorem frozen_source_hook_cells (r : SourceRole) :
    (frozenAtom r.hookAtom).cells =
      [⟨⟨0, 0⟩, r.hookFirst⟩, ⟨⟨1, 0⟩, r.hookFoot⟩, ⟨⟨1, 1⟩, r.hookShoulder⟩] := by
  cases r <;> rfl

theorem frozen_source_foot_address (r : SourceRole) :
    frozenAtomAddress r.hookFoot = some ⟨r.hookAtom, ⟨1, 0⟩⟩ := by
  cases r with
  | basic => exact frozenAtomAddress0263_eq
  | cap => exact frozenAtomAddress0279_eq
  | green => exact frozenAtomAddress0319_eq
  | red => exact frozenAtomAddress0326_eq

theorem frozen_source_shoulder_address (r : SourceRole) :
    frozenAtomAddress r.hookShoulder = some ⟨r.hookAtom, ⟨1, 1⟩⟩ := by
  cases r with
  | basic => exact frozenAtomAddress0264_eq
  | cap => exact frozenAtomAddress0280_eq
  | green => exact frozenAtomAddress0320_eq
  | red => exact frozenAtomAddress0327_eq

theorem frozen_seed_starter_support₁ (r : SeedRole) :
    (frozenAtom r.starterAtom).support₁ = ⟨⟨-1, 0⟩, .east, r.sourceRole.postBottom⟩ := by
  cases r <;> rfl

theorem frozen_seed_starter_support₂ (r : SeedRole) :
    (frozenAtom r.starterAtom).support₂ = ⟨⟨-1, 1⟩, .east, 120⟩ := by
  cases r <;> rfl

theorem frozen_seed_starter_cells (r : SeedRole) :
    (frozenAtom r.starterAtom).cells =
      [⟨⟨0, 0⟩, (match r with | .forward => 323 | .reverse => 330)⟩,
       ⟨⟨0, 1⟩, (match r with | .forward => 324 | .reverse => 331)⟩] := by
  cases r <;> rfl

theorem source_hook_atom_bound (r : SourceRole) : r.hookAtom < 220 := by cases r <;> decide +kernel
theorem seed_starter_atom_bound (r : SeedRole) : r.starterAtom < 220 := by cases r <;> decide +kernel
theorem source_foot_tile_bound (r : SourceRole) : r.hookFoot < 1549 := by cases r <;> decide +kernel
theorem source_shoulder_tile_bound (r : SourceRole) : r.hookShoulder < 1549 := by cases r <;> decide +kernel

theorem source_south_label_range (r : SourceRole) :
    20 < r.southCorner ∧ r.southCorner < 220 := by cases r <;> decide +kernel
theorem source_east_label_range (r : SourceRole) :
    20 < r.eastCorner ∧ r.eastCorner < 220 := by cases r <;> decide +kernel
theorem source_foot_label_range (r : SourceRole) :
    20 < r.postBottom ∧ r.postBottom < 220 := by cases r <;> decide +kernel
theorem source_up_label_range (r : SourceRole) :
    239 < r.postUp ∧ r.postUp < 1187 := by cases r <;> decide +kernel
'''
    save('FrozenRawContextProducers', out)


if __name__ == '__main__':
    main()

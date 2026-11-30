#!/usr/bin/env python3
"""Generate definitional and cached-reader facts for the 8 literal contexts."""
import json
from pathlib import Path
from generate_context_geometry_data import CASES
from generate_private_atoms import source, save

ROOT = Path(__file__).resolve().parents[1]


def main():
    sys = json.loads((ROOT / 'certificates/inputs/system_713.json').read_text())
    own = [t for t in sys['tiles'] if t['level'] > 0]
    names = {t['name'].split(':', 1)[1]: i for i, t in enumerate(own)}
    out = source(['LogstarSquare.ContextData', 'LogstarSquare.Generated.FrozenAtomTemplates',
                  'LogstarSquare.Generated.FrozenAtomReaderViews12'])
    out += 'open RawContext\n\n'
    for field in ('gate', 'wire', 'wireTop', 'h0', 'h1', 'h2', 'j0', 'j1', 'j2', 'starter2'):
        out += f'theorem context_{field}_bound (c : Context) : c.info.{field} < 1549 := by cases c <;> decide +kernel\n'
    for field in ('hookAtom', 'secondAtom'):
        out += f'theorem context_{field}_bound (c : Context) : c.info.{field} < 220 := by cases c <;> decide +kernel\n'
    out += '\n'
    for field in ('wireGlue', 'turnN', 'turnE'):
        out += f'theorem context_{field}_range (c : Context) : 239 < c.info.{field} ∧ c.info.{field} < 1187 := by cases c <;> decide +kernel\n'
    for field in ('turn2N', 'turn2E', 'supStart', 'row2Start'):
        out += f'theorem context_{field}_range (c : Context) (ha : c.auxiliary = true) : 239 < c.info.{field} ∧ c.info.{field} < 1187 := by cases c <;> cases ha <;> decide +kernel\n'
    out += '\n'
    for field, tail in [('gate', 'gate'), ('wire', 'wire'), ('wireTop', 'wire_top'), ('starter2', 'starter2')]:
        aux = field == 'starter2'
        premise = ' (ha : c.auxiliary = true)' if aux else ''
        for d in (('south', 'east') if aux else ('south', 'west')):
            out += f'theorem context_{field}_{d}_reader (c : Context){premise} :\n'
            out += f'    frozenReaderB c.info.{field} .{d} = true := by\n'
            out += '  rw [frozenReaderB_iff]\n  cases c\n'
            for case, name in CASES:
                if aux and not name.startswith(('A_BASIC', 'FINAL')):
                    out += f'  · cases ha\n'
                else:
                    t = names[name + '_' + tail]
                    out += f'  · exact (frozenReaderMask{t:04d}_valid .{d}).mpr rfl\n'
            out += '\n'
    facts = [
        ('context_gate_west', 'freeSystem.edge c.info.gate .west = c.role.postBottom'),
        ('context_gate_south', 'freeSystem.edge c.info.gate .south = c.info.incoming'),
        ('context_wire_south', 'freeSystem.edge c.info.wire .south = c.info.wireGlue'),
        ('context_wire_west', 'freeSystem.edge c.info.wire .west = 120'),
        ('context_wireTop_south', 'freeSystem.edge c.info.wireTop .south = c.info.wireGlue'),
        ('context_wireTop_west', 'freeSystem.edge c.info.wireTop .west = c.info.postTop'),
        ('context_hook_support₁', '(frozenAtom c.info.hookAtom).support₁ = ⟨⟨0, -1⟩, .north, c.info.turnN⟩'),
        ('context_hook_support₂', '(frozenAtom c.info.hookAtom).support₂ = ⟨⟨0, -1⟩, .east, c.info.turnE⟩'),
        ('context_hook_cells', '(frozenAtom c.info.hookAtom).cells = [⟨⟨0, 0⟩, c.info.h0⟩, ⟨⟨1, 0⟩, c.info.h1⟩, ⟨⟨1, -1⟩, c.info.h2⟩]'),
    ]
    for name, prop in facts:
        out += f'theorem {name} (c : Context) :\n    {prop} := by cases c <;> rfl\n\n'
    for field, xy in [('h0', '0, 0'), ('h1', '1, 0'), ('h2', '1, -1')]:
        out += f'theorem context_{field}_address (c : Context) :\n    frozenAtomAddress c.info.{field} = some ⟨c.info.hookAtom, ⟨{xy}⟩⟩ := by\n  cases c\n'
        for case, name in CASES:
            t = names[name + '_' + field]
            out += f'  · exact frozenAtomAddress{t:04d}_eq\n'
        out += '\n'
    facts = [
        ('context_second_support₁', '(frozenAtom c.info.secondAtom).support₁ = ⟨⟨0, -1⟩, .north, c.info.turn2N⟩'),
        ('context_second_support₂', '(frozenAtom c.info.secondAtom).support₂ = ⟨⟨0, -1⟩, .east, c.info.turn2E⟩'),
        ('context_second_cells', '(frozenAtom c.info.secondAtom).cells = [⟨⟨0, 0⟩, c.info.j0⟩, ⟨⟨1, 0⟩, c.info.j1⟩, ⟨⟨1, -1⟩, c.info.j2⟩]'),
        ('context_starter2_south', 'freeSystem.edge c.info.starter2 .south = c.info.supStart'),
        ('context_starter2_east', 'freeSystem.edge c.info.starter2 .east = c.info.row2Start'),
    ]
    for name, prop in facts:
        out += f'theorem {name} (c : Context) (ha : c.auxiliary = true) :\n    {prop} := by cases c <;> cases ha <;> rfl\n\n'
    for field, xy in [('j0', '0, 0'), ('j1', '1, 0'), ('j2', '1, -1')]:
        out += f'theorem context_{field}_address (c : Context) (ha : c.auxiliary = true) :\n    frozenAtomAddress c.info.{field} = some ⟨c.info.secondAtom, ⟨{xy}⟩⟩ := by\n  cases c\n'
        for case, name in CASES:
            if not name.startswith(('A_BASIC', 'FINAL')):
                out += '  · cases ha\n'
            else:
                t = names[name + '_' + field]
                out += f'  · exact frozenAtomAddress{t:04d}_eq\n'
        out += '\n'
    out += '''theorem seed_lower_bound (r : SeedRole) : r.lower < 1549 := by cases r <;> decide +kernel
theorem seed_upper_bound (r : SeedRole) : r.upper < 1549 := by cases r <;> decide +kernel

theorem seed_lower_address (r : SeedRole) : frozenAtomAddress r.lower = some ⟨r.starterAtom, ⟨0, 0⟩⟩ := by
  cases r
  · exact frozenAtomAddress0323_eq
  · exact frozenAtomAddress0330_eq

theorem seed_upper_address (r : SeedRole) : frozenAtomAddress r.upper = some ⟨r.starterAtom, ⟨0, 1⟩⟩ := by
  cases r
  · exact frozenAtomAddress0324_eq
  · exact frozenAtomAddress0331_eq

theorem context_postTop_range (c : Context) : 20 < c.info.postTop ∧ c.info.postTop < 220 := by
  cases c <;> decide +kernel

'''
    save('FrozenContextFaces', out)


if __name__ == '__main__':
    main()

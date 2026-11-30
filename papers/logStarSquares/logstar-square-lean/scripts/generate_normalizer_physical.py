#!/usr/bin/env python3
"""Serialize the normalizer's primitive/atom correspondence; Lean checks it."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
geometry = (root / 'LogstarSquare/NormalizerGeometry.lean').read_text()
literal = (root / 'LogstarSquare/NormalizerLiteral.lean').read_text()
cell_block = geometry.split('def cells : Primitive → List (Kind × Pos)\n')[1].split('\ndef support1')[0]
reader_block = literal.split('def readerDirs : Kind → List Dir\n')[1].split('\ntheorem literal_reader_roles')[0]
id_block = literal.split('def tileId : Kind → Nat\n')[1].split('\ndef tile :')[0]
ids = dict((k, int(v)) for k, v in re.findall(r'\| \.(\w+) => (\d+)', id_block))
readers = dict((k, re.findall(r'\.(\w+)', v)) for k, v in re.findall(r'\| \.(\w+) => \[([^\]]*)\]', reader_block))
primitive = {}
offset = {}
for name, body in re.findall(r'\| \.(\w+) => \[([^\n]+)\]', cell_block):
    for k, x, y in re.findall(r'\(\.(\w+), ⟨(-?\d+), (-?\d+)⟩\)', body):
        primitive[k] = name
        offset[k] = (int(x), int(y))
assert len(primitive) == 52
atoms = {'f_nw':207, 'f_header_end':208, 'r_nw':209, 'r_header_end':210, 'detector':211}

out = ['''import LogstarSquare.NormalizerGeometry
import LogstarSquare.CompilerAtomTransport

/-!
# Physical normalizer primitive correspondence

Every literal normalizer tile is connected to its actual private atom or its
two actual singleton readers. The generic theorem below obtains both support
ports from physical reader saturation and typed atom ownership in the real
compiler, including cells that themselves have no readers.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace LogstarSquare.NormalizerGeometry
open Ports Generated PrivateAtoms Compiler ReaderAttachment

def containingPrimitive : Kind → Primitive''']
out += [f'  | .{k} => .{primitive[k]}' for k in ids]
out += ['', 'def primitiveOffset : Kind → Pos']
out += [f'  | .{k} => ⟨{offset[k][0]}, {offset[k][1]}⟩' for k in ids]
out += ['', 'def privateAtom : Kind → Option Nat']
out += [f'  | .{k} => some {atoms[primitive[k]]}' for k in ids if primitive[k] in atoms]
out += ['  | _ => none', '', 'def firstReader : Kind → Dir']
out += [f'  | .{k} => .{readers[k][0]}' for k in ids if primitive[k] not in atoms]
out += ['  | _ => .north', '', 'def secondReader : Kind → Dir']
out += [f'  | .{k} => .{readers[k][1]}' for k in ids if primitive[k] not in atoms]
out += ['  | _ => .north', '', '''theorem primitive_templates_exhaustive (k : Kind) :
    (k, primitiveOffset k) ∈ cells (containingPrimitive k) := by
  cases k <;> simp [primitiveOffset, containingPrimitive, cells]

theorem primitive_physical_reader_support {g : Primitive} {z : Kind × Pos}
    (hz : z ∈ cells g) {d : Dir} (hd : frozenReader (tileId z.1) d) :
    supportPort freeSystem ⟨z.2, tileId z.1⟩ d ∈ [support1 g, support2 g] := by
  rw [← primitive_reader_ports]
  apply List.mem_flatMap.mpr
  refine ⟨z, hz, List.mem_map.mpr ⟨d, (literal_reader_roles z.1 d).mp hd, ?_⟩⟩
  simp only [supportPort, literal_tile]

theorem physical_classification (k : Kind) :
    match privateAtom k with
    | some a => a < 220 ∧
        frozenAtomAddress (tileId k) = some ⟨a, primitiveOffset k⟩ ∧
        (frozenAtom a).support₁ = support1 (containingPrimitive k) ∧
        (frozenAtom a).support₂ = support2 (containingPrimitive k)
    | none => primitiveOffset k = ⟨0, 0⟩ ∧
        frozenReader (tileId k) (firstReader k) ∧
        frozenReader (tileId k) (secondReader k) ∧
        supportPort freeSystem ⟨⟨0, 0⟩, tileId k⟩ (firstReader k) =
          support1 (containingPrimitive k) ∧
        supportPort freeSystem ⟨⟨0, 0⟩, tileId k⟩ (secondReader k) =
          support2 (containingPrimitive k) := by
  cases k with''']
for k, tile_id in ids.items():
    out += [f'  | {k} =>']
    if primitive[k] in atoms:
        a = atoms[primitive[k]]
        out += [f'      simp only [privateAtom, tileId, frozenAtomAddress{tile_id:04d}_eq, frozenAtom{a:03d}_eq]',
                f'      decide +kernel']
    else:
        out += ['      simp only [privateAtom, literal_reader_roles, supportPort, literal_tile]',
                '      decide +kernel']
out += ['', 'end LogstarSquare.NormalizerGeometry', '']
(root / 'LogstarSquare/NormalizerPhysical.lean').write_text('\n'.join(out))

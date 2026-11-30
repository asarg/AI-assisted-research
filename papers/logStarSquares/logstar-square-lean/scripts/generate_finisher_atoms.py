#!/usr/bin/env python3
"""Serialize the exact correspondence between finisher gates and private atoms."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
geometry = (root/'LogstarSquare/FinisherGeometry.lean').read_text()
physical = (root/'LogstarSquare/FinisherPhysical.lean').read_text()
cells_text = geometry.split('def cells : Primitive → List (Kind × Pos)\n')[1].split('\ndef support1')[0]
reader_text = physical.split('def readerDirs : Kind → List Dir\n')[1].split('\n/--')[0]
id_text = geometry.split('def tileId : Kind → Nat\n')[1].split('\ndef tile :')[0]
ids = {k:int(t) for k,t in re.findall(r'\| \.(\w+) => (\d+)',id_text)}
readers = {k:re.findall(r'\.(\w+)',ds) for k,ds in re.findall(r'\| \.(\w+) => \[([^\]]*)\]',reader_text)}
atom_ids = dict(zip(['eNormal','eTerminal','nNormal','nTerminal','frameNE','frameSE','frameSW','frameNW'],range(212,220)))
primitive={};offset={};delta={}
for g,cs in re.findall(r'\| \.(\w+) => \[([^\n]+)\]',cells_text):
    zs = [(k,int(x),int(y)) for k,x,y in re.findall(r'\(\.(\w+), ⟨(-?\d+), (-?\d+)⟩\)',cs)]
    for k,x,y in zs:
        primitive[k]=g;offset[k]=(x,y);delta[k]=(zs[0][1],zs[0][2])
assert len(ids)==len(primitive)==34
out=['''import LogstarSquare.FinisherPhysical
import LogstarSquare.CompilerAtomTransport

/-!
# Exact finisher private-atom origins

The geometric templates use nonnegative coordinates. The literal private
atoms use their own distinguished endpoint as origin. This file checks the
translation between those conventions for every cell, including input-free
endpoint tiles. All identities are checked against the actual palette.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace LogstarSquare.FinisherGeometry
open Generated Ports PrivateAtoms Compiler ReaderAttachment

def primitiveOffset : Kind → Pos''']
out += [f'  | .{k} => ⟨{offset[k][0]}, {offset[k][1]}⟩' for k in ids]
out += ['', 'def atomOriginShift : Kind → Pos']
out += [f'  | .{k} => ⟨{delta[k][0]}, {delta[k][1]}⟩' for k in ids]
out += ['', 'def privateAtom : Kind → Option Nat']
out += [f'  | .{k} => some {atom_ids[primitive[k]]}' for k in ids if primitive[k] in atom_ids]
out += ['  | _ => none', '', 'def firstReader : Kind → Dir']
out += [f'  | .{k} => .{readers[k][0]}' for k in ids if primitive[k] not in atom_ids]
out += ['  | _ => .north', '', 'def secondReader : Kind → Dir']
out += [f'  | .{k} => .{readers[k][1]}' for k in ids if primitive[k] not in atom_ids]
out += ['  | _ => .north', '', '''theorem primitive_offset_mem (k : Kind) :
    (k, primitiveOffset k) ∈ cells (containingPrimitive k) := by
  cases k <;> simp [primitiveOffset, containingPrimitive, cells]

theorem physical_classification (k : Kind) :
    match privateAtom k with
    | some a => a < 220 ∧
        frozenAtomAddress (tileId k) =
          some ⟨a, (primitiveOffset k).sub (atomOriginShift k)⟩ ∧
        (frozenAtom a).support₁.translate (atomOriginShift k) = support1 (containingPrimitive k) ∧
        (frozenAtom a).support₂.translate (atomOriginShift k) = support2 (containingPrimitive k)
    | none => primitiveOffset k = ⟨0, 0⟩ ∧
        frozenReader (tileId k) (firstReader k) ∧
        frozenReader (tileId k) (secondReader k) ∧
        supportPort freeSystem ⟨⟨0, 0⟩, tileId k⟩ (firstReader k) = support1 (containingPrimitive k) ∧
        supportPort freeSystem ⟨⟨0, 0⟩, tileId k⟩ (secondReader k) = support2 (containingPrimitive k) := by
  cases k with''']
for k,t in ids.items():
    out += [f'  | {k} =>']
    if primitive[k] in atom_ids:
        a=atom_ids[primitive[k]]
        out += [f'      simp only [privateAtom, tileId, frozenAtomAddress{t:04d}_eq, frozenAtom{a:03d}_eq]', '      decide +kernel']
    else:
        out += ['      simp only [privateAtom, literal_reader_roles, supportPort, literal_tile]', '      decide +kernel']
out+=['','end LogstarSquare.FinisherGeometry','']
(root/'LogstarSquare/FinisherAtoms.lean').write_text('\n'.join(out))

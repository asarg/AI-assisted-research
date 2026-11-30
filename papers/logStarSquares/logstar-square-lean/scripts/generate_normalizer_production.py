#!/usr/bin/env python3
"""Serialize literal whole normalizer components; Lean checks every certificate."""
from pathlib import Path
import re
from generate_closure_certificates import load_data

root=Path(__file__).resolve().parents[1]
aa,_,_=load_data()
geometry=(root/'LogstarSquare/NormalizerLiteral.lean').read_text()+(root/'LogstarSquare/NormalizerGeometry.lean').read_text()
ids={k:int(t) for k,t in re.findall(r'\| \.(\w+) => (\d+)',geometry.split('def tileId :')[1].split('def tile :')[0])}
ct=geometry.split('def cells : Primitive → List (Kind × Pos)\n')[1].split('\ndef support1')[0]
entries=[]
for g,cs in re.findall(r'\| \.(\w+) => \[([^\n]+)\]',ct):
    zs=[(int(x),int(y),ids[k]) for k,x,y in re.findall(r'\(\.(\w+), ⟨(-?\d+), (-?\d+)⟩\)',cs)]
    dx=min(x for x,y,t in zs);dy=min(y for x,y,t in zs)
    normalized={(x-dx,y-dy,t) for x,y,t in zs}
    found=[i for i,a in enumerate(aa) if set(a)==normalized]
    assert len(found)==1,(g,found)
    entries.append((g,found[0],dx,dy))

out=['''import LogstarSquare.NormalizerPhysical
import LogstarSquare.CompilerAtomTransport
import LogstarSquare.CompilerBaseFree
import LogstarSquare.GeometricSemantics

/-!
# Literal normalizer components are actually producible

Every whole private atom and every singleton primitive is identified with
one entry of the independently proved free inventory. The actual full-system
production is transported at the chosen level and at the actual temperature.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace LogstarSquare.NormalizerGeometry
open Generated Compiler GeometricSemantics TileEmbedding AssemblyOrder

def primitiveAssembly (ids : Kind → Nat) (g : Primitive) (o : Pos) : Assembly :=
  (cells g).map (fun z => ⟨z.2.add o,ids z.1⟩)

def canonicalPrimitive : Primitive → Assembly''']
out += [f'  | .{g} => asm{i:04d}' for g,i,dx,dy in entries]
out += ['','def canonicalOrigin : Primitive → Pos']
out += [f'  | .{g} => ⟨{dx},{dy}⟩' for g,i,dx,dy in entries]
out += ['','theorem canonicalPrimitive_mem (g : Primitive) : canonicalPrimitive g ∈ freeInventory := by','  cases g with']
for g,i,dx,dy in entries:
    out += [f'  | {g} => exact List.mem_of_getElem? (show freeInventory[{i}]? = some asm{i:04d} from rfl)']
out += ['','theorem canonicalPrimitive_perm (g : Primitive) :','    (translate (canonicalOrigin g) (canonicalPrimitive g)).Perm (primitiveAssembly tileId g Pos.zero) := by','  cases g <;> decide +kernel']
out += ['''
theorem primitiveAssembly_translate (ids : Kind → Nat) (g : Primitive) (o : Pos) :
    translate o (primitiveAssembly ids g Pos.zero) = primitiveAssembly ids g o := by
  simp only [primitiveAssembly,translate,List.map_map,Function.comp_def,translateCell,Pos.add_zero]

theorem primitiveAssembly_shift (ids : Kind → Nat) (g : Primitive) (o : Pos) (off : Nat) :
    shift off (primitiveAssembly ids g o) = primitiveAssembly (fun k => ids k + off) g o := by
  simp only [shift,shiftCell,primitiveAssembly,List.map_map,Function.comp_def]

theorem fullCompiler_normalizer_primitive_realizable {n s j : Nat}
    (hj : j < levelCount n) (htau : 16*n ≤ 2*s) (g : Primitive) (o : Pos) :
    Realizable (fullCompilerSystem n s)
      (primitiveAssembly (fun k => tileId k + atomTileOffset n j) g o) := by
  let F := shift (atomTileOffset n j) (canonicalPrimitive g)
  have hF : Producible (fullCompilerSystem n s) F := by
    apply ((fullCompilerSystem_base_free_exact htau F).mpr ?_).1
    refine ⟨j,hj,canonicalPrimitive g,canonicalPrimitive_mem g,?_⟩
    simp only [F,atomTileOffset,stackOffset,baseTiles_size,Nat.add_comm]
  have hp := (canonicalPrimitive_perm g).map (shiftCell (atomTileOffset n j))
  change (shift (atomTileOffset n j) (translate (canonicalOrigin g) (canonicalPrimitive g))).Perm
    (shift (atomTileOffset n j) (primitiveAssembly tileId g Pos.zero)) at hp
  rw [shift_translate,primitiveAssembly_shift] at hp
  have hR := ((Realizable.of_producible hF).translate (canonicalOrigin g)).perm hp
  rw [← primitiveAssembly_translate]
  exact hR.translate o

end LogstarSquare.NormalizerGeometry
''']
(root/'LogstarSquare/NormalizerPrimitiveProduction.lean').write_text('\n'.join(out))
print(f'Generated {len(entries)} exact whole-primitive certificates.')

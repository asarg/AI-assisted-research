#!/usr/bin/env python3
"""Emit explicit uniform normalizer dependency cases, checked by Lean."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]
geometry=(root/'LogstarSquare/NormalizerGeometry.lean').read_text()
ct=geometry.split('def cells : Primitive → List (Kind × Pos)\n')[1].split('\ndef support1')[0]
cs={g:[(k,int(x),int(y)) for k,x,y in re.findall(r'\(\.(\w+), ⟨(-?\d+), (-?\d+)⟩\)',v)]
    for g,v in re.findall(r'\| \.(\w+) => \[([^\n]+)\]',ct)}
out=['''import LogstarSquare.NormalizerPhysical
import LogstarSquare.NormalizerUniqueness

/-!
# Whole-primitive normalizer phases and acyclic physical dependencies

The two columns normalize independently, join on their literal J endpoints,
and only then grow the detector and top arms. Rank is assigned to full
private atoms. Every physically positioned normalizer support from the same
phase comes from a strictly earlier whole primitive.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

namespace LogstarSquare.NormalizerGeometry
open Ports

inductive Phase where | f | r | joined deriving DecidableEq, BEq, Repr

def phase : Primitive → Phase''']
out += [f'  | .{g} => .'+('f' if g.startswith('f_') else 'r' if g.startswith('r_') else 'joined') for g in cs]
out += ['','def Located (P : Layout) (g : Primitive) (o : Pos) : Prop :=','  match g with']
out += [f'  | .{g} => '+' ∧ '.join(f'Occurs P .{k} (o.x+({x})) (o.y+({y}))' for k,x,y in zs) for g,zs in cs.items()]
out += ['','def constructionRank (P : Layout) (g : Primitive) (o : Pos) : Int :=','  let N := P.W+P.H','  match g with']
for g in cs:
    rel='o.x' if not g.startswith('r_') else '(o.x-P.W-5)'
    if g in ['f_nw','r_nw']:rank='0'
    elif 'header' in g:rank=f'10*N+{rel}'
    elif g.startswith(('f_left_','r_left_')):rank='10*N+P.H-o.y'
    elif 'fill' in g:rank=f'20*N+3*(P.H-o.y)+{rel}-P.W'
    elif g=='detector':rank='40*N'
    elif g in ['post_left','post_left_end']:rank='50*N-o.x'
    else:rank='50*N+o.x'
    out.append(f'  | .{g} => {rank}')
out += ['''
theorem located_cells {P : Layout} (g : Primitive) (o : Pos) (h : Located P g o) :
    ∀ z ∈ cells g, Occurs P z.1 (z.2.add o).x (z.2.add o).y := by
  cases g <;> simpa only [Located,cells,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,Pos.add,Int.add_comm] using h

theorem located_of_occurs {P : Layout} (k : Kind) (p : Pos)
    (h : Occurs P k p.x p.y) : Located P (containingPrimitive k) (p.sub (primitiveOffset k)) := by
  cases k <;> simp only [Occurs] at h <;>
    simp only [containingPrimitive,primitiveOffset,Located,Occurs,Pos.sub,
      Int.sub_zero,Int.add_zero,Int.zero_add] <;> omega

theorem primitive_offset_mem (k : Kind) : (k,primitiveOffset k) ∈ cells (containingPrimitive k) := by
  cases k <;> simp [primitiveOffset,containingPrimitive,cells]

theorem primitive_owner (g : Primitive) (o : Pos) (z : Kind × Pos) (hz : z ∈ cells g) :
    containingPrimitive z.1 = g ∧ (z.2.add o).sub (primitiveOffset z.1) = o := by
  rcases o with ⟨ox,oy⟩
  cases g <;> simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hz <;>
    rcases hz with rfl | rfl | rfl <;>
    simp [containingPrimitive,primitiveOffset,Pos.add,Pos.sub,Pos.mk.injEq] <;> omega

theorem located_origin_bounds {P : Layout} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (g : Primitive) (o : Pos) (h : Located P g o) :
    -1 ≤ o.x ∧ o.x ≤ 2*P.W+8 ∧ 0 ≤ o.y ∧ o.y ≤ P.H+1 := by
  cases g <;> simp only [Located,Occurs] at h <;> omega
''']
for idx in [1,2]:
    out += [f'''theorem support{idx}_earlier {{P : Layout}} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (hTop : ∀ d, P.hull d (P.H-1)=2)
    (g : Primitive) (o : Pos) (h : Located P g o) (k : Kind)
    (hk : Occurs P k ((support{idx} g).pos.add o).x ((support{idx} g).pos.add o).y) :
    (tile k).edge (support{idx} g).dir = (support{idx} g).glue ∧
    constructionRank P (containingPrimitive k)
      (((support{idx} g).pos.add o).sub (primitiveOffset k)) < constructionRank P g o := by
  have hf0 : o.y=P.H-1 → P.hull .f o.y=2 := fun he => he ▸ hTop .f
  have hr0 : o.y=P.H-1 → P.hull .r o.y=2 := fun he => he ▸ hTop .r
  have hf1 : -1+o.y=P.H-1 → P.hull .f (-1+o.y)=2 := fun he => he ▸ hTop .f
  have hr1 : -1+o.y=P.H-1 → P.hull .r (-1+o.y)=2 := fun he => he ▸ hTop .r
  cases g <;> cases k <;>
    simp only [Located,Occurs,support{idx},Pos.add,Int.add_zero,Int.zero_add] at h hk <;>
    simp only [tile,Tile.edge,support{idx},constructionRank,containingPrimitive,primitiveOffset,
      Pos.add,Pos.sub,true_and] <;> omega
''']
out+=['''theorem support_earlier {P : Layout} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (hTop : ∀ d, P.hull d (P.H-1)=2)
    (g : Primitive) (o : Pos) (h : Located P g o) (p : Port)
    (hp : p ∈ [support1 g,support2 g]) (k : Kind)
    (hk : Occurs P k (p.pos.add o).x (p.pos.add o).y) :
    (tile k).edge p.dir = p.glue ∧
    constructionRank P (containingPrimitive k) ((p.pos.add o).sub (primitiveOffset k)) < constructionRank P g o := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact support1_earlier hW hH hTop g o h k hk
  · exact support2_earlier hW hH hTop g o h k hk

end LogstarSquare.NormalizerGeometry
''']
(root/'LogstarSquare/NormalizerDependencies.lean').write_text('\n'.join(out))
print(f'Generated {len(cs)} normalizer primitive families.')

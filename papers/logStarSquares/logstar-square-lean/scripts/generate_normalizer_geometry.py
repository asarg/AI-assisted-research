#!/usr/bin/env python3
"""Emit literal normalizer templates and uniform symbolic geometry proofs.

The script is an untrusted serializer. Every literal edge, reader role,
primitive support, and parametric implication is checked by Lean.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
mapping = json.loads((ROOT / 'certificates/serialization_map.json').read_text())
system = json.loads((ROOT / 'certificates/inputs/system_713.json').read_text())
glues = {label: i for i, label in enumerate(mapping['glue_id_to_label'])}
tiles = system['tiles'][1544:1596]
assert len(tiles) == 52

def name(t):
    return t['name'].split('NORM_')[1].lower()

kinds = [name(t) for t in tiles]
edges = {name(t): [glues[g] if g else 0 for g in t['edges']] for t in tiles}
directions = ['north', 'east', 'south', 'west']
steps = [(0, 1), (1, 0), (0, -1), (-1, 0)]
opposites = ['south', 'west', 'north', 'east']

reader = {}
for k in kinds:
    if k.endswith('_nw_l'): r = ['east']
    elif k.endswith('_nw_u') or k.endswith('_header_end_right'): r = []
    elif k.endswith('_nw_r'): r = ['south']
    elif '_header_' in k: r = ['south', 'west']
    elif '_left_' in k and not k.startswith('post_'): r = ['north', 'east']
    elif '_fill_' in k: r = ['north', 'west']
    elif k.startswith('detector_'): r = ['south']
    elif k.startswith('post_left'): r = ['east', 'south']
    elif k.startswith('post_right'): r = ['south', 'west']
    else: raise ValueError(k)
    reader[k] = r

primitives = {}
for d in ['f', 'r']:
    primitives[d+'_nw'] = [(d+'_nw_l',0,0),(d+'_nw_u',0,1),(d+'_nw_r',1,1)]
    for k in kinds:
        if not k.startswith(d+'_') or '_nw_' in k or k.endswith('_header_end_right'):
            continue
        if k.endswith('_header_end_left'):
            primitives[d+'_header_end'] = [(k,0,0),(d+'_header_end_right',1,0)]
        else:
            primitives[k] = [(k,0,0)]
primitives['detector'] = [('detector_f',0,0),('detector_r',1,0)]
for k in ['post_left','post_left_end','post_right','post_right_end']:
    primitives[k] = [(k,0,0)]
assert len(primitives) == 45

occ = {}
for d in ['f', 'r']:
    x = 'x' if d == 'f' else '(x - P.W - 5)'
    def put(t, f): occ[d+'_'+t] = f.replace('X',x)
    put('nw_l','X = -1 ∧ y = P.H - 1')
    put('nw_u','X = -1 ∧ y = P.H')
    put('nw_r','X = 0 ∧ y = P.H')
    put('header_payload','1 ≤ X ∧ X < P.W ∧ y = P.H')
    put('header_0','X = P.W ∧ y = P.H')
    put('header_1','X = P.W + 1 ∧ y = P.H')
    put('header_end_left','X = P.W + 2 ∧ y = P.H')
    put('header_end_right','X = P.W + 3 ∧ y = P.H')
    for j, g in enumerate([190,18,19,20,10,9]):
        put('left_'+str(j),f'X = -1 ∧ 1 ≤ y ∧ y ≤ P.H - 2 ∧ P.west .{d} y = {g}')
    put('left_bottom','X = -1 ∧ y = 0')
    for j in range(3):
        put('fill_start_'+str(j),f'X = P.W + {j+1} ∧ 1 ≤ y ∧ y < P.H ∧ P.hull .{d} y = {j}')
    for j in [2,3]:
        put('fill_'+str(j),f'X = P.W + {j} ∧ 1 ≤ y ∧ y < P.H ∧ P.hull .{d} y < {j-1}')
    put('fill_start_0_root','X = P.W + 1 ∧ y = 0')
    put('fill_2_root','X = P.W + 2 ∧ y = 0')
    put('fill_3_root','X = P.W + 3 ∧ y = 0')
occ.update({
    'detector_f':'x = P.W + 3 ∧ y = P.H + 1',
    'detector_r':'x = P.W + 4 ∧ y = P.H + 1',
    'post_left':'0 ≤ x ∧ x ≤ P.W + 2 ∧ y = P.H + 1',
    'post_left_end':'x = -1 ∧ y = P.H + 1',
    'post_right':'P.W + 5 ≤ x ∧ x ≤ 2 * P.W + 7 ∧ y = P.H + 1',
    'post_right_end':'x = 2 * P.W + 8 ∧ y = P.H + 1',
})

# The envelope includes every oriented face that can supply a normalizer
# reader, whether exposed or buried. Raw/preparation producers must be
# proved to satisfy this explicit contract by their own occurrence lemmas.
regions = {}
def region(g,d,f):
    assert (g,d) not in regions
    regions[g,d] = f
for side in ['f','r']:
    x = 'x' if side == 'f' else '(x - P.W - 5)'
    def add(g,d,f): region(g,d,f.replace('X',x))
    prefix = 'LEVEL_1:NORM:'
    def g(s): return glues[prefix+s+':'+side.upper()]
    add(g('NW_W'),'west','X = 0 ∧ y = P.H - 1')
    add(g('NW_N'),'north','X = 0 ∧ y = P.H - 1')
    add(g('HEADER'),'east','0 ≤ X ∧ X ≤ P.W + 1 ∧ y = P.H')
    add(g('L_PREV'),'south','X = -1 ∧ 1 ≤ y ∧ y ≤ P.H - 1')
    add(g('POST_TOP'),'north','0 ≤ X ∧ X ≤ P.W + 2 ∧ y = P.H')
    for j in [0,1,2]:
        add(glues[prefix+f'END:{side.upper()}:{j}'],'east',
            f'X = P.W + {j} ∧ 1 ≤ y ∧ y < P.H ∧ P.hull .{side} y = {j}')
    add(glues[prefix+f'END:{side.upper()}:0:ROOT'],'east','X = P.W ∧ y = 0')
    for j in [1,2,3]:
        add(glues[prefix+f'K:{side.upper()}:{j}'],'south',f'X = P.W + {j} ∧ 1 ≤ y ∧ y ≤ P.H')
    add(glues[prefix+f'ROW:{side.upper()}'],'east',
        f'P.W + 1 ≤ X ∧ X ≤ P.W + 2 ∧ 1 ≤ y ∧ y < P.H ∧ P.hull .{side} y < X - P.W')
    add(glues[prefix+f'ROW:{side.upper()}:ROOT'],'east','P.W + 1 ≤ X ∧ X ≤ P.W + 2 ∧ y = 0')
    add(glues[prefix+f'TOP:{side.upper()}:PAYLOAD'],'north','1 ≤ X ∧ X < P.W ∧ y = P.H - 1')
    for j in [0,1,2]:
        add(glues[prefix+f'TOP:{side.upper()}:{j}'],'north',f'X = P.W + {j} ∧ y = P.H - 1')
for g in [190,18,19,20,10,9]:
    region(g,'west',f'1 ≤ y ∧ y ≤ P.H - 2 ∧ ((x = 0 ∧ P.west .f y = {g}) ∨ (x = P.W + 5 ∧ P.west .r y = {g}))')
region(207,'west','y = 0 ∧ (x = 0 ∨ x = P.W + 5)')
region(168,'north','x = P.W + 3 ∧ y = P.H')
region(169,'north','x = P.W + 4 ∧ y = P.H')
region(202,'north','x = -1 ∧ y = P.H')
region(204,'north','x = 2 * P.W + 8 ∧ y = P.H')
region(201,'west','0 ≤ x ∧ x ≤ P.W + 3 ∧ y = P.H + 1')
region(203,'east','P.W + 4 ≤ x ∧ x ≤ 2 * P.W + 7 ∧ y = P.H + 1')

out = ['import LogstarSquare.Generated.FrozenAtomReaderViews11', 'import LogstarSquare.FinisherGeometry', '',
'''/-!
# Literal normalizer and post-join geometry

The 52 types and 45 full primitive templates below are checked against the
literal palette. Every support-location implication is uniform in width,
height, both permanent-hull functions, and the two child/coating west words.
The output envelope includes buried faces. No absent tile is used to reject
a placement, and coincident support positions are allowed.

The raw/preparation output envelope remains an explicit interface to the
source/context occurrence proofs. This module does not assert chart closure
for arbitrary producible assemblies.
-/''', '', 'set_option maxRecDepth 100000',
'set_option maxHeartbeats 20000000', 'set_option linter.unusedVariables false', 'set_option linter.unusedSimpArgs false', '',
'namespace LogstarSquare.NormalizerGeometry', 'open Ports Generated', '',
'inductive Side where | f | r deriving DecidableEq, BEq, Repr', '',
'''structure Layout where
  W : Int
  H : Int
  hull : Side → Int → Int
  west : Side → Int → Nat
''', 'inductive Kind where']
out += ['  | '+k for k in kinds]
out += ['  deriving DecidableEq, BEq, Repr','', 'def tileId : Kind → Nat']
out += [f'  | .{name(t)} => {t["id"]-81}' for t in tiles]
out += ['', 'def tile : Kind → Tile']
out += [f'  | .{k} => ⟨{", ".join(map(str,edges[k]))}⟩' for k in kinds]
out += ['', '''theorem literal_tile (k : Kind) (d : Dir) :
    freeSystem.edge (tileId k) d = (tile k).edge d := by
  cases k <;> rfl

theorem tileId_valid (k : Kind) : tileId k < 1549 := by
  cases k <;> decide
''', 'def readerDirs : Kind → List Dir']
out += ['  | .'+k+' => ['+', '.join('.'+d for d in reader[k])+']' for k in kinds]
out += ['', '''theorem literal_reader_roles (k : Kind) (d : Dir) :
    frozenReader (tileId k) d ↔ d ∈ readerDirs k := by
  cases k with''']
for t in tiles:
    k = name(t)
    out += [f'  | {k} =>', f'      rw [tileId, frozenReaderMask{t["id"]-81:04d}_valid]', '      cases d <;> decide']
out += ['', 'def Occurs (P : Layout) (k : Kind) (x y : Int) : Prop :=', '  match k with']
out += [f'  | .{k} => {occ[k]}' for k in kinds]
out += ['', 'def outputDir : Nat → Option Dir']
out += [f'  | {g} => some .{d}' for g,d in sorted(regions)]
out += ['  | _ => none', '', 'def OutputRegion (P : Layout) (g : Nat) (d : Dir) (x y : Int) : Prop :=', '  match g, d with']
out += [f'  | {g}, .{d} => {f}' for (g,d),f in sorted(regions.items())]
out += ['  | _, _ => False','', '''theorem physical_output_region {P : Layout} {x y : Int}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (k : Kind) (d : Dir)
    (h : Occurs P k x y)
    (hd : outputDir (freeSystem.edge (tileId k) d) = some d) :
    OutputRegion P (freeSystem.edge (tileId k) d) d x y := by
  rw [literal_tile] at hd ⊢
  cases k <;> cases d <;>
    simp only [tile, Tile.edge, outputDir, Option.some.injEq, OutputRegion] at hd ⊢ <;>
    simp_all [Occurs] <;> omega

theorem occurs_bounds {P : Layout} {x y : Int} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (k : Kind) (h : Occurs P k x y) :
    -1 ≤ x ∧ x ≤ 2 * P.W + 8 ∧ 0 ≤ y ∧ y ≤ P.H + 1 := by
  cases k <;> simp only [Occurs] at h <;> omega
''', 'inductive Primitive where']
out += ['  | '+k for k in primitives]
out += ['  deriving DecidableEq, BEq, Repr', '', 'def cells : Primitive → List (Kind × Pos)']
out += ['  | .'+p+' => ['+', '.join(f'(.{k}, ⟨{x}, {y}⟩)' for k,x,y in zs)+']' for p,zs in primitives.items()]
ports={}
for p,zs in primitives.items():
    ports[p]=[]
    for k,x,y in zs:
        for d in reader[k]:
            i=directions.index(d);dx,dy=steps[i]
            ports[p].append((x+dx,y+dy,opposites[i],edges[k][i]))
    assert len(ports[p])==2,(p,ports[p])
for i in range(2):
    out+=['',f'def support{i+1} : Primitive → Port']
    for p in primitives:
        x,y,d,g=ports[p][i]
        out+=[f'  | .{p} => ⟨⟨{x}, {y}⟩, .{d}, {g}⟩']
out+=['', '''def readerPorts (g : Primitive) : List Port :=
  (cells g).flatMap (fun z => (readerDirs z.1).map (fun d =>
    ⟨z.2.add d.step, d.opposite, (tile z.1).edge d⟩))

theorem primitive_reader_ports (g : Primitive) :
    readerPorts g = [support1 g, support2 g] := by
  cases g <;> rfl

theorem support_directions (g : Primitive) :
    outputDir (support1 g).glue = some (support1 g).dir ∧
    outputDir (support2 g).glue = some (support2 g).dir := by
  cases g <;> decide
''']
for p in primitives:
    out += [f'''private theorem location_{p} {{P : Layout}} {{o : Pos}}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (h1 : OutputRegion P (support1 .{p}).glue (support1 .{p}).dir
      ((support1 .{p}).pos.add o).x ((support1 .{p}).pos.add o).y)
    (h2 : OutputRegion P (support2 .{p}).glue (support2 .{p}).dir
      ((support2 .{p}).pos.add o).x ((support2 .{p}).pos.add o).y) :
    ∀ z ∈ cells .{p}, Occurs P z.1 (z.2.add o).x (z.2.add o).y := by
  intro z hz
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [support1, support2, OutputRegion, Pos.add] at h1 h2
  rcases hz with {' | '.join('rfl' for _ in primitives[p])}
  all_goals simp only [Occurs, Pos.add]; omega
''']
out += ['''/-- Both physical supports place every cell of the full primitive,
including any input-free private mate that has not yet attached. -/
theorem primitive_localization {P : Layout} {o : Pos}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (g : Primitive)
    (h1 : OutputRegion P (support1 g).glue (support1 g).dir
      ((support1 g).pos.add o).x ((support1 g).pos.add o).y)
    (h2 : OutputRegion P (support2 g).glue (support2 g).dir
      ((support2 g).pos.add o).x ((support2 g).pos.add o).y) :
    ∀ z ∈ cells g, Occurs P z.1 (z.2.add o).x (z.2.add o).y := by
  cases g with''']
out += [f'  | {p} => exact location_{p} hW hH h1 h2' for p in primitives]
out+=['', '''/-- Actual ports, rather than inferred exposure annotations, supply the
two location premises. The producer-family proofs discharge this envelope. -/
def PortsLocated (S : System) (P : Layout) (A : Assembly) : Prop :=
  ∀ c ∈ A, ∀ d, outputDir (S.edge c.tile d) = some d →
    OutputRegion P (S.edge c.tile d) d c.pos.x c.pos.y

theorem supplied_port_region {S : System} {P : Layout} {A : Assembly} {p : Port}
    (h : PortsLocated S P A) (hs : Supplies S A p)
    (hd : outputDir p.glue = some p.dir) :
    OutputRegion P p.glue p.dir p.pos.x p.pos.y := by
  obtain ⟨c, hc, hp, hg⟩ := hs
  have hh := h c hc p.dir (by rw [hg]; exact hd)
  simpa only [hg, hp] using hh

theorem primitive_location_from_actual_supports {S : System} {P : Layout}
    {A : Assembly} {o : Pos} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (h : PortsLocated S P A) (g : Primitive)
    (h1 : Supplies S A ((support1 g).translate o))
    (h2 : Supplies S A ((support2 g).translate o)) :
    ∀ z ∈ cells g, Occurs P z.1 (z.2.add o).x (z.2.add o).y :=
  primitive_localization hW hH g
    (supplied_port_region h h1 (support_directions g).1)
    (supplied_port_region h h2 (support_directions g).2)

/-- Every normalizer face used by the finisher lies on the exact joined
rectangle boundary, in rectangle coordinates translated by `(1,0)`. -/
theorem finisher_core_output {P : Layout} {x y : Int}
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (k : Kind) (d : Dir)
    (h : Occurs P k x y)
    (hd : FinisherGeometry.outputDir (freeSystem.edge (tileId k) d) = some d) :
    FinisherGeometry.CoreRegion (2 * P.W + 10) (P.H + 2)
      (freeSystem.edge (tileId k) d) d (x + 1) y := by
  rw [literal_tile] at hd ⊢
  cases k <;> cases d <;>
    simp only [tile, Tile.edge, FinisherGeometry.outputDir, Option.some.injEq,
      FinisherGeometry.CoreRegion] at hd ⊢ <;>
    simp_all [Occurs] <;> omega

end LogstarSquare.NormalizerGeometry
''']
text = '\n'.join(out)
marker = 'def Occurs (P : Layout)'
i = text.index(marker)
literal = text[:i] + '\nend LogstarSquare.NormalizerGeometry\n'
geometry = ('import LogstarSquare.NormalizerLiteral\n\n'
    'set_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\n\n'
    'namespace LogstarSquare.NormalizerGeometry\nopen Ports Generated\n\n' + text[i:])
(ROOT/'LogstarSquare/NormalizerLiteral.lean').write_text(literal)
(ROOT/'LogstarSquare/NormalizerGeometry.lean').write_text(geometry)
print('Wrote normalizer literals and uniform geometry: 52 types, 45 primitives')

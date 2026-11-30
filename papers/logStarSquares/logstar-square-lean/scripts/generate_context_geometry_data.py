#!/usr/bin/env python3
"""Untrusted serialization of literal context gates and physical producers.

Lean checks every finite producer claim against cached complete tile views.
No exposed-face filter or numeric-strength surrogate is used.
"""
import json
from pathlib import Path
from generate_private_atoms import source, save, chunk_every

ROOT = Path(__file__).resolve().parents[1]
DIR = ('north', 'east', 'south', 'west')
CASES = [('mainF', 'M_BASIC_F'), ('auxF', 'A_BASIC_F'),
         ('bridgeF', 'BRIDGE_F'), ('finalF', 'FINAL_F'),
         ('mainR', 'M_BASIC_R'), ('auxR', 'A_BASIC_R'),
         ('bridgeR', 'BRIDGE_R'), ('finalR', 'FINAL_R')]


def main():
    inp = ROOT / 'certificates/inputs'
    sys = json.loads((inp / 'system_713.json').read_text())
    ann = json.loads((inp / 'system_713_annotations.json').read_text())
    mapping = json.loads((ROOT / 'certificates/serialization_map.json').read_text())
    labels = mapping['glue_id_to_label']
    gs = {g: i for i, g in enumerate(labels)}
    own = [t for t in sys['tiles'] if t['level'] > 0]
    names = {t['name'].split(':', 1)[1]: i for i, t in enumerate(own)}
    atoms = {int(t): a['atom_id'] for a in ann['private_atoms'] for t in a['coordinates']}
    tiles = [[gs[g] if g else 0 for g in t['edges']] for t in own]
    lookup = lambda name: names[name]
    glue = lambda name: gs['LEVEL_1:' + name]

    out = '''import LogstarSquare.RawContext

namespace LogstarSquare.RawContext

inductive Context where
  | mainF | auxF | bridgeF | finalF | mainR | auxR | bridgeR | finalR
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def contexts : List Context := [.mainF, .auxF, .bridgeF, .finalF, .mainR, .auxR, .bridgeR, .finalR]

theorem Context.mem_contexts (c : Context) : c ∈ contexts := by
  cases c <;> simp [contexts]

def Context.auxiliary : Context → Bool
  | .auxF | .finalF | .auxR | .finalR => true
  | _ => false

def Context.role : Context → SourceRole
  | .bridgeF | .finalF | .bridgeR | .finalR => .cap
  | _ => .basic

def Context.seed : Context → Option SeedRole
  | .mainF => some .forward
  | .mainR => some .reverse
  | _ => none

def Context.direction : Context → SeedRole
  | .mainF | .auxF | .bridgeF | .finalF => .forward
  | _ => .reverse

def SeedRole.lower : SeedRole → Nat
  | .forward => 323 | .reverse => 330

def SeedRole.upper (r : SeedRole) : Nat := r.lower + 1

structure ContextInfo where
  (gate wire wireTop hookAtom h0 h1 h2 : Nat)
  (secondAtom j0 j1 j2 starter2 : Nat)
  (wireGlue turnN turnE turn2N turn2E supStart row1 row2 row2Start postTop incoming : Nat)
  deriving DecidableEq, Repr, Inhabited

def Context.info : Context → ContextInfo
'''
    for c, name in CASES:
        aux = name.startswith(('A_BASIC', 'FINAL'))
        ids = [lookup(name + '_' + s) for s in ('gate', 'wire', 'wire_top', 'h0', 'h1', 'h2')]
        vals = ids[:3] + [atoms[own[ids[3]]['id']]] + ids[3:]
        if aux:
            ji = [lookup(name + '_' + s) for s in ('j0', 'j1', 'j2', 'starter2')]
            vals += [atoms[own[ji[0]]['id']]] + ji
        else:
            vals += [0] * 5
        vals += [glue('WIRE_' + name), glue('TURN_N_' + name), glue('TURN_E_' + name)]
        vals += [glue(k + name) if aux else 0 for k in ('TURN2_N_', 'TURN2_E_', 'SUP_START_')]
        vals += [glue('ROW1_' + name)]
        vals += [glue(k + name) if aux else 0 for k in ('ROW2_', 'ROW2_START_')]
        vals += [tiles[ids[2]][3], tiles[ids[0]][2]]
        out += f'  | .{c} => ⟨' + ', '.join(map(str, vals)) + '⟩\n'
    out += '\nend LogstarSquare.RawContext\n'
    (ROOT / 'LogstarSquare/ContextData.lean').write_text(out)

    # Includes the normalizer's own K producers, so completeness is global.
    norm = []
    for g, label in enumerate(labels):
        if not label or ':NORM:' not in label:
            continue
        name = label.split(':NORM:', 1)[1]
        d = (1 if name.startswith('END:') else 2 if name.startswith('K:')
             else 0 if name.startswith(('TOP:', 'NW_N:'))
             else 3 if name in ('LEFT_COAT', 'ROOT_W') or name.startswith('NW_W:') else None)
        if d is not None:
            ids = [t for t, es in enumerate(tiles) if es[d] == g]
            norm.append((g, d, ids, name))
    out = source(['LogstarSquare.Generated.TileViews24', 'LogstarSquare.ContextData',
                  'LogstarSquare.LocalClosure'])
    out += 'open RawContext\n\n'
    out += '''def ContextProducerSpec (t : Nat) : Prop := ∀ c : Context,
  (freeSystem.edge t .north = c.info.wireGlue →
    t = c.info.gate ∨ t = c.info.wire ∨ ∃ r, c.seed = some r ∧ t = r.upper) ∧
  (freeSystem.edge t .north = c.info.turnN → t = c.info.wireTop) ∧
  (freeSystem.edge t .east = c.info.turnE → t = c.info.wireTop) ∧
  (c.auxiliary = true →
    (freeSystem.edge t .north = c.info.turn2N → t = c.info.h1) ∧
    (freeSystem.edge t .east = c.info.turn2E → t = c.info.h1) ∧
    (freeSystem.edge t .north = c.info.supStart → t = c.info.h0) ∧
    (freeSystem.edge t .west = c.info.row2Start → t = c.info.j0))

def contextProducerViewB (t : Nat) (V : TileView) : Bool := contexts.all fun c =>
  decide (
    (V.labels.edge .north = c.info.wireGlue →
      t = c.info.gate ∨ t = c.info.wire ∨
      (c.seed.map (fun r => t == r.upper)).getD false = true) ∧
    (V.labels.edge .north = c.info.turnN → t = c.info.wireTop) ∧
    (V.labels.edge .east = c.info.turnE → t = c.info.wireTop) ∧
    (c.auxiliary = true →
      (V.labels.edge .north = c.info.turn2N → t = c.info.h1) ∧
      (V.labels.edge .east = c.info.turn2E → t = c.info.h1) ∧
      (V.labels.edge .north = c.info.supStart → t = c.info.h0) ∧
      (V.labels.edge .west = c.info.row2Start → t = c.info.j0)))

theorem contextProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : contextProducerViewB t V = true) :
    ContextProducerSpec t := by
  intro c
  have hc := of_decide_eq_true (List.all_eq_true.mp h c c.mem_contexts)
  simp only [hV.labels] at hc
  refine ⟨?_, hc.2⟩
  intro he
  rcases hc.1 he with hg | hw | hs
  · exact Or.inl hg
  · exact Or.inr (Or.inl hw)
  · cases hr : c.seed with
    | none => simp only [hr, Option.map_none, Option.getD_none, Bool.false_eq_true] at hs
    | some r =>
      simp only [hr, Option.map_some, Option.getD_some, beq_iff_eq] at hs
      exact Or.inr (Or.inr ⟨r, rfl, hs⟩)

structure NormalizerFace where
  dir : Dir
  glue : Nat
  producers : List Nat
  deriving DecidableEq, Repr, Inhabited

'''
    out += '''def HostPostProducerSpec (t : Nat) : Prop :=
  (freeSystem.edge t .east = 120 → t ∈ [264, 280, 320, 327, 314, 316, 321, 328]) ∧
  (freeSystem.edge t .east = 125 → t ∈ [315, 322, 329]) ∧
  (freeSystem.edge t .east = 126 → t = 317)

def hostPostProducerViewB (t : Nat) (V : TileView) : Bool := decide (
  (V.labels.edge .east = 120 → t ∈ [264, 280, 320, 327, 314, 316, 321, 328]) ∧
  (V.labels.edge .east = 125 → t ∈ [315, 322, 329]) ∧
  (V.labels.edge .east = 126 → t = 317))

theorem hostPostProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : hostPostProducerViewB t V = true) :
    HostPostProducerSpec t := by
  simpa only [HostPostProducerSpec, hV.labels] using of_decide_eq_true h

'''
    for g, d, ids, name in norm:
        out += f'/-- {name}; all actual producer faces, including buried faces. -/\n'
        out += f'def normalizerFace{g:04d} : NormalizerFace := ⟨.{DIR[d]}, {g}, {ids}⟩\n'
    out += '\ndef normalizerFaces : List NormalizerFace := [' + ', '.join(f'normalizerFace{g:04d}' for g, _, _, _ in norm) + ']\n\n'
    out += '''def NormalizerProducerSpec (t : Nat) : Prop := ∀ f ∈ normalizerFaces,
  freeSystem.edge t f.dir = f.glue ↔ t ∈ f.producers

def normalizerProducerViewB (t : Nat) (V : TileView) : Bool := normalizerFaces.all fun f =>
  decide (V.labels.edge f.dir = f.glue ↔ t ∈ f.producers)

theorem normalizerProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : normalizerProducerViewB t V = true) :
    NormalizerProducerSpec t := by
  intro f hf
  simpa only [hV.labels] using of_decide_eq_true (List.all_eq_true.mp h f hf)

'''
    save('FrozenContextProducerCommon', out)
    previous = 'FrozenContextProducerCommon'
    for chunk, start in enumerate(range(0, 1549, 128)):
        name = f'FrozenContextProducers{chunk:02d}'
        out = source(['LogstarSquare.Generated.' + previous])
        for t in range(start, min(start + 128, 1549)):
            for prefix, predicate, checker in [('context', 'ContextProducerSpec', 'contextProducerSpec_of_view'),
                                                ('hostPost', 'HostPostProducerSpec', 'hostPostProducerSpec_of_view'),
                                                ('normalizer', 'NormalizerProducerSpec', 'normalizerProducerSpec_of_view')]:
                out += f'theorem {prefix}ProducerSpec{t:04d} : {predicate} {t} :=\n'
                out += f'  {checker} tv{t:04d}_valid (by decide +kernel)\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous])
    for prefix, pred in [('context', 'ContextProducerSpec'), ('hostPost', 'HostPostProducerSpec'), ('normalizer', 'NormalizerProducerSpec')]:
        out = chunk_every(out, prefix+'ProducerIDs', pred, list(map(str, range(1549))),
                          [f'{prefix}ProducerSpec{t:04d}' for t in range(1549)])
        out += f'''theorem {prefix}ProducerIDs_eq : {prefix}ProducerIDs = List.range freeSystem.tiles.size := rfl

theorem frozen_{prefix}_producers (t : Nat) (ht : t < freeSystem.tiles.size) : {pred} t := by
  have h : Every {pred} (List.range freeSystem.tiles.size) :=
    Eq.mp (congrArg (Every {pred}) {prefix}ProducerIDs_eq) {prefix}ProducerIDs_checked
  exact h.sound t (List.mem_range.mpr ht)

'''
    for g, _, _, _ in norm:
        out += f'''theorem normalizerFace{g:04d}_mem : normalizerFace{g:04d} ∈ normalizerFaces := by decide +kernel

theorem frozen_normalizer_producers_{g:04d} (t : Nat) (ht : t < freeSystem.tiles.size) :
    freeSystem.edge t normalizerFace{g:04d}.dir = normalizerFace{g:04d}.glue ↔
      t ∈ normalizerFace{g:04d}.producers :=
  frozen_normalizer_producers t ht _ normalizerFace{g:04d}_mem

'''
    save('FrozenContextProducers', out)
    (ROOT / 'certificates/raw_normalizer_producers.json').write_text(json.dumps([
        dict(glue=g, direction=DIR[d], producers=ids, name=name) for g,d,ids,name in norm], indent=2))


if __name__ == '__main__':
    main()

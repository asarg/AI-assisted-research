#!/usr/bin/env python3
"""Export untrusted native-rule certificates; Lean checks every physical face.

Only the packaged literal system and its serialization map are read. Native
rule kinds are reconstructed from their actual carry/private face labels,
not from tile names or construction annotations.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'LogstarSquare' / 'Generated'


def write_file(path: Path, text: str):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def boolean(x: str | int | bool) -> str:
    if str(x) in ('1', 'True', 'true'):
        return 'true'
    assert str(x) in ('0', 'False', 'false', '')
    return 'false'


def state(key: str) -> str:
    stage, phase, role, first = key.split('|')
    stages = {'initU': '.initial', 'incU': '.increment', 'copyD': '.copy'}
    if stage in stages:
        st = stages[stage]
    else:
        family = 'tail' if stage.startswith('tail') else 'buffer'
        offset = int(stage[4:-1] if family == 'tail' else stage[3:-1])
        assert stage[-1] == ('U' if offset % 2 == 0 else 'D')
        st = f'.{family} {offset}'
    roles = {'R': '.root', 'B': '.basic', 'G': '.final'}
    if phase == 'P':
        assert role == 'undecided'
        control = '.pending'
    elif phase == 'C':
        assert role == 'Z'
        control = '.cap'
    elif phase == 'S':
        control = f'.suffix {roles[role]}'
    else:
        assert phase.startswith('M')
        control = f'.marker {roles[role]} {int(phase[1:])}'
    return f'⟨{st}, {control}, {int(first)}⟩'


def strip_level(label: str | None) -> str | None:
    if label is None:
        return None
    assert label.startswith(('LEVEL_0:', 'LEVEL_1:'))
    return label.split(':', 1)[1]


def decode_label(label: str | None) -> str | None:
    if label is None:
        return '.null'
    g = strip_level(label)
    child = {'OUT_SE_E': 'bottom', 'OUT_SE_E_ADJ': 'bottomAdjacent',
             'OUT_E': 'interior', 'OUT_NE_E_ADJ': 'topAdjacent', 'OUT_NE_E': 'top'}
    if label.startswith('LEVEL_0:'):
        return f'.child .{child[g]}' if g in child else None
    if g.startswith('SOURCE_NATIVE:'):
        p = g[len('SOURCE_NATIVE:'):].split(':')
        if p[0] == 'BIT':
            return f'.bit {boolean(p[1] == "U")} {boolean(p[2])}'
        if p[0] == 'HEADER':
            hd = {'BOT_U':'bottomUp', 'BH_U':'bottomHeaderUp', 'TH_U':'topHeaderUp',
                  'TOP_D':'topDown', 'TH_D':'topHeaderDown', 'BH_D':'bottomHeaderDown'}
            return f'.header .{hd[p[1]]}'
        if p[0] == 'COMPUTE':
            cf = {'U':'up', 'U_START':'upStart', 'U_END':'upEnd',
                  'D':'down', 'D_START':'downStart', 'D_END':'downEnd'}
            return f'.carry .{cf[p[1]]} {state(p[2])} {boolean(p[3])}'
        if p[0] == 'PRIVATE':
            assert p[1] in ('seed', 'top', 'bottom')
            nxt = 'none' if not p[3] else f'(some {state(p[3])})'
            return f'.privateBond .{p[1]} {state(p[2])} {nxt} {boolean(p[4])}'
        raise AssertionError(g)
    for prefix, north in [('HOST_NORTH_', 'true'), ('HOST_SOUTH_', 'false')]:
        if g.startswith(prefix):
            tag = g[len(prefix):]
            simple = {'P':'.pending','S':'.suffix','EAST_C_M':'.eastMain',
                      'EAST_C_A':'.eastAux','GUARD':'.guard'}
            if tag in simple:
                st = simple[tag]
            elif tag.startswith('M') and tag[1:].isdigit():
                st = '.marker ' + tag[1:]
            elif tag.startswith('RESET_W'):
                st = '.resetWest ' + tag[len('RESET_W'):]
            elif tag.startswith('RESET_E'):
                st = '.resetEast ' + tag[len('RESET_E'):]
            else:
                return None
            return f'.support {north} ({st})'
    if g in ('BODY_E', 'BODY_E_TOP'):
        return f'.bodyEast {boolean(g == "BODY_E_TOP")}'
    for prefix, east in [('HOST_CORNER_E_', 'true'), ('HOST_CORNER_S_', 'false')]:
        if g.startswith(prefix):
            role = g[len(prefix):]
            ctl = {'BASIC':'.suffix .basic', 'RED':'.suffix .root',
                   'GREEN':'.suffix .final', 'CAP':'.cap'}
            return f'.corner {east} ({ctl[role]})'
    return None


def native_fields(label: str | None) -> list[str] | None:
    g = strip_level(label)
    return g[len('SOURCE_NATIVE:'):].split(':') if g and g.startswith('SOURCE_NATIVE:') else None


def infer_rule(edges: list[str | None]) -> tuple[str, str]:
    n, e, s, w = [native_fields(g) for g in edges]
    for pos, fields in [('N',n),('E',e),('S',s),('W',w)]:
        if fields and fields[0] == 'PRIVATE':
            _, kind, current, nxt, acc = fields
            q = state(current)
            if kind == 'seed':
                name = {'N':'initialBottom','S':'initialHeader'}[pos]
                return name, f'.{name} {q}'
            name = {'top':{'E':'topLeft','W':'topRight'},
                    'bottom':{'E':'bottomLeft','W':'bottomRight'}}[kind][pos]
            tail = '' if kind == 'top' else ' ' + boolean(acc)
            return name, f'.{name} {q} {state(nxt)}{tail}'
    assert n and n[0] == 'COMPUTE'
    q = state(n[2])
    if s and s[:2] == ['COMPUTE', 'U_START']:
        return 'upBottomHeader', f'.upBottomHeader {q}'
    if n[1] == 'U_END':
        return 'upTopHeader', f'.upTopHeader {q}'
    if n[1] == 'U':
        assert s and s[1] == 'U' and s[2] == n[2]
        bit = w[2] if w and w[0] == 'BIT' else '0'
        return 'upBit', f'.upBit {q} {boolean(bit)} {boolean(s[3])}'
    if n[1] == 'D_START':
        return 'downTopHeader', f'.downTopHeader {q}'
    if s and s[:2] == ['COMPUTE','D_END']:
        return 'downBottomHeader', f'.downBottomHeader {q} {boolean(n[3])}'
    if n[1] == 'D':
        assert w and w[:2] == ['BIT','U']
        return 'downBit', f'.downBit {q} {boolean(w[2])} {boolean(n[3])}'
    assert n[1] == 'D_END'
    return 'stop', f'.stop {q}'


HEADER = '/- Generated by scripts/generate_native_source_certificates.py. -/\n'
SETTINGS = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 50000000\n\n'
NS = 'namespace LogstarSquare.Generated\nopen NativeSource\n\n'
END = '\nend LogstarSquare.Generated\n'


def every_term(names: list[str]) -> str:
    term = '.nil'
    for name in reversed(names):
        term = f'(.cons {name} {term})'
    return term


def append_term(names: list[str]) -> str:
    term = names[-1]
    for name in reversed(names[:-1]):
        term = f'({name}.append {term})'
    return term


def right_append(names: list[str]) -> str:
    term = names[-1]
    for name in reversed(names[:-1]):
        term = f'({name} ++ {term})'
    return term


def export_states(labels: list[str | None]):
    keys=set()
    for label in labels:
        p=native_fields(label)
        if p and p[0] in ('COMPUTE','PRIVATE'):
            keys.add(p[2])
            if p[0]=='PRIVATE' and p[3]:
                keys.add(p[3])
    assert len(keys)==168
    text=[HEADER,'import LogstarSquare.NativeSourceStateCode\n\n',SETTINGS,NS]
    text.append('def frozenNativeStates : List State := [\n')
    text.append(',\n'.join('  '+state(key) for key in sorted(keys)))
    text.append('\n]\n\n')
    text.append('theorem frozen_native_states_count : frozenNativeStates.length = 168 := rfl\n\n')
    text.append('theorem frozen_native_states_sound : Every (fun q : State => q.admissibleB = true) frozenNativeStates :=\n  ')
    text.append(every_term(['(by decide +kernel)']*168)+'\n\n')
    text.append('def NativeStateCodeCovered (code : Nat) : Prop :=\n  (decodeState code).admissibleB = true → decodeState code ∈ frozenNativeStates\n')
    text.append('instance (code : Nat) : Decidable (NativeStateCodeCovered code) :=\n  inferInstanceAs (Decidable ((decodeState code).admissibleB = true → decodeState code ∈ frozenNativeStates))\n')
    text.append(END)
    write_file(OUT/'FrozenNativeStateData.lean', ''.join(text))
    chunks=[]
    for i,start in enumerate(range(0,4959,96)):
        stop=min(start+96,4959)
        alias=f'nativeStateCodeChunk{i:02d}'
        chunks.append(alias)
        imports='import LogstarSquare.Generated.FrozenNativeStateData\n'
        if i:
            imports+=f'import LogstarSquare.Generated.NativeStateCodes{i-1:02d}\n'
        part=[HEADER,imports,'\n',SETTINGS,NS]
        for code in range(start,stop):
            part.append(f'theorem nc{code:04d} : NativeStateCodeCovered {code} := by decide +kernel\n')
        part.append(f'\ndef {alias} : List Nat := [{", ".join(map(str,range(start,stop)))}]\n')
        part.append(f'theorem {alias}_valid : Every NativeStateCodeCovered {alias} :=\n  ')
        part.append(every_term([f'nc{code:04d}' for code in range(start,stop)])+'\n')
        part.append(END)
        write_file(OUT/f'NativeStateCodes{i:02d}.lean', ''.join(part))
    text=[HEADER,f'import LogstarSquare.Generated.NativeStateCodes{len(chunks)-1:02d}\n\n',SETTINGS,NS]
    text.append('theorem frozen_native_state_codes_covered : Every NativeStateCodeCovered (List.range 4959) := by\n')
    text.append(f'  have he : {right_append(chunks)} = List.range 4959 := rfl\n')
    text.append(f'  exact Eq.mp (congrArg (Every NativeStateCodeCovered) he) {append_term([x+"_valid" for x in chunks])}\n\n')
    text.append('''theorem frozen_native_states_exact (q : State) :
    q ∈ frozenNativeStates ↔ q.Admissible := by
  constructor
  · intro hq
    exact (State.admissibleB_iff q).mp (frozen_native_states_sound.sound q hq)
  · intro hq
    have hc := frozen_native_state_codes_covered.sound q.code
      (List.mem_range.mpr (State.code_bound hq))
    have hd := State.decode_code hq
    have hb : (decodeState q.code).admissibleB = true := by
      rw [hd]
      exact (State.admissibleB_iff q).mpr hq
    have hp := hc hb
    simpa only [hd] using hp

/-- Uniform inclusion in the literal 168-state set, independent of the
chosen bit height or marker index. -/
theorem native_stateAt_in_literal_states {L j : Nat} {index : Option Nat}
    (hL : 32 ≤ L) (hindex : AllowedIndex L index) (hj : j < L + 16) :
    stateAt L index j ∈ frozenNativeStates :=
  (frozen_native_states_exact _).mpr (stateAt_admissible hL hindex hj)
''')
    text.append(END)
    write_file(OUT/'FrozenNativeStates.lean', ''.join(text))


def successors(key: str, acc: bool) -> list[str]:
    stage, phase, role, first = key.split('|')
    if stage in ('initU','incU'):
        nxtstage='copyD'
    elif stage=='copyD':
        nxtstage='tail0U' if acc else 'incU'
    else:
        istail=stage.startswith('tail')
        offset=int(stage[4:-1] if istail else stage[3:-1])
        if offset==7:
            if not istail:
                return []
            nxtstage='buf0U'
        else:
            nxtstage=('tail' if istail else 'buf')+str(offset+1)+('U' if (offset+1)%2==0 else 'D')
    force=stage=='copyD' and acc
    if phase=='P':
        controls=[('M0','G')] if force else [('P','undecided'),('M0','B')]
    elif phase.startswith('M'):
        p=int(phase[1:])
        controls=[('S' if p==7 else 'M'+str(p+1),role)]
    else:
        controls=[(phase,role)]
    return [f'{nxtstage}|{p}|{r}|{min(int(first)+1,8)}' for p,r in controls]


def rule_candidates(key: str) -> list[str]:
    q=state(key)
    out=[f'.{kind} {q}' for kind in ['initialBottom','initialHeader','upBottomHeader',
                                    'upTopHeader','downTopHeader','stop']]
    for kind in ('upBit','downBit'):
        for a in (False,True):
            for b in (False,True):
                out.append(f'.{kind} {q} {boolean(a)} {boolean(b)}')
    for a in (False,True):
        out.append(f'.downBottomHeader {q} {boolean(a)}')
    for nxt in successors(key,False):
        for kind in ('topLeft','topRight'):
            out.append(f'.{kind} {q} {state(nxt)}')
    for a in (False,True):
        for nxt in successors(key,a):
            for kind in ('bottomLeft','bottomRight'):
                out.append(f'.{kind} {q} {state(nxt)} {boolean(a)}')
    return out


def export_coverage(labels, records):
    keys=set()
    for label in labels:
        p=native_fields(label)
        if p and p[0] in ('COMPUTE','PRIVATE'):
            keys.add(p[2])
            if p[0]=='PRIVATE' and p[3]: keys.add(p[3])
    rule_ids={r:t for t,r,_ in records}
    assert len(rule_ids)==1056
    text=[HEADER,'import LogstarSquare.FrozenNativeSource\n',
          'import LogstarSquare.Generated.FrozenNativeStates\n',
          'import LogstarSquare.NativeSourceAdmissibleRules\n\n', SETTINGS, NS]
    names=[]
    for i,key in enumerate(sorted(keys)):
        name=f'nativeStateCoverage{i:03d}'
        names.append(name)
        proofs=[]
        for rule in rule_candidates(key):
            t=rule_ids.get(rule)
            if t is not None:
                proofs.append(f'(fun _ => nr{t:04d}_valid.available)')
            else:
                proofs.append('(ruleCoverage_of_invalid (by decide +kernel))')
        text.append(f'theorem {name} : StateCoverage freeSystem frozenNativeDecode {state(key)} :=\n')
        text.append('  '+every_term(proofs)+'\n\n')
    text.append('theorem frozen_native_state_coverage : Every (StateCoverage freeSystem frozenNativeDecode) frozenNativeStates :=\n')
    text.append('  '+every_term(names)+'\n\n')
    text.append('''/-- Every rule admitted by the height-independent source grammar has
an actual tile in the frozen compiler palette, with all four faces checked. -/
theorem frozen_native_admissible_rule_available {rule : TileRule}
    (h : rule.admissibleB = true) : RuleAvailable freeSystem frozenNativeDecode rule := by
  have hs := (frozen_native_states_exact rule.primaryState).mpr
    (TileRule.primaryState_admissible h)
  have hc := frozen_native_state_coverage.sound rule.primaryState hs
  exact hc.sound rule (TileRule.mem_candidates (TileRule.valid_of_admissible h)) h
''')
    text.append(END)
    write_file(ROOT/'LogstarSquare'/'FrozenNativeCoverage.lean', ''.join(text))


def export_internal(labels, tiles):
    label_ids={g:i for i,g in enumerate(labels)}
    chunks=[]
    for j,start in enumerate(range(0,1549,64)):
        stop=min(1549,start+64)
        alias=f'nativeInternalChunk{j:02d}'
        chunks.append(alias)
        imports='import LogstarSquare.NativeSourceInternal\nimport LogstarSquare.Generated.FrozenNativeGlues\nimport LogstarSquare.Generated.TileViews24\n'
        if j: imports+=f'import LogstarSquare.Generated.NativeInternalOwners{j-1:02d}\n'
        text=[HEADER,imports,'\n',SETTINGS,NS]
        for t in range(start,stop):
            text.append(f'theorem no{t:04d} : InternalOwner freeSystem frozenNativeDecode {t} := by\n')
            if 332<=t<1388:
                text.append('  intro _ _\n  unfold NativeTile\n  decide +kernel\n')
            else:
                text.append(f'  apply internalOwner_of_view tv{t:04d}_valid\n  intro d\n  cases d\n')
                for g in map(label_ids.__getitem__,tiles[t]['edges']):
                    text.append(f'  · intro h\n    change internalLabelB frozenNativeDecode {g} = true at h\n')
                    text.append(f'    unfold internalLabelB at h\n    rw [ng{g:04d}_decode] at h\n    cases h\n')
        text.append(f'\ndef {alias} : List Nat := [{", ".join(map(str,range(start,stop)))}]\n')
        text.append(f'theorem {alias}_valid : Every (InternalOwner freeSystem frozenNativeDecode) {alias} :=\n  ')
        text.append(every_term([f'no{t:04d}' for t in range(start,stop)])+'\n')
        text.append(END)
        write_file(OUT/f'NativeInternalOwners{j:02d}.lean',''.join(text))
    text=[HEADER,f'import LogstarSquare.Generated.NativeInternalOwners{len(chunks)-1:02d}\n\n',SETTINGS,NS]
    text.append('theorem frozen_native_internal_owners : Every (InternalOwner freeSystem frozenNativeDecode) (List.range 1549) := by\n')
    text.append(f'  have he : {right_append(chunks)} = List.range 1549 := rfl\n')
    text.append(f'  exact Eq.mp (congrArg (Every (InternalOwner freeSystem frozenNativeDecode)) he) {append_term([x+"_valid" for x in chunks])}\n\n')
    text.append('''/-- Every physical source bit, header, carry, or private-turn face
belongs to the actual native tile interval. All1549 palette types and all
four directions are covered. -/
theorem frozen_native_internal_face_owner {t : Nat} (ht : t < freeSystem.tiles.size)
    (d : Dir) (h : internalLabelB frozenNativeDecode (freeSystem.edge t d) = true) : NativeTile t := by
  have hb : t < 1549 := ht
  exact frozen_native_internal_owners.sound t (List.mem_range.mpr hb) d h

theorem frozen_native_internal_face_owner_same_tiles {S : System}
    (hTiles : S.tiles = freeSystem.tiles) {t : Nat} (ht : t < S.tiles.size)
    (d : Dir) (h : internalLabelB frozenNativeDecode (S.edge t d) = true) : NativeTile t := by
  have ht' : t < freeSystem.tiles.size := by simpa only [hTiles] using ht
  have he : S.edge t d = freeSystem.edge t d := by simp only [System.edge, hTiles]
  exact frozen_native_internal_face_owner ht' d (by simpa only [he] using h)
''')
    text.append(END)
    write_file(ROOT/'LogstarSquare'/'FrozenNativeInternal.lean',''.join(text))


def main():
    mapping_path = ROOT / 'certificates' / 'serialization_map.json'
    system_path = ROOT / 'certificates' / 'inputs' / 'system_713.json'
    mapping = json.loads(mapping_path.read_text())
    system_raw = system_path.read_bytes()
    assert hashlib.sha256(system_raw).hexdigest() == mapping['input_sha256']['system_713.json']
    system = json.loads(system_raw)
    labels = mapping['glue_id_to_label']
    assert len(labels) == 1187
    export_states(labels)
    label_ids = {g:i for i,g in enumerate(labels)}
    tiles = {int(mapping['original_to_compact_tile_id'][str(t['id'])]):t
             for t in system['tiles'] if str(t['id']) in mapping['original_to_compact_tile_id']}
    meanings = [decode_label(g) for g in labels]
    parsed = [(g,e) for g,e in enumerate(meanings) if e is not None]
    assert len({e for _,e in parsed}) == len(parsed), 'Semantic glue decoder must be injective.'

    glue = [HEADER, 'import LogstarSquare.NativeSourceTiles\nimport LogstarSquare.LocalClosure\n\n', SETTINGS, NS]
    for g,e in parsed:
        glue.append(f'def ng{g:04d} : Glue := {e}\n')
    glue.append('\ndef frozenNativeGlueData : Array (Option Glue) := #[\n')
    glue.append(',\n'.join(f'  some ng{g:04d}' if e is not None else '  none' for g,e in enumerate(meanings)))
    glue.append('\n]\n\ndef frozenNativeDecode (g : Nat) : Option Glue := frozenNativeGlueData[g]?.getD none\n\n')
    glue.append('theorem frozenNativeGlueData_size : frozenNativeGlueData.size = 1187 := rfl\n\n')
    for g,e in enumerate(meanings):
        result = f'some ng{g:04d}' if e is not None else 'none'
        glue.append(f'theorem ng{g:04d}_decode : frozenNativeDecode {g} = {result} := rfl\n')
    glue.append('\ndef frozenNativeEncode : Glue → Nat\n')
    for g,e in parsed:
        glue.append(f'  | {e} => {g}\n')
    glue.append('  | _ => 0\n\n')
    glue.append('def NativeDecodeInverseAt (g : Nat) : Prop :=\n  match frozenNativeDecode g with\n  | none => True\n  | some meaning => frozenNativeEncode meaning = g\n\n')
    for g,e in enumerate(meanings):
        tail = 'rfl' if e is not None else 'trivial'
        glue.append(f'theorem ni{g:04d} : NativeDecodeInverseAt {g} := by\n  unfold NativeDecodeInverseAt\n  rw [ng{g:04d}_decode]\n  exact {tail}\n')
    invchunks=[]
    for j,start in enumerate(range(0,len(labels),96)):
        stop=min(len(labels),start+96)
        alias=f'nativeInverseChunk{j:02d}'
        invchunks.append(alias)
        glue.append(f'\ndef {alias} : List Nat := [{", ".join(map(str,range(start,stop)))}]\n')
        glue.append(f'theorem {alias}_valid : Every NativeDecodeInverseAt {alias} :=\n  {every_term([f"ni{g:04d}" for g in range(start,stop)])}\n')
    glue.append('\ntheorem frozenNativeDecode_inverse_all : Every NativeDecodeInverseAt (List.range 1187) := by\n')
    glue.append(f'  have he : {right_append(invchunks)} = List.range 1187 := rfl\n')
    glue.append(f'  exact Eq.mp (congrArg (Every NativeDecodeInverseAt) he) {append_term([x+"_valid" for x in invchunks])}\n')
    glue.append('''
theorem frozenNativeDecode_inverse {g : Nat} {meaning : Glue}
    (h : frozenNativeDecode g = some meaning) : frozenNativeEncode meaning = g := by
  by_cases hg : g < 1187
  · have hi := frozenNativeDecode_inverse_all.sound g (List.mem_range.mpr hg)
    simpa only [NativeDecodeInverseAt, h] using hi
  · have hge : frozenNativeGlueData.size ≤ g := by rw [frozenNativeGlueData_size]; omega
    have hz : frozenNativeDecode g = none := by
      simp only [frozenNativeDecode, Array.getElem?_eq_none hge, Option.getD_none]
    rw [hz] at h
    cases h

theorem frozenNativeDecode_injective {g h : Nat} {meaning : Glue}
    (hg : frozenNativeDecode g = some meaning) (hh : frozenNativeDecode h = some meaning) : g = h :=
  (frozenNativeDecode_inverse hg).symm.trans (frozenNativeDecode_inverse hh)
''')
    glue.append(END)
    write_file(OUT / 'FrozenNativeGlues.lean', ''.join(glue))

    records=[]
    kinds=Counter()
    for t in range(332,1388):
        edges=tiles[t]['edges']
        kind,rule=infer_rule(edges)
        kinds[kind]+=1
        gids=[label_ids[g] for g in edges]
        assert all(meanings[g] is not None for g in gids), (t,gids)
        records.append((t,rule,gids))
    chunks=[]
    for j,start in enumerate(range(0,len(records),64)):
        subset=records[start:start+64]
        module=f'NativeSourceRecords{j:02d}'
        alias=f'nativeRecordsChunk{j:02d}'
        chunks.append(alias)
        imports='import LogstarSquare.Generated.FrozenNativeGlues\nimport LogstarSquare.Generated.TileViews24\nimport LogstarSquare.NativeSourceAdmissibleRules\n'
        if j:
            imports+=f'import LogstarSquare.Generated.NativeSourceRecords{j-1:02d}\n'
        text=[HEADER,imports,'\n',SETTINGS,NS]
        for t,rule,gids in subset:
            text.append(f'def nr{t:04d} : TileRecord := ⟨{t}, {rule}⟩\n')
            text.append(f'theorem nr{t:04d}_valid : (nr{t:04d}).Valid freeSystem frozenNativeDecode := by\n')
            text.append(f'  apply TileRecord.valid_of_view (view := tv{t:04d})\n')
            text.append(f'  · change {t} < 1549\n    decide\n  · decide +kernel\n  · exact tv{t:04d}_valid\n')
            text.append('  · intro d\n    cases d\n')
            for g in gids:
                text.append(f'    · exact ng{g:04d}_decode\n')
            text.append(f'theorem nr{t:04d}_admissible : (nr{t:04d}).rule.admissibleB = true := by decide +kernel\n')
            text.append('\n')
        text.append(f'def {alias} : List TileRecord := [{", ".join(f"nr{t:04d}" for t,_,_ in subset)}]\n')
        text.append(f'theorem {alias}_valid : Every (TileRecord.Valid freeSystem frozenNativeDecode) {alias} :=\n')
        text.append('  '+every_term([f'nr{t:04d}_valid' for t,_,_ in subset])+'\n')
        text.append(f'theorem {alias}_admissible : Every (fun r : TileRecord => r.rule.admissibleB = true) {alias} :=\n')
        text.append('  '+every_term([f'nr{t:04d}_admissible' for t,_,_ in subset])+'\n')
        text.append(END)
        write_file(OUT / f'{module}.lean', ''.join(text))

    top=[HEADER,f'import LogstarSquare.Generated.NativeSourceRecords{len(chunks)-1:02d}\n\n',SETTINGS,NS]
    top.append(f'def frozenNativeRecords : List TileRecord := {right_append(chunks)}\n\n')
    top.append('theorem frozen_native_records_valid : Every (TileRecord.Valid freeSystem frozenNativeDecode) frozenNativeRecords :=\n')
    top.append('  '+append_term([x+'_valid' for x in chunks])+'\n\n')
    top.append('theorem frozen_native_records_admissible : Every (fun r : TileRecord => r.rule.admissibleB = true) frozenNativeRecords :=\n')
    top.append('  '+append_term([x+'_admissible' for x in chunks])+'\n\n')
    top.append('theorem frozen_native_records_ids : frozenNativeRecords.map TileRecord.tile = List.range\' 332 1056 := rfl\n\n')
    top.append('theorem frozen_native_records_count : frozenNativeRecords.length = 1056 := rfl\n\n')
    top.append('''
/-- Every tile in the actual 1,056-type native interval is one of the
literal source constructors, with all four physical faces checked. -/
theorem frozen_native_rule_complete {t : Nat} (hlo : 332 ≤ t) (hhi : t < 1388) :
    ∃ rule : TileRule, rule.Valid ∧ ∀ d,
      frozenNativeDecode (freeSystem.edge t d) = some (rule.faces.edge d) := by
  have hm : t ∈ frozenNativeRecords.map TileRecord.tile := by
    rw [frozen_native_records_ids, List.mem_range']
    exact ⟨t - 332, by omega, by omega⟩
  obtain ⟨record, hr, ht⟩ := List.mem_map.mp hm
  have hv := frozen_native_records_valid.sound record hr
  exact ⟨record.rule, hv.2.1, by simpa only [ht] using hv.2.2⟩

/-- Numeric reconstruction of all four native faces from the independent
semantic constructors, using the checked injective glue codec. -/
theorem frozen_native_numeric_rule_complete {t : Nat} (hlo : 332 ≤ t) (hhi : t < 1388) :
    ∃ rule : TileRule, rule.Valid ∧ ∀ d,
      freeSystem.edge t d = frozenNativeEncode (rule.faces.edge d) := by
  obtain ⟨rule, hv, he⟩ := frozen_native_rule_complete hlo hhi
  exact ⟨rule, hv, fun d => (frozenNativeDecode_inverse (he d)).symm⟩
''')
    top.append(END)
    write_file(ROOT / 'LogstarSquare' / 'FrozenNativeSource.lean', ''.join(top))
    export_coverage(labels, records)
    export_internal(labels, tiles)
    report={'native_interval':[332,1388], 'native_types':len(records),
            'decoded_glues':len(parsed), 'rules_by_kind':dict(sorted(kinds.items())),
            'system_sha256':hashlib.sha256(system_raw).hexdigest(),
            'serialization_map_sha256':hashlib.sha256(mapping_path.read_bytes()).hexdigest(),
            'status':'Untrusted export. Kernel build required.'}
    (ROOT/'verification'/'native_source_export.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()

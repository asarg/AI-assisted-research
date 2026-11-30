#!/usr/bin/env python3
"""Check semantic native strengths using cached physical tile-view facts."""
import json
import generate_native_source_certificates as src
mapping=json.loads((src.ROOT/'certificates/serialization_map.json').read_text())
system=json.loads((src.ROOT/'certificates/inputs/system_713.json').read_text())
labels=mapping['glue_id_to_label']
label_ids={g:i for i,g in enumerate(labels)}
occ={}
for tile in system['tiles']:
    tid=mapping['original_to_compact_tile_id'].get(str(tile['id']))
    if tid is None:continue
    for d,g in zip(('north','east','south','west'),tile['edges']):
        if g in label_ids:occ.setdefault(label_ids[g],(int(tid),d))
parts=[]
for j,start in enumerate(range(0,1187,96)):
    stop=min(1187,start+96);alias=f'nativeWeightsChunk{j:02d}';parts.append(alias)
    s=[src.HEADER,'import LogstarSquare.NativeSourceWeights\nimport LogstarSquare.Generated.FrozenNativeGlues\nimport LogstarSquare.Generated.TileViews24\n']
    if j:s.append(f'import LogstarSquare.Generated.NativeWeights{j-1:02d}\n')
    s += ['\n',src.SETTINGS,src.NS]
    for g in range(start,stop):
        meaning=src.decode_label(labels[g])
        s.append(f'theorem ngw{g:04d} : ∀ meaning, frozenNativeDecode {g} = some meaning → freeSystem.strength {g} = meaning.weight := by\n')
        s.append(f'  intro meaning h\n  rw [ng{g:04d}_decode] at h\n')
        if meaning is None:
            s.append('  cases h\n');continue
        s.append('  have he := Option.some.inj h\n  subst meaning\n')
        if g==0:
            s.append('  rfl\n');continue
        t,d=occ[g]
        w=2 if meaning.startswith('.privateBond') else 1
        s.append(f'  have he : freeSystem.edge {t} .{d} = {g} := (tv{t:04d}_valid.labels .{d}).symm\n')
        s.append(f'  have hw : {w} = freeSystem.strength (freeSystem.edge {t} .{d}) := tv{t:04d}_valid.weights .{d}\n')
        s.append(f'  rw [he] at hw\n  exact hw.symm\n')
    s.append(f'\ndef {alias} : List Nat := [{", ".join(map(str,range(start,stop)))}]\n')
    s.append(f'theorem {alias}_valid : Every (fun g => ∀ meaning, frozenNativeDecode g = some meaning → freeSystem.strength g = meaning.weight) {alias} :=\n  '+src.every_term([f'ngw{g:04d}' for g in range(start,stop)])+'\n'+src.END)
    src.write_file(src.OUT/f'NativeWeights{j:02d}.lean',''.join(s))
s=[src.HEADER,f'import LogstarSquare.Generated.NativeWeights{len(parts)-1:02d}\n\n',src.SETTINGS,src.NS]
s.append('def nativeWeightIDs : List Nat := '+src.right_append(parts)+'\n')
s.append('theorem nativeWeightIDs_eq : nativeWeightIDs = List.range 1187 := rfl\n')
s.append('theorem nativeWeightIDs_valid : Every (fun g => ∀ meaning, frozenNativeDecode g = some meaning → freeSystem.strength g = meaning.weight) nativeWeightIDs :=\n  '+src.append_term([p+'_valid' for p in parts])+'\n')
s.append('''
theorem frozen_native_decode_bound {g : Nat} {meaning : Glue}
    (hg : frozenNativeDecode g = some meaning) : g < 1187 := by
  by_cases hb : g < 1187
  · exact hb
  · have he : frozenNativeDecode g = none := by
      unfold frozenNativeDecode
      rw [Array.getElem?_eq_none (by rw [frozenNativeGlueData_size]; omega)]
      rfl
    rw [he] at hg
    cases hg

theorem frozen_native_decode_weight {g : Nat} {meaning : Glue}
    (hg : frozenNativeDecode g = some meaning) : freeSystem.strength g = meaning.weight := by
  have hm : g ∈ nativeWeightIDs := by
    rw [nativeWeightIDs_eq]
    exact List.mem_range.mpr (frozen_native_decode_bound hg)
  exact nativeWeightIDs_valid.sound g hm meaning hg
'''+src.END)
src.write_file(src.ROOT/'LogstarSquare/FrozenNativeWeights.lean',''.join(s))
print('Exported 1187 kernel-checked weight facts.')

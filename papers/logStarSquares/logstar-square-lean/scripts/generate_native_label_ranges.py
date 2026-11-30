#!/usr/bin/env python3
"""Finite internal-label namespace range certificates, checked by Lean."""
import generate_native_source_certificates as src
import json
labels=json.loads((src.ROOT/'certificates/serialization_map.json').read_text())['glue_id_to_label']
parts=[]
for j,start in enumerate(range(0,1187,96)):
    stop=min(1187,start+96); alias=f'nativeRangeChunk{j:02d}'; parts.append(alias)
    s=[src.HEADER,'import LogstarSquare.NativeSourceInternal\nimport LogstarSquare.Generated.FrozenNativeGlues\n']
    if j:s.append(f'import LogstarSquare.Generated.NativeLabelRanges{j-1:02d}\n')
    s += ['\n',src.SETTINGS,src.NS]
    for g in range(start,stop):
        s.append(f'theorem ngr{g:04d} : internalLabelB frozenNativeDecode {g} = true → 239 < {g} ∧ {g} < 1187 := by\n')
        if labels[g] and ':SOURCE_NATIVE:' in labels[g]:
            s.append('  intro _\n  decide +kernel\n')
        else:
            s.append(f'  unfold internalLabelB\n  rw [ng{g:04d}_decode]\n  intro h\n  cases h\n')
    s.append(f'\ndef {alias} : List Nat := [{", ".join(map(str,range(start,stop)))}]\n')
    s.append(f'theorem {alias}_valid : Every (fun g => internalLabelB frozenNativeDecode g = true → 239 < g ∧ g < 1187) {alias} :=\n  '+src.every_term([f'ngr{g:04d}' for g in range(start,stop)])+'\n'+src.END)
    src.write_file(src.OUT/f'NativeLabelRanges{j:02d}.lean',''.join(s))
s=[src.HEADER,f'import LogstarSquare.Generated.NativeLabelRanges{len(parts)-1:02d}\n\n',src.SETTINGS,src.NS]
s.append('def nativeRangeIDs : List Nat := '+src.right_append(parts)+'\n')
s.append('theorem nativeRangeIDs_eq : nativeRangeIDs = List.range 1187 := rfl\n')
s.append('theorem nativeRangeIDs_valid : Every (fun g => internalLabelB frozenNativeDecode g = true → 239 < g ∧ g < 1187) nativeRangeIDs :=\n  '+src.append_term([p+'_valid' for p in parts])+'\n')
s.append('''
theorem frozen_native_internal_label_range {g : Nat}
    (hg : internalLabelB frozenNativeDecode g = true) : 239 < g ∧ g < 1187 := by
  by_cases hb : g < 1187
  · have hm : g ∈ nativeRangeIDs := by rw [nativeRangeIDs_eq]; exact List.mem_range.mpr hb
    exact nativeRangeIDs_valid.sound g hm hg
  · have he : frozenNativeDecode g = none := by
      unfold frozenNativeDecode
      rw [Array.getElem?_eq_none (by rw [frozenNativeGlueData_size]; omega)]
      rfl
    unfold internalLabelB at hg
    rw [he] at hg
    cases hg
'''+src.END)
src.write_file(src.ROOT/'LogstarSquare/FrozenNativeRanges.lean',''.join(s))
print('Exported exhaustive native internal label namespace range checks.')

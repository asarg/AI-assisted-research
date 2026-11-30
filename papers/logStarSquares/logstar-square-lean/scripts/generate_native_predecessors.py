#!/usr/bin/env python3
"""Export finite native dependency witnesses; Lean checks actual reader masks and hulls."""
from pathlib import Path
import json,re
import generate_native_source_certificates as src
ROOT=src.ROOT
OUT=src.OUT
mp=json.loads((ROOT/'certificates/serialization_map.json').read_text())
sys=json.loads((ROOT/'certificates/inputs/system_713.json').read_text())
tiles={int(mp['original_to_compact_tile_id'][str(t['id'])]):t for t in sys['tiles'] if str(t['id']) in mp['original_to_compact_tile_id']}
atom_data=(OUT/'FrozenAtomData.lean').read_text()
addresses={int(t):(int(k),int(x),int(y)) for t,k,x,y in re.findall(r'theorem frozenAtomAddress(\d+)_eq : frozenAtomAddress \d+ = some ⟨(\d+), ⟨(-?\d+), (-?\d+)⟩⟩',atom_data)}
chunks=[]
for j,start in enumerate(range(332,1388,64)):
    stop=min(1388,start+64)
    alias=f'nativeRecordsChunk{j:02d}_predecessors'; chunks.append(alias)
    text=[src.HEADER,'import LogstarSquare.NativeSourcePredecessor\nimport LogstarSquare.Generated.NativeSourceRecords16\nimport LogstarSquare.Generated.FrozenAtomData\nimport LogstarSquare.Generated.FrozenAtomReaderViews12\n']
    if j: text.append(f'import LogstarSquare.Generated.NativePredecessors{j-1:02d}\n')
    text += ['\n',src.SETTINGS,src.NS,'open Ports PrivateAtoms\n\n']
    for t in range(start,stop):
        kind,rule=src.infer_rule(tiles[t]['edges'])
        text.append(f'theorem np{t:04d} : nr{t:04d}.PredecessorCertified freeSystem frozenReader frozenAtom frozenAtomAddress := by\n  intro d hd\n')
        if kind=='initialBottom':
            text.append('  cases hd\n')
            continue
        d='south' if kind in ['initialHeader','upBottomHeader','upBit','upTopHeader','topLeft'] else 'west' if kind in ['topRight','bottomRight'] else 'north'
        opp={'south':'north','north':'south','west':'east'}[d]
        text.append(f'  change some .{d} = some d at hd\n  have he : d = .{d} := (Option.some.inj hd).symm\n  subst d\n')
        if kind in ['initialHeader','topRight','bottomRight']:
            k,x,y=addresses[t]; pk,px,py=addresses[t-1]
            assert k==pk
            text.append(f'  refine Or.inr ⟨⟨{k}, ⟨{x}, {y}⟩⟩, ⟨⟨{px}, {py}⟩, {t-1}⟩, frozenAtomAddress{t:04d}_eq, ?_, rfl, ?_⟩\n')
            text.append(f'  · rw [frozenAtom{k:03d}_eq]\n    decide +kernel\n')
            text.append(f'  · exact (tv{t-1:04d}_valid.labels .{opp}).symm.trans (tv{t:04d}_valid.labels .{d})\n')
        else:
            text.append(f'  exact Or.inl ((frozenReaderMask{t:04d}_valid .{d}).mpr (by decide +kernel))\n')
    text.append(f'\ntheorem {alias} : Every (TileRecord.PredecessorCertified freeSystem frozenReader frozenAtom frozenAtomAddress) nativeRecordsChunk{j:02d} :=\n  ')
    text.append(src.every_term([f'np{t:04d}' for t in range(start,stop)])+'\n'+src.END)
    src.write_file(OUT/f'NativePredecessors{j:02d}.lean',''.join(text))
text=[src.HEADER,'import LogstarSquare.FrozenNativeSource\nimport LogstarSquare.FrozenNativeInternal\n',f'import LogstarSquare.Generated.NativePredecessors{len(chunks)-1:02d}\n\n',src.SETTINGS,src.NS,'open Ports PrivateAtoms\n\n']
text.append('theorem frozen_native_records_predecessors : Every (TileRecord.PredecessorCertified freeSystem frozenReader frozenAtom frozenAtomAddress) frozenNativeRecords :=\n  '+src.append_term(chunks)+'\n\n')
text.append('''
/-- Every literal native type has all faces and its actual dependency
certified. No target placement or production order is assumed. -/
theorem frozen_native_record_complete {t : Nat} (ht : NativeTile t) :
    ∃ rule : TileRule,
      (⟨t, rule⟩ : TileRecord).Valid freeSystem frozenNativeDecode ∧
      (⟨t, rule⟩ : TileRecord).PredecessorCertified freeSystem frozenReader frozenAtom frozenAtomAddress := by
  have hm : t ∈ frozenNativeRecords.map TileRecord.tile := by
    rw [frozen_native_records_ids, List.mem_range']
    exact ⟨t - 332, by obtain ⟨_, _⟩ := ht; omega, by obtain ⟨_, _⟩ := ht; omega⟩
  obtain ⟨record, hr, ht⟩ := List.mem_map.mp hm
  have hv := frozen_native_records_valid.sound record hr
  have hp := frozen_native_records_predecessors.sound record hr
  rcases record with ⟨t', rule⟩
  dsimp at ht
  subst t'
  exact ⟨rule, hv, hp⟩

noncomputable def frozenNativeRule (t : Nat) : TileRule := by
  classical
  exact if ht : NativeTile t then Classical.choose (frozen_native_record_complete ht) else default

theorem frozenNativeRule_spec {t : Nat} (ht : NativeTile t) :
    (⟨t, frozenNativeRule t⟩ : TileRecord).Valid freeSystem frozenNativeDecode ∧
      (⟨t, frozenNativeRule t⟩ : TileRecord).PredecessorCertified freeSystem frozenReader frozenAtom frozenAtomAddress := by
  classical
  simpa only [frozenNativeRule, dif_pos ht] using Classical.choose_spec (frozen_native_record_complete ht)

/-- Actual native predecessors are present in any finite reader-saturated,
atom-owned assembly. Their own type is native and their literal opposing
faces match. This includes private right leaves via the owned left hull. -/
theorem frozen_native_physical_predecessor {A : Assembly}
    (hA : wellFormedB freeSystem A = true)
    (hR : ReaderSaturated freeSystem frozenReader A)
    (hO : OwnsAtoms freeSystem frozenAtom frozenAtomAddress A)
    {c : Cell} (hc : c ∈ A) (ht : NativeTile c.tile) {d : Dir}
    (hd : (frozenNativeRule c.tile).predecessor = some d) :
    ∃ b ∈ A, b.pos = c.pos.add d.step ∧ NativeTile b.tile ∧
      (frozenNativeRule b.tile).faces.edge d.opposite = (frozenNativeRule c.tile).faces.edge d := by
  have hs := (frozenNativeRule_spec ht).2.supplied hR hO hc hd
  obtain ⟨b, hb, hp, he⟩ := hs
  have hcdecode := (frozenNativeRule_spec ht).1.2.2 d
  have hbdecode : frozenNativeDecode (freeSystem.edge b.tile d.opposite) =
      some ((frozenNativeRule c.tile).faces.edge d) := he ▸ hcdecode
  have hint : internalLabelB frozenNativeDecode (freeSystem.edge b.tile d.opposite) = true := by
    unfold internalLabelB
    rw [hbdecode]
    exact TileRule.predecessor_internal hd
  have htb := frozen_native_internal_face_owner
    (((wellFormedB_iff _ _).mp hA).2.1 b hb) d.opposite hint
  have hd' := (frozenNativeRule_spec htb).1.2.2 d.opposite
  exact ⟨b, hb, hp, htb, Option.some.inj (hd'.symm.trans hbdecode)⟩
''')
text.append(src.END)
src.write_file(ROOT/'LogstarSquare/FrozenNativePredecessor.lean',''.join(text))
print('Exported 1056 actual native predecessor reasons in 17 chunks.')

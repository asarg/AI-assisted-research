#!/usr/bin/env python3
"""Emit typed primitive root and finite support-order kernel certificates.

Python proposes the grouping and order. Lean independently checks the actual
selected cells, atom hulls/addresses, physical ports, complete cell coverage,
and every earlier-block support witness.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path

from generate_closure_certificates import load_data
from generate_private_atoms import source, save, chunk_every, DIR, STEP
from export_frozen_data import cell, pos

ROOT = Path(__file__).resolve().parents[1]


def mem_proof(index):
    result = "List.mem_cons.mpr (Or.inl rfl)"
    for _ in range(index):
        result = f"List.mem_cons.mpr (Or.inr ({result}))"
    return result


def port(p):
    x, y, d, g = p
    return f"⟨{pos(x, y)}, .{DIR[d]}, {g}⟩"


def main():
    aa, tiles, _ = load_data()
    system = json.loads((ROOT / 'certificates/inputs/system_713.json').read_text())
    ann = json.loads((ROOT / 'certificates/inputs/system_713_annotations.json').read_text())
    own = [t for t in system['tiles'] if t['level'] > 0]
    ids = {t['id']: i for i, t in enumerate(own)}
    readers = {ids[t['id']]: ann['tile_roles'][str(t['id'])]['reader_sides'] for t in own}
    address = {ids[int(t)]: (a['atom_id'], tuple(xy))
               for a in ann['private_atoms'] for t, xy in a['coordinates'].items()}
    atom_ports = {}
    for atom in ann['private_atoms']:
        ports = []
        for ot in atom['tile_ids']:
            t = ids[ot]
            x, y = atom['coordinates'][str(ot)]
            for d in sorted(readers[t]):
                dx, dy = STEP[d]
                ports.append((x + dx, y + dy, (d + 2) % 4, tiles[t][d]))
        assert len(ports) == 2
        atom_ports[atom['atom_id']] = ports

    def rv(c):
        x, y, t = c
        return f"⟨{cell(x, y, t)}, tv{t:04d}, frozenReaderMask{t:04d}⟩"

    def av(c):
        t = c[2]
        if t in address:
            k, xy = address[t]
            return f"⟨{rv(c)}, some ⟨{k}, {pos(*xy)}⟩, frozenAtom{k:03d}⟩"
        return f"⟨{rv(c)}, none, default⟩"

    certificates, hist, maximum_blocks = {}, Counter(), 0
    for i, a in enumerate(aa):
        cells = {(x, y): t for x, y, t in a}
        external = []
        for x, y, t in a:
            for d in sorted(readers[t]):
                dx, dy = STEP[d]
                if (x + dx, y + dy) not in cells:
                    external.append((x + dx, y + dy, (d + 2) % 4, tiles[t][d]))
        if len(external) != 2:
            continue
        members = defaultdict(list)
        for c in a:
            x, y, t = c
            if t in address:
                k, (ax, ay) = address[t]
                key = ('atom', k, x - ax, y - ay)
            else:
                key = ('monomer', t, x, y)
            members[key].append(c)
        ports = {}
        for key in members:
            kind, token, ox, oy = key
            if kind == 'atom':
                ports[key] = [(x + ox, y + oy, d, g) for x, y, d, g in atom_ports[token]]
            else:
                ports[key] = [(ox + STEP[d][0], oy + STEP[d][1], (d + 2) % 4, tiles[token][d])
                              for d in sorted(readers[token])]
            assert len(ports[key]) == 2 and ports[key][0] != ports[key][1]
        roots = [k for k in members if Counter(ports[k]) == Counter(external)]
        assert len(roots) == 1, (i, roots)
        order, done, remaining = [roots[0]], list(members[roots[0]]), set(members) - set(roots)
        while remaining:
            have = {(x, y): t for x, y, t in done}
            ready = [k for k in sorted(remaining) if all(
                (x, y) in have and tiles[have[x, y]][d] == g for x, y, d, g in ports[k])]
            assert ready, (i, order, remaining)
            k = ready[0]
            order.append(k)
            done.extend(members[k])
            remaining.remove(k)
        assert Counter(done) == Counter(a)
        hist[len(order)] += 1
        maximum_blocks = max(maximum_blocks, len(order))
        certificates[i] = [dict(key=k, cells=members[k], ports=ports[k]) for k in order]

    previous = None
    for chunk, start in enumerate(range(0, len(aa), 64)):
        name = f'FrozenPrimitiveDAG{chunk:02d}'
        imports = ['LogstarSquare.Generated.FrozenAtomComponents',
                   'LogstarSquare.Generated.FrozenReaderComponents', 'LogstarSquare.PrimitiveDAG']
        if previous:
            imports.append('LogstarSquare.Generated.' + previous)
        out = source(imports)
        out += 'open ReaderAttachment ReaderViewCertificates AtomViewCertificates PrimitiveDAG\n\n'
        if previous is None:
            out += '''def FrozenHasPrimitiveRoot (F : Assembly) : Prop :=
  (externalReaderPorts freeSystem frozenReaderB F).length = 2 →
    ∃ root rest, RootCertificate freeSystem frozenReaderB frozenAtom frozenAtomAddress F root rest

'''
        for i in range(start, min(start + 64, len(aa))):
            if i not in certificates:
                out += f'theorem frozenPrimitiveRoot{i:04d} : FrozenHasPrimitiveRoot asm{i:04d} := by\n'
                out += '  intro hlen\n  apply False.elim\n'
                out += f'  have hn : (viewExternalReaderPorts rav{i:04d}).length ≠ 2 := by decide +kernel\n'
                out += f'  exact hn (by simpa only [viewExternalReaderPorts_eq rav{i:04d}_valid, rav{i:04d}_erase] using hlen)\n\n'
                continue
            blocks = certificates[i]
            for bi, b in enumerate(blocks):
                pn = f'primitive{i:04d}_{bi:02d}'
                kind, token, ox, oy = b['key']
                template = f'frozenAtom{token:03d}' if kind == 'atom' else 'default'
                out += f'def {pn} : PrimitiveView :=\n  ⟨.{kind} {token}, {pos(ox, oy)}, ['
                out += ', '.join(av(c) for c in b['cells'])
                out += f'], {template}, {port(b["ports"][0])}, {port(b["ports"][1])}⟩\n'
                out += f'theorem {pn}_valid : PrimitiveViewValid freeSystem frozenReaderB frozenAtom frozenAtomAddress {pn} := by\n'
                out += '  constructor\n  · exact\n'
                for c in b['cells']:
                    out += f'      AtomAssemblyViewValid.cons (aav{i:04d}_valid _ ({mem_proof(aa[i].index(c))})) (\n'
                out += '      AtomAssemblyViewValid.nil freeSystem frozenReaderB frozenAtom frozenAtomAddress' + ')' * len(b['cells']) + '\n'
                if kind == 'atom':
                    out += f'  · intro k hk\n    change PrimitiveKind.atom {token} = PrimitiveKind.atom k at hk\n'
                    out += f'    cases PrimitiveKind.atom.inj hk\n    exact frozenAtom{token:03d}_eq\n'
                else:
                    out += '  · intro k hk\n    cases hk\n'
                out += f'theorem {pn}_block_valid : BlockValid freeSystem frozenReaderB frozenAtom frozenAtomAddress {pn}.block :=\n'
                out += f'  primitiveValid_of_view {pn}_valid (by decide +kernel)\n\n'

            # The actual earlier-cell views prove every downstream support;
            # they are not externally supplied order flags.
            earlier = list(blocks[0]['cells'])
            for bi, b in enumerate(blocks[1:], 1):
                prior = f'primitivePrior{i:04d}_{bi:02d}'
                out += f'def {prior} : ReaderAssemblyView := [' + ', '.join(rv(c) for c in earlier) + ']\n'
                out += f'theorem {prior}_valid : ReaderAssemblyViewValid freeSystem (maskRoles frozenReaderB) {prior} :=\n'
                for c in earlier:
                    out += f'  ReaderAssemblyViewValid.cons (rav{i:04d}_valid _ ({mem_proof(aa[i].index(c))})) (\n'
                out += '  ReaderAssemblyViewValid.nil freeSystem (maskRoles frozenReaderB)' + ')' * len(earlier) + '\n\n'
                earlier.extend(b['cells'])

            root = f'primitive{i:04d}_00.block'
            tail = '[' + ', '.join(f'primitive{i:04d}_{bi:02d}.block' for bi in range(1, len(blocks))) + ']'
            out += f'theorem primitiveCertificate{i:04d} : RootCertificate freeSystem frozenReaderB frozenAtom frozenAtomAddress asm{i:04d} {root} {tail} := by\n'
            out += '  refine ⟨?_, by decide +kernel, ?_, ?_⟩\n'
            out += '  · exact\n'
            for bi in range(len(blocks)):
                out += f'      Every.cons primitive{i:04d}_{bi:02d}_block_valid (\n'
            out += '      Every.nil' + ')' * len(blocks) + '\n'
            out += f'  · have hp : [{root}.support₁, {root}.support₂].Perm (viewExternalReaderPorts rav{i:04d}) := by decide +kernel\n'
            out += f'    simpa only [viewExternalReaderPorts_eq rav{i:04d}_valid, rav{i:04d}_erase] using hp\n'
            out += '  · exact\n'
            for bi in range(1, len(blocks)):
                pn, prior = f'primitive{i:04d}_{bi:02d}', f'primitivePrior{i:04d}_{bi:02d}'
                out += f'      SupportedBlocks.cons ((viewSuppliesB_iff {prior}_valid {pn}.block.support₁).mp (by decide +kernel))\n'
                out += f'        ((viewSuppliesB_iff {prior}_valid {pn}.block.support₂).mp (by decide +kernel)) (\n'
            out += '      SupportedBlocks.nil _' + ')' * (len(blocks) - 1) + '\n\n'
            out += f'theorem frozenPrimitiveRoot{i:04d} : FrozenHasPrimitiveRoot asm{i:04d} := by\n'
            out += f'  intro _\n  exact ⟨{root}, {tail}, primitiveCertificate{i:04d}⟩\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous])
    out += 'open ReaderAttachment PrimitiveDAG\n\n'
    out = chunk_every(out, 'frozenPrimitiveRootList', 'FrozenHasPrimitiveRoot',
                      [f'asm{i:04d}' for i in range(len(aa))],
                      [f'frozenPrimitiveRoot{i:04d}' for i in range(len(aa))])
    out += '''theorem frozenPrimitiveRootList_eq : frozenPrimitiveRootList = freeInventory := rfl

/-- Every exact two-reader free component has a typed unique root and a
complete acyclic order whose later supports are physically on earlier cells. -/
theorem frozen_primitive_root_certificate {F : Assembly} (hF : F ∈ freeInventory)
    (hlen : (externalReaderPorts freeSystem frozenReaderB F).length = 2) :
    ∃ root rest, RootCertificate freeSystem frozenReaderB frozenAtom frozenAtomAddress F root rest := by
  have h : Every FrozenHasPrimitiveRoot freeInventory :=
    Eq.mp (congrArg (Every FrozenHasPrimitiveRoot) frozenPrimitiveRootList_eq)
      frozenPrimitiveRootList_checked
  exact h.sound F hF hlen

theorem frozen_primitive_embedding_order {F H : Assembly} (hF : F ∈ freeInventory)
    (hlen : (externalReaderPorts freeSystem frozenReaderB F).length = 2)
    (hs : ∀ p ∈ externalReaderPorts freeSystem frozenReaderB F, Supplies freeSystem H p) :
    ∃ root rest, RootCertificate freeSystem frozenReaderB frozenAtom frozenAtomAddress F root rest ∧
      SupportedBlocks freeSystem H (root :: rest) := by
  obtain ⟨root, rest, hc⟩ := frozen_primitive_root_certificate hF hlen
  exact ⟨root, rest, hc, hc.supported_by_host hs⟩
'''
    save('FrozenPrimitiveDAG', out)
    summary = {'two_reader_entries': len(certificates), 'block_count_histogram': dict(sorted(hist.items())),
               'maximum_blocks': maximum_blocks, 'scope': 'Data-generation summary; all semantic assertions are separately kernel-checked.'}
    (ROOT / 'certificates/primitive_dag_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()

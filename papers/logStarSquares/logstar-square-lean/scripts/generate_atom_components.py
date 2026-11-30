#!/usr/bin/env python3
"""Generate finite typed reader and atom-docking certificates for every F.

All choices made here are untrusted serialized data. The generated Lean
declarations check complete physical cell/side views in the kernel.
"""
from __future__ import annotations

from pathlib import Path
import json

from generate_closure_certificates import load_data
from generate_private_atoms import source, save, chunk_every
from export_frozen_data import cell, pos

ROOT = Path(__file__).resolve().parents[1]


def main():
    assemblies, _, _ = load_data()
    previous = None
    for chunk, start in enumerate(range(0, len(assemblies), 96)):
        name = f"FrozenReaderComponents{chunk:02d}"
        imports = ["LogstarSquare.Generated.FrozenAtomReaderViews12",
                   "LogstarSquare.Generated.FrozenViews", "LogstarSquare.ReaderViewCertificates"]
        if previous:
            imports.append("LogstarSquare.Generated." + previous)
        out = source(imports)
        out += "open ReaderAttachment ReaderViewCertificates\n\n"
        for i in range(start, min(start + 96, len(assemblies))):
            a = assemblies[i]
            vals = [f"⟨{cell(x, y, t)}, tv{t:04d}, frozenReaderMask{t:04d}⟩" for x, y, t in a]
            out += f"def rav{i:04d} : ReaderAssemblyView := [" + ", ".join(vals) + "]\n"
            out += f"theorem rav{i:04d}_erase : eraseReaderView rav{i:04d} = asm{i:04d} := rfl\n"
            out += f"theorem rav{i:04d}_valid : ReaderAssemblyViewValid freeSystem (maskRoles frozenReaderB) rav{i:04d} :=\n"
            for _, _, t in a:
                out += f"  ReaderAssemblyViewValid.cons ⟨tv{t:04d}_valid, fun d => (frozenReaderB_iff {t} d).trans (frozenReaderMask{t:04d}_valid d)⟩ (\n"
            out += "  ReaderAssemblyViewValid.nil freeSystem (maskRoles frozenReaderB)" + ")" * len(a) + "\n"
            out += f"theorem frozenComponentReaders{i:04d} : ComponentReaderValid freeSystem frozenReaderB asm{i:04d} :=\n"
            out += f"  Eq.mp (congrArg (ComponentReaderValid freeSystem frozenReaderB) rav{i:04d}_erase)\n"
            out += f"    (componentReaderValid_of_view rav{i:04d}_valid (by decide +kernel))\n\n"
        save(name, out)
        previous = name
    out = source(["LogstarSquare.Generated." + previous, "LogstarSquare.LocalClosure"])
    out += "open ReaderAttachment ReaderViewCertificates\n\n"
    out = chunk_every(out, "frozenReaderComponentList", "ComponentReaderValid freeSystem frozenReaderB",
                      [f"asm{i:04d}" for i in range(len(assemblies))],
                      [f"frozenComponentReaders{i:04d}" for i in range(len(assemblies))])
    out += "theorem frozenReaderComponentList_eq : frozenReaderComponentList = freeInventory := rfl\n\n"
    out += """/-- Every literal free component has at most two oriented external reader
ports and every occupied reader is actually matched internally. -/
theorem frozen_component_reader_valid {A : Assembly} (hA : A ∈ freeInventory) :
    ComponentReaderValid freeSystem frozenReaderB A := by
  have h : Every (ComponentReaderValid freeSystem frozenReaderB) freeInventory :=
    Eq.mp (congrArg (Every (ComponentReaderValid freeSystem frozenReaderB))
      frozenReaderComponentList_eq) frozenReaderComponentList_checked
  exact h.sound A hA

theorem frozen_component_reader_valid_same_tiles {R : System}
    (hTiles : R.tiles = freeSystem.tiles) {A : Assembly} (hA : A ∈ freeInventory) :
    ComponentReaderValid R frozenReaderB A := by
  have hs : Ports.supportPort R = Ports.supportPort freeSystem := by
    funext c d
    simp only [Ports.supportPort, System.edge, hTiles]
  simpa only [ComponentReaderValid, ReadersAccounted, externalReaderPorts,
    Supplies, hs, System.edge, hTiles]
    using frozen_component_reader_valid hA
"""
    save("FrozenReaderComponents", out)

    # Typed atom views include each private tile's literal canonical offset.
    # Nonprivate cells have no address; they cannot silently acquire one.
    system = json.loads((ROOT / "certificates/inputs/system_713.json").read_text())
    ann = json.loads((ROOT / "certificates/inputs/system_713_annotations.json").read_text())
    own = [t for t in system["tiles"] if t["level"] > 0]
    ids = {t["id"]: i for i, t in enumerate(own)}
    address = {ids[int(t)]: (a["atom_id"], tuple(xy))
               for a in ann["private_atoms"] for t, xy in a["coordinates"].items()}
    previous = None
    for chunk, start in enumerate(range(0, len(assemblies), 96)):
        name = f"FrozenAtomComponents{chunk:02d}"
        imports = ["LogstarSquare.Generated.FrozenPrivateFaces", "LogstarSquare.AtomViewCertificates"]
        if previous:
            imports.append("LogstarSquare.Generated." + previous)
        out = source(imports)
        out += "open ReaderAttachment AtomViewCertificates CooperativeOwnership PrivateDocking\n\n"
        for i in range(start, min(start + 96, len(assemblies))):
            a = assemblies[i]
            vals = []
            for x, y, t in a:
                cv = f"⟨{cell(x, y, t)}, tv{t:04d}, frozenReaderMask{t:04d}⟩"
                if t in address:
                    k, xy = address[t]
                    vals.append(f"⟨{cv}, some ⟨{k}, {pos(*xy)}⟩, frozenAtom{k:03d}⟩")
                else:
                    vals.append(f"⟨{cv}, none, default⟩")
            out += f"def aav{i:04d} : AtomAssemblyView := [" + ", ".join(vals) + "]\n"
            out += f"theorem aav{i:04d}_erase : cells aav{i:04d} = asm{i:04d} := rfl\n"
            out += f"theorem aav{i:04d}_valid : AtomAssemblyViewValid freeSystem frozenReaderB frozenAtom frozenAtomAddress aav{i:04d} :=\n"
            for _, _, t in a:
                baseproof = f"⟨tv{t:04d}_valid, fun d => (frozenReaderB_iff {t} d).trans (frozenReaderMask{t:04d}_valid d)⟩"
                if t in address:
                    k, _ = address[t]
                    proof = f"AtomCellViewValid.of_some {baseproof} (by decide +kernel) frozenAtomAddress{t:04d}_eq frozenAtom{k:03d}_eq"
                else:
                    proof = f"AtomCellViewValid.of_none {baseproof} (by decide +kernel) frozenAtomAddress{t:04d}_eq"
                out += f"  AtomAssemblyViewValid.cons ({proof}) (\n"
            out += "  AtomAssemblyViewValid.nil freeSystem frozenReaderB frozenAtom frozenAtomAddress" + ")" * len(a) + "\n"
            atomprop = "fun F => (externalReaderPorts freeSystem frozenReaderB F).length = 2 → AtomsAccounted freeSystem frozenAtom frozenAtomAddress F (externalReaderPorts freeSystem frozenReaderB F)"
            out += f"theorem frozenComponentAtoms{i:04d} : ({atomprop}) asm{i:04d} :=\n"
            out += f"  Eq.mp (congrArg ({atomprop}) aav{i:04d}_erase)\n"
            out += f"    (atomsAccounted_of_view aav{i:04d}_valid (by decide +kernel))\n"
            out += f"theorem frozenComponentDocking{i:04d} : DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress asm{i:04d} :=\n"
            out += f"  Eq.mp (congrArg (DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress) aav{i:04d}_erase)\n"
            out += f"    (dockingCertificate_of_view aav{i:04d}_valid\n"
            out += "      (fun t ht d hp => (frozen_private_strength_iff t ht d).mp hp) (by decide +kernel))\n\n"
        save(name, out)
        previous = name
    out = source(["LogstarSquare.Generated." + previous, "LogstarSquare.LocalClosure"])
    out += "open ReaderAttachment AtomViewCertificates CooperativeOwnership PrivateDocking\n\n"
    out += "def FrozenComponentAtoms (F : Assembly) : Prop :=\n  (externalReaderPorts freeSystem frozenReaderB F).length = 2 →\n    AtomsAccounted freeSystem frozenAtom frozenAtomAddress F (externalReaderPorts freeSystem frozenReaderB F)\n\n"
    out = chunk_every(out, "frozenAtomComponentList", "FrozenComponentAtoms",
                      [f"asm{i:04d}" for i in range(len(assemblies))],
                      [f"frozenComponentAtoms{i:04d}" for i in range(len(assemblies))])
    out += "theorem frozenAtomComponentList_eq : frozenAtomComponentList = freeInventory := rfl\n\n"
    out += """theorem frozen_component_atoms_accounted {A : Assembly} (hA : A ∈ freeInventory)
    (hlen : (externalReaderPorts freeSystem frozenReaderB A).length = 2) :
    AtomsAccounted freeSystem frozenAtom frozenAtomAddress A (externalReaderPorts freeSystem frozenReaderB A) := by
  have h : Every FrozenComponentAtoms freeInventory :=
    Eq.mp (congrArg (Every FrozenComponentAtoms) frozenAtomComponentList_eq)
      frozenAtomComponentList_checked
  exact h.sound A hA hlen

"""
    dockingprop = "DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress"
    out = chunk_every(out, "frozenDockingComponentList", dockingprop,
                      [f"asm{i:04d}" for i in range(len(assemblies))],
                      [f"frozenComponentDocking{i:04d}" for i in range(len(assemblies))])
    out += "theorem frozenDockingComponentList_eq : frozenDockingComponentList = freeInventory := rfl\n\n"
    out += """theorem frozen_component_docking_certificate {A : Assembly} (hA : A ∈ freeInventory) :
    DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress A := by
  have h : Every (DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress) freeInventory :=
    Eq.mp (congrArg (Every (DockingCertificate freeSystem frozenPrivate frozenReaderB frozenAtom frozenAtomAddress))
      frozenDockingComponentList_eq) frozenDockingComponentList_checked
  exact h.sound A hA

theorem frozen_component_atoms_accounted_same_tiles {R : System}
    (hTiles : R.tiles = freeSystem.tiles) {A : Assembly} (hA : A ∈ freeInventory)
    (hlen : (externalReaderPorts R frozenReaderB A).length = 2) :
    AtomsAccounted R frozenAtom frozenAtomAddress A (externalReaderPorts R frozenReaderB A) := by
  have hs : Ports.supportPort R = Ports.supportPort freeSystem := by
    funext c d
    simp only [Ports.supportPort, System.edge, hTiles]
  have hlen' : (externalReaderPorts freeSystem frozenReaderB A).length = 2 := by
    simpa only [externalReaderPorts, hs] using hlen
  simpa only [AtomsAccounted, SuppliedOrExternal, Supplies, externalReaderPorts, hs,
    System.edge, hTiles] using frozen_component_atoms_accounted hA hlen'

theorem frozen_component_docking_certificate_same_tiles {R : System}
    (hTiles : R.tiles = freeSystem.tiles) {A : Assembly} (hA : A ∈ freeInventory) :
    DockingCertificate R frozenPrivate frozenReaderB frozenAtom frozenAtomAddress A := by
  simpa only [DockingCertificate, System.edge, hTiles]
    using frozen_component_docking_certificate hA
"""
    save("FrozenAtomComponents", out)


if __name__ == "__main__":
    main()

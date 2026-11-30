#!/usr/bin/env python3
"""Package the verified source checkpoint and its scoped validation records.

Run scripts/verify.py first. Packaging rejects any subsequently changed,
added, or removed source file. Build caches are deliberately excluded.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    project = Path(__file__).resolve().parents[1]
    out = args.out or project.parent / "logstar_square_lean.zip"
    summary = json.loads((project / "verification" / "summary.json").read_text())
    expected = summary["source_sha256"]
    actual = {
        str(p.relative_to(project)): digest(p)
        for p in sorted(project.rglob("*"))
        if p.is_file()
        and not any(part in p.parts for part in [".lake", "verification", "__pycache__"])
    }
    if actual != expected:
        changed = sorted(k for k in actual.keys() | expected.keys()
                         if actual.get(k) != expected.get(k))
        raise SystemExit("Source differs from the verified checkpoint: " + ", ".join(changed))
    for name in ["build", "axioms", "toolchain"]:
        if summary["checks"][name]["returncode"] != 0:
            raise SystemExit("Required validation did not pass: " + name)
    files = [
        p for p in sorted(project.rglob("*"))
        if p.is_file()
        and not any(part in p.parts for part in [".lake", "__pycache__", ".git"])
    ]
    if project == out.parent or project in out.parents:
        raise SystemExit("Write the archive outside the source directory")
    out.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for p in files:
            archive.write(p, Path(project.name) / p.relative_to(project))
    with zipfile.ZipFile(out) as archive:
        failure = archive.testzip()
        if failure is not None:
            raise SystemExit("Archive CRC check failed: " + failure)
    print(json.dumps({
        "archive": str(out.resolve()),
        "archive_entries": len(files),
        "verified_source_files": len(actual),
        "bytes": out.stat().st_size,
        "sha256": digest(out),
        "results_audited": summary["checks"]["axioms"]["results_audited"],
        "whole_root_fresh_replay_requested": summary["kernel_replay_requested"],
    }, indent=2))


if __name__ == "__main__":
    main()

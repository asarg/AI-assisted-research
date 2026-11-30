#!/usr/bin/env python3
"""Rebuild and audit the Lean milestone without trusting external evaluations."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import time
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--recheck", action="store_true", help="replay compiled proofs with Lean's kernel rechecker")
    parser.add_argument("--lake", help="absolute path to the pinned Lake executable; defaults to PATH lookup")
    args = parser.parse_args()
    project = Path(__file__).resolve().parents[1]
    lake = args.lake or shutil.which("lake")
    if lake is None:
        raise SystemExit("lake is not on PATH; install the pinned Lean toolchain first")
    reports = project / "verification"
    reports.mkdir(exist_ok=True)
    summary_path = reports / "summary.json"
    # Never leave a previous successful summary beside a failed fresh run.
    summary_path.unlink(missing_ok=True)
    results = {}

    def run(name: str, command: list[str]) -> str:
        start = time.monotonic()
        p = subprocess.run(command, cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = p.stdout
        (reports / f"{name}.log").write_text(output)
        results[name] = {"command": command, "returncode": p.returncode,
                         "elapsed_seconds": round(time.monotonic() - start, 3)}
        print(f"{name}: exit {p.returncode} ({results[name]['elapsed_seconds']} s)", flush=True)
        if p.returncode:
            print(output)
            raise SystemExit(p.returncode)
        return output

    version = run("toolchain", [lake, "env", "lean", "--version"])
    run("build", [lake, "build"])
    axioms = run("axioms", [lake, "env", "lean", "ProofAudit.lean"])
    required_audits = {
        "LogstarSquare.Generated.frozen_face_coverage",
        "LogstarSquare.Generated.frozen_index_closed",
        "LogstarSquare.Generated.frozen_inventory_exact",
        "LogstarSquare.Generated.frozen_producible_size_le_nine",
        "LogstarSquare.Producible.stable",
        "LogstarSquare.Generated.restored_inventory_exact",
        "LogstarSquare.Compiler.parameters_valid",
        "LogstarSquare.Compiler.compiledSystem_tile_bound",
        "LogstarSquare.Compiler.compiledSystem_nonnull_face_positive",
        "LogstarSquare.Compiler.compiled_free_inventory_exact",
        "LogstarSquare.Compiler.compiledSystem_base_free_exact",
        "LogstarSquare.CompilerInterface.frozen_distinct_no_legal_merge",
        "LogstarSquare.Generated.frozen_multiple_child_entry_private_duple",
        "LogstarSquare.Generated.frozen_physical_polarity",
        "LogstarSquare.Compiler.compiledSystem_pure_base_located",
        "LogstarSquare.CurrentHistory.all_actual_histories",
        "LogstarSquare.CurrentHistory.native_base_containing_target",
        "LogstarSquare.Compiler.selectedSquareSystem_targetCover",
        "LogstarSquare.Compiler.logstar_square_exists",
        "LogstarSquare.Compiler.even_temperature_logstar_square_exists",
        "LogstarSquare.Compiler.every_producer_completes",
        "LogstarSquare.Compiler.every_terminal_is_square",
        "LogstarSquare.Compiler.strongSquareSystem_logstar_asymptotic",
    }
    missing_audits = {
        name for name in required_audits
        if not re.search(
            rf"^'{re.escape(name)}' (?:depends on axioms:|does not depend on any axioms)",
            axioms, re.M)
    }
    if missing_audits:
        raise SystemExit("Missing required axiom audits: " + ", ".join(sorted(missing_audits)))
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    reported_axioms = {
        item.strip()
        for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", axioms, re.S)
        for item in group.split(",") if item.strip()
    }
    if reported_axioms - allowed_axioms:
        raise SystemExit("Nonstandard axiom dependencies: " + ", ".join(sorted(reported_axioms - allowed_axioms)))
    results["axioms"]["reported_axioms"] = sorted(reported_axioms)
    results["axioms"]["results_audited"] = len(re.findall(
        r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", axioms, re.M))
    if args.recheck:
        run("kernel_replay", [lake, "env", "leanchecker", "--fresh", "--verbose", "LogstarSquare"])
    manifest = {}
    for p in sorted(project.rglob("*")):
        if not p.is_file() or any(x in p.parts for x in [".lake", "verification", "__pycache__"]):
            continue
        manifest[str(p.relative_to(project))] = hashlib.sha256(p.read_bytes()).hexdigest()
    summary = {
        "scope": "Complete all-size strong square-assembly theorem for ordinary singleton-start positive-glue 2HAM: for every n>0 the productive restriction has at most 506944+1549*floorLogStar(n) tile types, temperature 16*n, an actual terminal n-square, and every producer grows by actual legal mergers to a terminal n-square. Every terminal producer has exact square shape. The theorem also holds at every even temperature at least 16*n. Unrestricted actual history classification, base-containing native target containment, productive selected target cover, and explicit eventual multiplicative log-star bound are all proved. The finite productive palette selector is classical/noncomputable; no executable palette extraction or unique typed interior is claimed.",
        "toolchain_output": version.strip(),
        "checks": results,
        "kernel_replay_requested": args.recheck,
        "source_sha256": manifest,
    }
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()

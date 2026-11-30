# Huge Squares, Hot Tiles, Tiny Logs

## N × N Squares with Log-Star Tile Complexity in the High-Temperature Two-Handed Assembly Model

This project studies how few distinct tile types are needed to assemble an exact square in the two-handed assembly model (2HAM). For every positive integer $N$, the construction gives an $N\times N$ square using $O(\log^* N)$ tile types at a single temperature $\tau=16N$, with nonnegative glue strengths. Every producible assembly has a growth path to a terminal square of the prescribed size; different terminal squares may have different internal tile assignments.

The construction improves the $O(2^{\log^* N})$ upper bound of [Schweller, Winslow, and Wylie (2019)](https://doi.org/10.1007/s00453-019-00573-w). It reuses one recursively constructed square in two counting phases whose row heights differ by one. Their lengths correct the final height without a second recursive tile set, changing the tile-count recurrence to $T(N)\le T(O(\log N))+O(1)$.

## Contributions

- **Human contributions — The Authors:** posed and directed the research problem and participated in the iterative mathematical discussion that developed and refined the construction and its arguments. The human authors are responsible for the mathematical claims and final presentation.
- **AI contributions — GPT-6 Astra:** contributed to developing and refining the construction and proof arguments through a collaborative back-and-forth with the human author, and assisted with the written exposition. The AI interaction was part of the research process. The companion materials make the resulting arguments and formal statements available for inspection.

## Files

| File | Contents |
| --- | --- |
| [logstar_2ham.pdf](logstar_2ham.pdf) | Concise illustrated overview, including the abstract, related work, construction comparison, and AI-use statement. |
| [logstar_2ham_full_writeup.pdf](logstar_2ham_full_writeup.pdf) | Expanded 45-page research draft, *One Recursive Square Suffices*, with the detailed construction and additional lower-bound discussion. |
| [logstar_square_lean.zip](logstar_square_lean.zip) | Lean source archive, including its own README, build instructions, theorem statements, and recorded verification results. Extracts to `logstar-square-lean/`. |
| [main.tex](main.tex) and [references_added.bib](references_added.bib) | LaTeX source and bibliography for the concise overview. |
| [figures/](figures/) | Original and modified construction schematics in PDF, SVG, and PNG formats. |
| [make_figures.py](make_figures.py) and [BUILDING.md](BUILDING.md) | Figure-generation script and instructions for compiling the overview. |

Start with `paper.pdf` for the construction's main idea and comparison with the earlier bound; use the full write-up and Lean archive for the detailed development.

## Current status

The concise paper is an overview of the upper-bound construction. Its arithmetic explanation and schematics are supplemented by the detailed write-up and formal development.

The Lean archive describes a complete strong square-assembly theorem, `LogstarSquare.Compiler.logstar_square_exists`, with the explicit bound

$$|T_N| \le 506944 + 1549\,\lambda(N), \qquad \tau_N=16N,$$

where $\lambda$ iterates the floor binary logarithm until the value is at most one. The theorem concerns exact square domains and completion of every producer. Its finite productive tile-set restriction uses classical choice, so the formalized existence result does not provide an extracted executable algorithm for computing that restricted tile set.

The archive's `verification/summary.json` records a successful project build and transitive axiom audit using Lean 4.35.0; the reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. A separate optional fresh kernel replay was interrupted and is not recorded as completed. These are the archive's recorded results; the documentation update does not constitute a new Lean verification run. See the archive's README for the precise model, verification scope, and remaining review considerations. The lower-bound and computability sections of the expanded write-up are not included in the Lean formalization.

## Checking the Lean development

Download [logstar_square_lean.zip](logstar_square_lean.zip), extract it, and follow `logstar-square-lean/README.md`. With the pinned toolchain installed, the principal commands are:

```sh
cd logstar-square-lean
lake build
lake env lean ProofAudit.lean
```

The archive also supplies `scripts/verify.py` for the documented build, audit, and source-hash checks. Its README is the reference for the complete verification procedure and the distinction between the ordinary build and the optional fresh replay.

## Repository

[AI-assisted-research / papers / logStarSquares](https://github.com/asarg/AI-assisted-research/tree/main/papers/logStarSquares)

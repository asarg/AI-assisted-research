# Construction correspondence and implementation notes

Version 1.1.1 checks theorem numbering and catalog order against the official `TA_Lines (1).pdf` supplied December 9, 2026. Version 1.1 added the finalized height-1 line constructions from Section 3 of `TA_Lines(5).zip`; the existing rectangle generators from `TA_Lines(4).zip` are unchanged. Appendix D is excluded. Every generator emits an ordinary finite `ta-system/v1` definition; the engine has no access to its construction algorithm or target bounds when deciding legal moves.

## Paper order and theorem references

| Order | Preset | Theorem | Section | PDF page |
| --- | --- | --- | --- | --- |
| 1 | Line · b = 2 | 1 | 3.1 | 6 |
| 2 | Exact-length line · b = 2 | 2 | 3.1 | 7 |
| 3 | Recursive line | 3 | 3.2; Appendix A.1 | 7 |
| 4 | Exact-length recursive line | 4 | 3.2; Appendix A.1 | 7 |
| 5 | Recursive thin rectangle | 11 | 4.1; Appendix B.1 | 11 |
| 6 | Exact-width thin rectangle | 12 | 4.2; Appendix B.2 | 12 |
| 7 | Thick rectangle · b = 1 | 19 | 5; Appendix C.2 | 14 |
| 8 | Passive rectangle · b = 0 | 21 (upper bound) | 5; Appendix C.2.5 | 15 |

The old thin-preset references 12 and 13 are corrected to 11 and 12. The line presets now identify their individual theorems, rather than only their sections. Theorem 21 includes a lower bound and a matching upper-bound construction; this preset implements the latter. Page numbers refer to the supplied PDF, counting its first page as page 1. Imported user files keep their original metadata; re-export a newly built preset to obtain the corrected citation.

## Burnout-2 lines — Theorems 1 and 2, Section 3.1

The base preset uses n≥2, temperature 1, burnout 2, and N=n²+1. The state set is exactly S, S_1…S_n, G_1…G_n, C, C^1 (2n+3 states). Only growth states are initially attachable. All ordered noninitial pairs have horizontal affinity 1, together with the paper's growth and growth-to-check affinities. All transitions are the two displayed rule families in Section 3.1. G_n starts the westward check; C^1 marks the first tile; the eastward sweep increments and copies the pseudo-seed value. No vertical affinity or rule is emitted.

The exact-length preset uses a passive chain for 1≤N≤4. Otherwise n=floor(sqrt(N−1)), r=N−(n²+1), and fresh initial states R_1…R_r append after S_n. Their only affinities form this directed tail, and they have no transitions. There are 2n+3+r states. The seed and tail never change; all n² core nonseed tiles change exactly twice.

## General-burnout lines — Theorems 3 and 4, Section 3.2 and Appendix A.1

Let h=floor(b/2). The base preset builds N=n^(h+1)+1. For n=1 or h=0 it uses the paper's passive chain. Otherwise it emits Appendix A's entire explicit state, affinity and transition tables. There are 1+n+h(2n+2) states. `C^(j)` and `S_i^(j)` are ordinary checking and pseudo-seed states; `C-hat^(j)` and `S-hat_i^(j)` are their marked right-endpoint versions. Compact canvas labels such as `Ŝ2(1)` display the same state as `S-hat_2^(1)` in exported files. The displayed colors distinguish checking, endpoint and count families.

A level-1 check starts at G_n. A higher-level check starts only at a marked completed child with value n. Its return rules overwrite the preceding level's states. Eastward rules initialize at the seed or a higher-level marked endpoint, increment at the same-level marked endpoint, copy across ordinary states, and restore the mark at the right end. In particular, the return set omits the preceding level's marked value-n endpoint, which already started the check. The seed never changes; a dynamic nonseed tile changes twice per level. Thus odd b uses at most b−1 changes.

For exact length N≥3 and h≥1, choose n=ceil((N−1)^(1/(h+1))) and N−1=qn+r with 0≤r<n. The root is corrected with exact BigInt powers to avoid rounding at perfect powers. Write K=n^h−q as base-n digits a_1…a_h (lowest level first). Only the h seed-write rules are replaced by `(S,C^(j)) → (S,S_(a_j+1)^(j))`. Higher-level endpoint starts still use value 1. This skips K blocks and grows q complete blocks of n tiles. A passive R_1…R_r tail attaches only after `S-hat_n^(h)`. There are 1+n+h(2n+2)+r states. For N≤2 or b=1, use a direct passive chain.

The system metadata records n, h, q, r, the skipped-block count and seed digits. All transitions and affinities are expanded in the exported JSON; deleting metadata does not change the execution. No hidden stop-at-N instruction, scripted tile placement, or coordinate-specific state family is used. The finite tests check exactly one enabled move at every tested intermediate configuration, as predicted by the paper's forced assembly sequence.

Examples: burnout-2 n=4 gives N=17; burnout-2 exact N=20 adds a 3-tile tail. Recursive n=2,b=4 gives N=9. Recursive exact N=30,b=4 chooses n=4,h=2,q=7,r=1,K=9 and seed digits [1,2].

## Recursive thin rectangles — Theorem 11

Parameters are integers n,k≥2 and recursion depth b≥0. At temperature 2, the passive base has k base-n digits and width L₀=2nᵏ+1. It includes a final overflow copy column. For i≥1, let q=n^(k−1) and Lᵢ=1+q(Lᵢ₋₁+2). The generator uses these exact widths rather than the theorem's asymptotic interval.

A source starts an ordinary child. Its completed bottom output admits Eᵢ, whose return signal scans lower-level bottom states and stops at the source. Source activation proceeds upward, and each active digit copies horizontally through opposite-parity child states. The destination's top marker is preserved. The increment and copy columns finish before placing the next source or final Xᵢ.

Explicit implementation choices complete the schematic diagrams:

- Upper-state families carry digit, parity, boundary role and a constant-size ordinary/programmed role tag. They do not carry coordinates or recursive levels.
- Ordinary initialization states are row-tagged and shared by parity. This costs O(k) states. Activated copies retain their vertical initialization glues, allowing delayed source tiles to attach after the return signal.
- A separate activated variant of each subsequent source avoids assigning an unrelated initial-column interface to it.
- Return rules scan only lower-level bottom states, the states that can occur in the completed child. They stop at all same-level source variants.
- Counter digit labels and copy flags carry parity and role. Eᵢ is shared between roles; its carry is paired with the western digit, which determines the role.
- Source and active digit states are not initially attachable. Attachment and activation are distinct events.

These finite families retain O(n+k+b) states. The model allows bonds to weaken after changes, so copied states need not retain every former glue. Source initialization interfaces do remain available where required. Each level adds at most one state change to each child tile. The construction is simulated at its nominal burnout or at a larger capacity by editing the system's burnout field.

## Exact-width thin rectangles — Theorem 12

Choose n=max(2,ceil(N^(1/(b(k−1)+k)))). Powers and decomposition boundaries use exact integer arithmetic, including correcting the initial floating-point root estimate.

For level i≥1, decompose M−1=t(Lᵢ₋₁+2)+r. If t=0, skip the level. Otherwise initialize its (k−1)-digit counter to q−t, grow t ordinary children, then append the lower-level construction for r, when r>0. There is at most one programmed block per level. Completion ports start the next block directly, without a connector column.

At level zero, a counter initialized to nᵏ−t has width 1+2t; a terminal suffix of at most two columns fills the remainder. Widths one and two are built directly. These thin presets have height at least two. Use the separate Section 3 line presets for height one.

The role tag doubles only constant-size shared families; each programmed initialization costs O(k) states. The resulting state bound is O(n+k+b+kb), and O(n+kb) for b≥1. The b=0 option is the passive thin-counter base and retains O(n+k).

## Thick rectangles with one change — Theorem 19

The generator follows the explicit Appendix C tables. For L=log₂N and D=log₂L−log₂log₂L, it chooses h=ceil(2L/D), q=max(2,ceil(sqrt(floor(h/2)))), and B=ceil(sqrt(L/log₂L)), requiring h≤k≤N.

Each height-h address block has two columns. A unique overflow state gates downward activation; ordered row-address pairs decode the requested base-B digits. Address affinities are inherited using the maximum rule stated in the appendix. Counter tiles are passive. For a strip of width W≥3, set T=floor((W−1)/2), ε=W−(2T+1), and initialize to Bʰ−T. Including the two address columns gives width 2T+1+ε=W. Width two omits the counter.

Two disjoint strip copies form the scaffolds. The vertical copy transposes the full ordered tables: horizontal pairs become vertical pairs in reversed order, and conversely. No individual tile rotates. A cooperative filler state fills the remaining region. The residual-width zero and one cases use the appendix's special handling. All address tiles change at most once; all counter and filler tiles remain passive.

## Passive thick rectangles — Theorem 21, upper-bound part

The passive initializer uses the two-digit address and flexible-affinity lookup method of Aggarwal et al., *Complexities for Generalized Models of Self-Assembly*, SIAM Journal on Computing 34(6), 2005, Theorem 5.1, Figure 4. [Primary paper](https://www.dna.caltech.edu/courses/cs191/paperscs191/aggarwal_etal2005generalized.pdf).

For an h-bit word choose q=max(2,ceil(sqrt(h))) and begin the two-column address counter at q²−h. Horizontal affinities encode each addressed bit. A documented boundary refinement adds prepare-cap states at low digit q−2: the endpoint bit attaches first and then selects the ordinary or unique final chain cap cooperatively. This makes the final cap safe to use as a scaffold completion port. The initializer uses at most 7q+2 states, has no transitions, and handles every h≥2.

Use h=max(2,ceil(log₂N)), binary passive counters, and the same scaffold geometry and width formulas as Appendix C. The extra maximum handles N=2 in the rectangle-only scope. The transition set is empty, so changing the numerical burnout capacity cannot enable any state change. The boundary refinement is an explicit implementation detail retaining the cited asymptotic bound, not a claim that the original figure printed these additional states.

## What validation establishes

`tests/verify.cjs` and `tests/verify-lines.cjs` check the actual exported systems with the generic engine. It checks dimensions, filled area, termination within a generous bound, seed-relative origin, and the maximum changes per tile. Coverage includes random, coordinate and reverse scheduling, larger burnout capacities, exact-width boundary cases, an independent move enumerator, and exhaustive executions of two small systems. Additional focused checks stress recursive parity reuse, transition-priority and attachment-priority schedules, and delayed source columns.

These are executable checks, not a Lean verification or a proof over all parameters and schedules. The implementation never clips a growing assembly to a target rectangle. The viewer's frame and target comparison are observational only.

## Limits

Browser resources limit explicit construction and simulation. The preset UI bounds widths by 200,000 and thin heights by 24; recursive lengths that exceed the width limit are rejected. The default execution budgets are 500,000 steps and 50,000 tiles. Visitors may increase them within the interface's bounds. Exhausting a budget is reported separately from terminality.

Line presets allow b from 1 to 32 and total length at most 200,000. They reject more than 6,000 states or 100,000 explicit affinities before allocating the tables; this keeps typical exported JSON within the import size budget. The full noninitial affinity table can be large even for a low-state construction. Lower the length/base or choose a higher burnout for such cases. A direct passive b=1 chain is limited to 6,000 tiles. These are software resource limits, not limits of the mathematical constructions.

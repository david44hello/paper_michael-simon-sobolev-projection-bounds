# Random Projections Break the Dimension Barrier in the Michael–Simon–Sobolev (1973) Inequality

**Author:** Dave Goel  
**Version:** v1 (`December 22, 2026, 10:29 UTC`)  
**Master record:** https://mathpreprints.org/SDXTM.GZXXL  
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25522576 (latest version: https://doi.org/10.5281/zenodo.25522575)  
**Timestamp proofs:** `timestamps/` (RFC 3161 and OpenTimestamps proofs)

## Abstract

We investigate the sharp Euclidean Michael–Simon–Sobolev inequality for compact smooth immersed $n$-dimensional submanifolds in arbitrary dimension $n \ge 2$ and codimension $m \ge 1$. While the general scalar conjecture for $n \ge 3$ and $m \ge 5$ remains open, we establish four bodies of unconditional theorems and sharp obstructions:

1. **Rank-loss anisotropic tensor inequalities, cylindrical lifts, and universal projection constants (Sections 2–3):** A sharp rank-loss anisotropic tensor inequality in dimension $n = 2$ for all codimensions $m \ge 1$ (extending the sharp square-root Michael–Simon–Sobolev inequality to non-orientable surfaces and characterizing equality with zeros of the weight) and in all dimensions $n \ge 2$ for codimension $m \le 4$; an exact cylindrical lift extending the sharp all-codimension inequality unconditionally to arbitrary compact domains in $`\mathbb{R}^{n-2} \times \Sigma^2`$ with varying weights; and Haar-uniform $(n+4)$-plane projections yielding an unconditional Michael–Simon–Sobolev and tensor inequality across all $n \ge 3$ and $m \ge 5$ (and in separable Hilbert space $`\ell^2`$) with closed-form constants $`\kappa_{n,m} > \kappa_{n,\infty} > e^{-1/2} \approx 0.60653`$ uniform in both dimension and codimension (e.g., $`\kappa_{3,5} \approx 0.98096`$, $`\kappa_{3,\infty} \approx 0.87841`$).
2. **Interior joint stability and the exact 73/74 dimension threshold (Sections 6–7):** Without assuming existence of smooth minimizers, ellipsoidal Fourier blowup and Gaussian comparison exclude every closed smooth weakly convex hypersurface in $`\mathbb{R}^{n+1}`$ ($n \ge 2$), every closed smooth immersion with $`\operatorname{Ric}_\Sigma \ge 0`$ in every finite codimension for $2 \le n \le 73$, and all round spheres, matching our codimension-2 point data for $n \ge 74$, optimal normal-derivative bound $`|\nabla^\perp(H/|H|)|^2 > \frac{1}{2}\varphi(n\varphi - |H|)`$, and exact weight-minimum Hessian ranks.
3. **Polar-free boundary regularity, one-component flat-ball rigidity, and free-boundary spectral rigidity (Sections 4–5):** All-order interior-force flatness at $\partial\Sigma$, one-component flat-ball rigidity ($`C_i > (n-1)(1-p_i)`$ on every boundary component of any non-ball minimum), unconditional free-boundary fold instability across critical catenoids, the critical Möbius band in $`B^4`$, $O(p+1) \times O(q+1)$ hypersurfaces, product/rotational/trigonometric boundary arcs, and narrow spectral bands, plus the all-codimension Morse index bound $`\operatorname{ind}_{\mathrm{FB}}(\Sigma|_{\operatorname{span}(\Sigma)}) \ge n+2`$.
4. **All-codimension spherical-cap convexity and symmetric graph capacity (Sections 8–9):** Strict $(t,q)$-convexity of the flat-cap Neumann potential in all $n \ge 2$ and $-1 < s < 0$ (yielding the sharp all-codimension spherical-cap varifold area bound and flat-section rigidity), unconditional finite convex-partition bounds for conical partitions, thick products, and treewidth at most $n+3$ cuts alongside an explicit $n=3$ degree-4 tree certificate $`18\sqrt{2} > 8\pi`$, and conditional graph capacity $`C_n(B^D) = \omega_n`$ ($n \ge 3$) under limiting first moments and diffuse truncated mean $`o((\log T / \log\log T)^2)`$ (including weak $`L^1`$), together with exact hinge, wall-force, and terminal-aggregation obstructions isolating the remaining $n \ge 3, m \ge 5$ gap.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). **Partial formalization.** Eight unconditional convex-geometry and binary-cut hinge-realization theorems from Sections 3.4, 8.3, and 9.1 are compared in `lean/comparator.json` against `lean/RegistryChallenge.lean` and proved in Lean 4 using only Lean's three standard axioms, with no custom axioms and no external results or steps of the paper's proof assumed:

1. **Theorem 3.6** (`MSS251.thm_3_6_gaussian_slice`): Gaussian central-slice inequality for every closed convex `C ⊂ ℝ^d`, `n`-plane `P` (`n ≥ 1`, `d ≥ n + 5`), and `σ > 0`.
2. **Inverse Radial Profile Bound** (`MSS251.volume_second_diff_le_codim4`, eq. `gc:eq:profiles`, `m = 4`): symmetric finite second-difference bound `V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²`.
3. **Codimension-`≤ 4` Finite Convex-Partition Theorem** (`MSS251.fcp_codim_le4`, codimension `m ≤ 4` core of Theorem 9.1): `∑_i A_{P_i}(C_i) ≥ ω_n` for `1 ≤ n ≤ d ≤ n + 4`.
4. **Corollary 3.7** (`MSS251.cor_3_7_conical_fcp`): origin-centered conical finite convex-partition inequality in all `1 ≤ n ≤ d`.
5. **Countable Overlapping Origin-Centered Conical Cover** (`MSS251.cor_3_7_conical_cover_countable`, Theorem 9.1 common-vertex remark at apex `0`): `ω_n ≤ ∑' i, A_{P_i}(K_i ∩ B^d)` in all `1 ≤ n ≤ d`.
6. **Remark 3.8(a)** (`MSS251.rem_3_8a_low_rank_wall_span_fcp`): `∑_i A_{P_i}(C_i) ≥ ω_n` in all `1 ≤ n ≤ d` for finite convex partitions of `B^d` cylindrical orthogonal to a subspace `U` of dimension `≤ 4`.
7. **Theorem 9.1 — Cutting-Rank-`≤ n + 4` Finite Convex-Partition Inequality** (`MSS251.thm_9_1_cutting_rank_fcp`, `gc:thm:profiles`): `∑_i A_{P_i}(C_i) ≥ ω_n` in all `1 ≤ n ≤ d` for finite convex partitions of `B^d` whose full-dimensional cells each have cutting rank `≤ n + 4` (with individual `(n+4)`-dimensional cutting subspaces varying arbitrarily across cells).
8. **Theorem 8.7** (`MSS251.thm_8_7_hinge_realization`, `ch:thm:hinge-realization`): unconditional binary-cut independent wall rotation (with drop-defect bound) and tree-decomposition Gram realization in `ℝ^{n+4}` yielding `ω_n ≤ ∑_i A_{P_i}(K̂_i)` for all `2 ≤ n ≤ d`.

Concrete kernel-checked witnesses for all eight compared theorems live in `lean/MSS251/Witness/ConicalFCPWitness.lean` and `lean/MSS251/Witness/CuttingRankWitness.lean`. Fourteen additional zero-`sorry` declarations (including Cylinder Tilting, Theorem 3.4's degree-4 tree certificate and its witness, pointwise 73/74 Fourier bounds, critical-profile and Möbius-band instabilities, conditional spectral bounds, Haar constants, and treewidth Gram realization) are retained in the `MSS251` library outside `comparator.json`. General higher-codimension cases of Theorem 9.1 beyond cutting rank `n + 4`, nonzero shifted cone apices, and the remaining geometric measure theory and PDE theorems of the paper lie outside this formalization. See [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

## Files

- `paper/` — Compiled 96-page manuscript (`michael-simon-sobolev-projection-bounds_v1.pdf`) and self-contained LaTeX source (`michael-simon-sobolev-projection-bounds_v1.tex`, section files, `.bbl`, and `refs.bib`).
- `lean/` — Partial Lean 4 formalization of eight unconditional convex-geometry and binary-cut hinge-realization theorems (compared with `lake comparator`) plus 14 retained auxiliary library declarations; see [lean/README.md](lean/README.md).
- `third_party/` — Preserved upstream and earlier Apache License, Version 2.0 text (`third_party/Apache-2.0.txt`).
- `timestamps/` — Independent RFC 3161 and OpenTimestamps cryptographic timestamp proofs.
- `SHA256SUMS` — SHA-256 checksums for repository files (excluding `timestamps/`).

## Build

```bash
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
bibtex michael-simon-sobolev-projection-bounds_v1
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
```

## License
- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Upstream adapted modules in `lean/MSS251/Upstream/` (derived from `LeanPool`, Copyright (c) 2026 Jonathan Ho) retain their Apache-2.0 terms; see [`NOTICE`](NOTICE) and [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt).
- Earlier public files (`lean/`, prior to `v1.02`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New or modified files from `v1.02` on (`lean/CLAIM_MAP.tsv`, `lean/FROZEN_STATEMENTS_SHA256SUMS`, `lean/MSS251.lean`, `lean/MSS251/Defs/ConicalChallengeDefs.lean`, and 15 other files added or updated in `lean/` in `v1.02`; see [`NOTICE`](NOTICE) for exact per-file provenance, including extracted `ConvexPartitions.lean` retaining Apache-2.0) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.01/SHA256SUMS.txt) (54 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 01:48:18 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-27 01:48 UTC`)
- **`v1.02-lean`** — [`timestamps/v1.02-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.02-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.02-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.02-lean/SHA256SUMS.txt) (58 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 10:20:47 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-27 10:20 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 10:31:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

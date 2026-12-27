# Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/SDXTM.GZXXL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25683501  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25522575

## Abstract

We investigate the sharp Euclidean Michael–Simon–Sobolev inequality for compact smooth immersed n-dimensional submanifolds in arbitrary dimension n ≥ 2 and codimension m ≥ 1. While the general scalar conjecture for n ≥ 3 and m ≥ 5 remains open, we establish four bodies of unconditional theorems and sharp obstructions. First, we prove a sharp rank-loss anisotropic tensor inequality in dimension n = 2 for all codimensions m ≥ 1 (extending the sharp square-root inequality to non-orientable surfaces and characterizing equality with zeros of the weight) and in all dimensions n ≥ 2 for codimension m ≤ 4. An exact cylindrical lift extends the sharp all-codimension inequality unconditionally to arbitrary compact domains in ℝ^(n−2) × Σ² with varying weights, and Haar-uniform (n+4)-plane projections yield an unconditional Michael–Simon–Sobolev and tensor inequality across all n ≥ 3 and m ≥ 5 (and in ℓ²) with closed-form constants κ_{n,m} > κ_{n,∞} > e^(−1/2) ≈ 0.60653 uniform in both dimension and codimension (e.g., κ_{3,5} ≈ 0.98096, κ_{3,∞} ≈ 0.87841). Second, for smooth local minima of the scalar quotient under joint immersion-weight variations (without assuming existence of minimizers), ellipsoidal Fourier blowup and Gaussian comparison exclude every closed smooth weakly convex hypersurface in ℝ^(n+1) (n ≥ 2), every closed smooth immersion with Ric_Σ ≥ 0 in every finite codimension for 2 ≤ n ≤ 73, and all round spheres, matching our codimension-2 point data for n ≥ 74, optimal normal-derivative bound, and exact weight-minimum Hessian ranks. Third, polar-free Schauder boundary regularity proves all-order interior-force flatness at ∂Σ, one-component flat-ball rigidity, unconditional free-boundary fold instability across critical catenoids, the critical Möbius band in B⁴, O(p+1) × O(q+1) hypersurfaces, product/rotational/trigonometric boundary arcs, and narrow spectral bands, plus the all-codimension Morse index bound ind_FB ≥ n+2. Fourth, we prove strict (t,q)-convexity of the flat-cap Neumann potential in all n ≥ 2 and −1 < s < 0 (yielding the sharp all-codimension spherical-cap varifold area bound and flat-section rigidity), unconditional finite convex-partition bounds for conical partitions, thick products, and treewidth ≤ n+3 cuts alongside an explicit n=3 degree-4 tree certificate 18√2 > 8π, and conditional graph capacity C_n(B^D) = ω_n (n ≥ 3) under limiting first moments and diffuse truncated mean o((log T / log log T)²) (including weak L¹), together with exact hinge, wall-force, and terminal-aggregation obstructions isolating the remaining n ≥ 3, m ≥ 5 gap.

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

Theorem numbers as in version 2 of the paper.

## Contents

- `paper/michael-simon-sobolev-projection-bounds_v2.pdf`: the paper (v2, 96 pages).
- `paper/michael-simon-sobolev-projection-bounds_v2.tex`: its LaTeX source.
- `paper/caps_hinges.tex, paper/ellipsoidal_blowup.tex, paper/fold_stability.tex, paper/graph_capacity.tex, paper/intro.tex, paper/michael-simon-sobolev-projection-bounds_v2.bbl, paper/proj_lift.tex, paper/refs.bib, paper/scalar_rigidity.tex, paper/scalar_stability.tex, paper/tensor_low.tex`: section LaTeX source and bibliography files.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Upstream adapted modules in `lean/MSS251/Upstream/` (derived from `LeanPool`, Copyright (c) 2026 Jonathan Ho) retain their Apache-2.0 terms; see [`NOTICE`](NOTICE) and [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt).
- Earlier public files (`lean/`, prior to `v1.02`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New or modified files from `v1.02` on (`lean/CLAIM_MAP.tsv`, `lean/FROZEN_STATEMENTS_SHA256SUMS`, `lean/MSS251.lean`, `lean/MSS251/Defs/ConicalChallengeDefs.lean`, and 15 other files added or updated in `lean/` in `v1.02`; see [`NOTICE`](NOTICE) for exact per-file provenance, including extracted `ConvexPartitions.lean` retaining Apache-2.0) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.01/SHA256SUMS.txt) (54 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 01:48:18 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-27 01:48 UTC`)
- **`v1.02-lean`** — [`timestamps/v1.02-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.02-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.02-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1.02-lean/SHA256SUMS.txt) (58 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 10:20:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981824** (`2026-12-27 10:42:58 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 10:31:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:45:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

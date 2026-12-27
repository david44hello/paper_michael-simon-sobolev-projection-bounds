# Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality

*(Manuscript draft title: Anisotropic Tensor Inequalities, Universal Projection Bounds, Joint Stability Obstructions, and Graph Capacity for the Sharp Michael-Simon-Sobolev Inequality)*

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

This repository contains the partial Lean 4 formalization companion (`lean/`) for Dave Goel, *Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality* (manuscript draft title: *Anisotropic Tensor Inequalities, Universal Projection Bounds, Joint Stability Obstructions, and Graph Capacity for the Sharp Michael-Simon-Sobolev Inequality*; Zenodo concept DOI [`10.5281/zenodo.25522575`](https://doi.org/10.5281/zenodo.25522575), version 1 DOI [`10.5281/zenodo.25522576`](https://doi.org/10.5281/zenodo.25522576)).

## Summary

The Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization in `lean/` provides complete, self-contained, unconditional proofs of eight convex-geometry and binary-cut hinge-realization theorems from Sections 3.4, 8.3, and 9.1 of the paper (compared in `lean/comparator.json` against the standalone Mathlib-only `lean/RegistryChallenge.lean`):

1. **Theorem 3.6** (`MSS251.thm_3_6_gaussian_slice`, `ip:thm:gaussian-slice`): Gaussian central-slice inequality `γ_{n+4, σ}(C ∩ Wᗮ) ≥ γ_{d, σ}(C)` for every closed convex `C ⊂ ℝ^d`, `n`-plane `P` (`n ≥ 1`, `d ≥ n + 5`), and `σ > 0`, via Prékopa–Leindler log-concavity, the conditional Gaussian barycenter of `C`, and Jensen's inequality.
2. **Inverse Radial Profile Bound** (`MSS251.volume_second_diff_le_codim4`, eq. `gc:eq:profiles`, `m = 4`): `V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²` for every `n ≥ 1`, closed convex `C ⊆ B^{n+4}`, `n`-plane `P`, and `0 < h`, `0 ≤ t - h`, `t + h ≤ 1`, via Brunn–Minkowski inverse profiles and the raywise finite second-difference bound `ρ(t+h)⁴ - 2 ρ(t)⁴ + ρ(t-h)⁴ ≤ 2 h²`.
3. **Codimension-`≤ 4` Finite Convex-Partition Theorem** (`MSS251.fcp_codim_le4`, codimension `m ≤ 4` core of Theorem 9.1 `gc:thm:profiles`): `∑_i A_{P_i}(C_i) ≥ ω_n` for every `n ≥ 1`, `n ≤ d ≤ n + 4`, finite convex partition `{C_i}` of `B^d`, and arbitrary `n`-planes `P_i`.
4. **Corollary 3.7** (`MSS251.cor_3_7_conical_fcp`, `ip:cor:conical-fcp`): origin-centered conical Finite Convex-Partition inequality `∑_i A_{P_i}(K_i ∩ B^d) ≥ ω_n` in all dimensions `n ≥ 1` and all codimensions `m = d - n ≥ 0`.
5. **Countable Overlapping Origin-Centered Conical Cover** (`MSS251.cor_3_7_conical_cover_countable`, Theorem 9.1 common-vertex remark `graph_capacity.tex:25–26` at apex `0`): `ω_n ≤ ∑' i, A_{P_i}(K_i ∩ B^d)` in `ℝ≥0∞` for every countable overlapping cover of `B^d` by closed convex cones with apex `0` in all `1 ≤ n ≤ d`.
6. **Remark 3.8(a)** (`MSS251.rem_3_8a_low_rank_wall_span_fcp`, `ip:rem:wall-span-tube`): `∑_i A_{P_i}(C_i) ≥ ω_n` in all `1 ≤ n ≤ d` for any finite convex partition of `B^d` cylindrical orthogonal to a subspace `U` of dimension `≤ 4` (which holds when every cell is cut out inside `B^d` by half-spaces with normals in `U`).
7. **Theorem 9.1 — Cutting-Rank-`≤ n + 4` Finite Convex-Partition Inequality** (`MSS251.thm_9_1_cutting_rank_fcp`, `gc:thm:profiles`): `∑_i A_{P_i}(C_i) ≥ ω_n` for every `1 ≤ n ≤ d`, every finite convex partition `{C_i}` of `B^d` whose full-dimensional cells each have cutting rank `≤ n + 4` (with individual `(n+4)`-dimensional cutting subspaces allowed to vary arbitrarily by cell), and arbitrary `n`-planes `P_i`, proved via the Cylinder Tilting comparison (`MSS251.CylinderTilting.cylinder_tilting`), iterated forward differences, and `r`-fold MVT.
8. **Theorem 8.7** (`MSS251.thm_8_7_hinge_realization`, `ch:thm:hinge-realization`): unconditional binary-cut independent wall rotation (with drop-defect bound) and tree-decomposition Gram realization in `ℝ^{n+4}` yielding `ω_n ≤ ∑_i A_{P_i}(K̂_i)` for all `2 ≤ n ≤ d`.

Concrete kernel-checked geometric witnesses for all eight compared theorems live in `lean/MSS251/Witness/ConicalFCPWitness.lean` and `lean/MSS251/Witness/CuttingRankWitness.lean`. The library also retains 14 additional zero-`sorry` declarations (Cylinder Tilting, Theorem 3.4 degree-4 tree certificate, pointwise 73/74 Fourier bound and sharpness, critical-profile and Möbius-band instabilities, conditional spectral bounds, and Haar constant bounds) outside `comparator.json`.

The guide in [`lean/README.md`](lean/README.md) documents the exact scope, the compared theorems, the auxiliary modules and their explicit hypotheses, upstream attributions, and the verification commands.

## How to Verify

From the repository root:

```bash
(cd lean && sha256sum -c FROZEN_STATEMENTS_SHA256SUMS)
(cd lean && bash scripts/check.sh)
```

## License and Attribution

Copyright (C) Dave Goel 2026–now. New work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Earlier public version 2 files (`db20287c`, tag `v1.01`) and adapted upstream Prékopa–Leindler and Brunn–Minkowski modules in `lean/MSS251/Upstream/` (derived from `LeanPool`, Copyright (c) 2026 Jonathan Ho) retain their Apache-2.0 grants; see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt).

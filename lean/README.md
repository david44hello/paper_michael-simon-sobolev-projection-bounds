<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization of the paper: eight convex-geometry and binary-cut hinge-realization theorems from Sections 3.4, 8.3, and 9.1 are compared with Comparator and proved unconditionally using only Lean's three standard axioms with no external results assumed, together with 14 additional proved library declarations (scope and explicit hypotheses listed below; zero `sorry`, zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the eight compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_michael-simon-sobolev-projection-bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization of Selected Results from *Anisotropic Tensor Inequalities, Universal Projection Bounds, Joint Stability Obstructions, and Graph Capacity for the Sharp Michael-Simon-Sobolev Inequality* (*Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality*)

Theorem numbers as in version 1 of the paper.
Lean 4 source: https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/tree/main/lean
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds).

## Verification

```bash
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
lake build MSS251 RegistrySolution
lake env lean PrintAxioms.lean
```

The `MSS251` proof library contains no `sorry`. We audit 37 declarations in `PrintAxioms.lean` (all depending only on Lean's three standard axioms), eight of which are also compared through `lake comparator` (`enable_nanoda: true`) against the standalone Mathlib-only challenge file `RegistryChallenge.lean` (which intentionally contains eight `sorry` placeholders for the eight compared declarations).

## Scope (Partial Formalization)

This repository is a **partial Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization** of Dave Goel, *Anisotropic Tensor Inequalities, Universal Projection Bounds, Joint Stability Obstructions, and Graph Capacity for the Sharp Michael-Simon-Sobolev Inequality* (Zenodo title: *Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality*; Zenodo concept DOI [`10.5281/zenodo.25522575`](https://doi.org/10.5281/zenodo.25522575), version 1 DOI [`10.5281/zenodo.25522576`](https://doi.org/10.5281/zenodo.25522576), GitHub [`david44hello/paper_michael-simon-sobolev-projection-bounds`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds)).

### Compared Theorems (`comparator.json`)

The standalone Mathlib-only comparison interface (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`) compares eight completely self-contained, unconditional convex-geometry and binary-cut hinge-realization theorems with **zero hidden hypotheses, zero unproved steps of the paper assumed, and concrete kernel-checked witnesses for all eight**:

1. **`MSS251.thm_3_6_gaussian_slice`** (**Theorem 3.6**, `ip:thm:gaussian-slice`, `proj_lift.tex:384–416`):
   For every `n ≥ 1`, `d ≥ n + 5`, closed convex `C ⊂ ℝ^d`, `n`-plane `P ⊂ ℝ^d`, and `σ > 0`, there exists a `(d - n - 4)`-plane `W ≤ Pᗮ` such that for every linear isometry `e : ℝ^{n+4} ≃ₗᵢ[ℝ] Wᗮ`, `γ_{d, σ}(C) ≤ γ_{n+4, σ}({x | e x ∈ C})`. Proved from first principles via Prékopa–Leindler log-concavity, choosing `W` orthogonal to the conditional Gaussian barycenter of `C`, and Jensen's inequality (`MSS251/Proofs/GaussianSlice.lean`).
2. **`MSS251.volume_second_diff_le_codim4`** (**Inverse Radial Profile Bound**, `graph_capacity.tex:29–68`, eq. `gc:eq:profiles`, `m = 4`):
   For every `n ≥ 1`, closed convex `C ⊆ B^{n+4}`, `n`-plane `P ⊂ ℝ^{n+4}`, and `t, h` with `0 < h`, `0 ≤ t - h`, `t + h ≤ 1`:
   `V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²`.
   Proved via Brunn–Minkowski convexity of inverse section-volume epigraphs, radial sublevel layering, and the raywise finite second-difference bound `ρ(t+h)⁴ - 2 ρ(t)⁴ + ρ(t-h)⁴ ≤ 2 h²` (`MSS251/Proofs/RayFourthPow.lean`, `MSS251/Proofs/InverseProfiles.lean`).
3. **`MSS251.fcp_codim_le4`** (**Codimension-`≤ 4` Finite Convex-Partition Theorem**, `graph_capacity.tex:14–68`, codimension `m ≤ 4` core of Theorem 9.1 `gc:thm:profiles`):
   For every `n ≥ 1`, `n ≤ d ≤ n + 4`, every finite convex partition `{C_i}` of `B^d` (closed convex cells covering `B^d` with Lebesgue-null pairwise overlaps), and arbitrary `n`-planes `P_i`, `ω_n ≤ ∑_i A_{P_i}(C_i)`. Proved by summing `volume_second_diff_le_codim4`, applying a second-difference Cauchy MVT limit as `t ↑ 1`, and extending cylindrically from `d` to `n + 4` (`MSS251/Proofs/ConicalFCP.lean`).
4. **`MSS251.cor_3_7_conical_fcp`** (**Corollary 3.7**, `ip:cor:conical-fcp`, `proj_lift.tex:418–432`):
   For every `n ≥ 1` and `d ≥ n` (all codimensions `m = d - n ≥ 0`), every finite origin-centered conical convex partition `{K_i ∩ B^d}` of `B^d` (`K_i` closed convex cones with apex `0`), and arbitrary `n`-planes `P_i`, `ω_n ≤ ∑_i A_{P_i}(K_i ∩ B^d)`. Proved by combining `thm_3_6_gaussian_slice` with `volume_second_diff_le_codim4` and polar homogeneity `vol_{n+4}(K' ∩ B^{n+4}) = ω_{n+4} γ_{n+4}(K')` (`MSS251/Proofs/ConicalFCP.lean`).
5. **`MSS251.cor_3_7_conical_cover_countable`** (**Countable Overlapping Origin-Centered Conical Cover**, `graph_capacity.tex:25–26` at common apex `0`):
   For every `n ≥ 1` and `d ≥ n`, any countable family `{K_i}_{i : ℕ}` of closed convex cones with apex `0` covering `B^d` (allowing arbitrary overlaps), and arbitrary `n`-planes `P_i`, `ENNReal.ofReal (ω_n) ≤ ∑' i, ENNReal.ofReal (A_{P_i}(K_i ∩ B^d))`. Proved from the per-cone Gaussian bound `ω_n γ_d(K) ≤ A_P(K ∩ B^d)` (`conical_section_ge_omega_mul_gaussian`) and countable subadditivity of `γ_d` (`MSS251/Proofs/ConicalFCP.lean`).
6. **`MSS251.rem_3_8a_low_rank_wall_span_fcp`** (**Remark 3.8(a)**, `ip:rem:wall-span-tube`, `proj_lift.tex:436–440`):
   For every `n ≥ 1` and `d ≥ n`, every finite convex partition `{C_i}` of `B^d` that is cylindrical orthogonal to a subspace `U` of dimension `≤ 4` (which holds when every cell is cut out inside `B^d` by half-spaces with normals in `U`), and arbitrary `n`-planes `P_i`, `ω_n ≤ ∑_i A_{P_i}(C_i)`. Proved by `fcp_codim_le4` when `d ≤ n + 4`, and for `d ≥ n + 5` by pulling back to a fixed `(n + 4)`-plane `W₀ᗮ ⊇ U` via cellwise `U`-fixing linear isometries `W₀ᗮ ≃ W_iᗮ` and applying `fcp_codim4` (`MSS251/Proofs/ConicalFCP.lean`).
7. **`MSS251.thm_9_1_cutting_rank_fcp`** (**Theorem 9.1 — Cutting-Rank-`≤ n + 4` Finite Convex-Partition Inequality**, `gc:thm:profiles`, `graph_capacity.tex:14–120`):
   For every `n ≥ 1` and `d ≥ n`, every finite convex partition `{C_i}` of `B^d` whose full-dimensional cells (`(interior (C i)).Nonempty`) each have cutting rank `≤ n + 4` (cut out of `B^d` by finitely many half-spaces whose normals span a subspace of dimension `≤ n + 4`, with individual cutting subspaces allowed to vary arbitrarily from cell to cell), and arbitrary `n`-planes `P_i`, `ω_n ≤ ∑_i A_{P_i}(C_i)`. Proved via the Cylinder Tilting comparison (`MSS251.CylinderTilting.cylinder_tilting` in `CylinderTilting.lean`, `CylinderTiltingOneAngle.lean`, `CylinderTiltingMain.lean`), iterated forward differences of cylindrical radial volume profiles, and `r`-fold MVT (`MSS251/Proofs/CuttingRankFCP.lean`).
8. **`MSS251.thm_8_7_hinge_realization`** (**Theorem 8.7**, `ch:thm:hinge-realization`, `caps_hinges.tex:196–215`):
   Unconditional binary-cut independent wall rotation and tree-decomposition Gram realization in `ℝ^{n+4}`: for every `2 ≤ n ≤ d`, every finite binary hyperplane-cut tree `T : BinaryCutTree d` of `B^d`, arbitrary `n`-planes `P_i`, and ancestor subsets `N_i ⊆ T.anc i`:
   (1) any unit-normal relabeling `u' : T.InternalNode → Euc d'` preserving intra-`N_i` inner products with cutting rank `≤ n + 4` on full-dimensional relabeled cells implies both `ω_n ≤ ∑_i A_{P_i}(K̂_i)` and the drop-defect bound `ω_n - ∑_i (A_{P_i}(K̂_i) - A_{P_i}(K_i)) ≤ ∑_i A_{P_i}(K_i)`;
   (2) any tree decomposition of the co-occurrence graph `Γ(T, N)` whose bags each have normal span dimension `≤ n + 4` yields a unit-normal realization `u' : T.InternalNode → Euc (n + 4)` preserving intra-`N_i` inner products and unconditionally implies `ω_n ≤ ∑_i A_{P_i}(K̂_i)`. Proved by instantiating `MSS251.TreewidthGram.thm_8_7_from_thm_9_1` with `MSS251.thm_9_1_cutting_rank_fcp` (`MSS251/Proofs/CuttingRankFCP.lean`).

Concrete kernel-checked geometric witnesses satisfying all hypotheses of all eight compared theorems are proved in `MSS251/Witness/ConicalFCPWitness.lean` (`n = 1, d = 5, 6`, 2-cell half-space conical partition) and `MSS251/Witness/CuttingRankWitness.lean` (`n = 1, d = 6` cutting-rank-1 partition and `n = 2, d = 6` single-cut binary tree with 1-bag tree decomposition).

### Additional Proved Library Modules (Not in `comparator.json`)

The library contains 14 additional zero-`sorry`, standard-axiom library declarations outside `comparator.json` (kept outside `comparator.json` because `cylinder_tilting` and Theorem 3.4 are supporting geometric/tree results and the remaining modules take explicit analytic, spectral, or profile interfaces whose submanifold/geometric derivations are not formalized in Lean):

1. **Cylinder Tilting Comparison (Section 9.1, `graph_capacity.tex:69–134`):**
   - `MSS251.CylinderTilting.cylinder_tilting` (`MSS251/Proofs/CylinderTiltingMain.lean`): unconditional comparison `(volume (A ∩ B^n)).toReal ≤ maxParallelSection n P (B^D ∩ {z | eE.symm (Π_E z) ∈ A})` for every `1 ≤ n ≤ D`, polyhedron `A ⊆ ℝ^n`, and arbitrary `n`-planes `E, P ≤ ℝ^D`, proved via Prékopa–Leindler log-concavity on the sphere, one-angle tilting monotonicity on `[0, π/2]`, and principal-angle induction (`CylinderTilting.lean`, `CylinderTiltingOneAngle.lean`, `CylinderTiltingMain.lean`).
2. **Degree-4 Tree Quadratic Certificate (Theorem 3.4):**
   - `MSS251.thm_3_4_tree_cert` (`MSS251/Paper/Statements.lean`, concrete star-4 witness in `MSS251/Witness/TreeCertWitness.lean`): unconditional proof for every finite degree-4 tree with at least two leaves, strictly positive leaf probability vector `η`, balanced scalar currents `x`, and balanced vector leaf forces `F`, establishing positive definiteness of vertex matrices `A_i`, telescoping scalar quadratic bound, inverse-determinant budget `≤ 1/24 < 27/(64 π²)`, and `18 √2 (∑_i √D_i)² ≤ R³` (`8π < 18√2`) in all `d ≥ 3`.
3. **Pointwise Spectral-Fourier Package (Theorems 6.1, 6.2, Corollary 6.3(b), and the Pointwise Bound and Sharpness in Theorem 7.1):**
   - `MSS251.EllipsoidCore.thm_6_1_ellipsoid_pointwise`, `thm_6_2_nonumbilic_pointwise`, `cor_6_3_part_b_pointwise` (`MSS251/Proofs/EllipsoidCore.lean`): require `n ≥ 2`, symmetric matrices, positive `a, φ`, and explicit `SatisfiesPointwiseFourier` (including integrability for every admissible test); Theorem 6.1 additionally requires `ε ∈ {-1, 1}` and `ε B ≥ 0` (proving `(6.2)` for all `δ > 0` and `λ_min(B - B_ζ) ≤ φ/2`, omitting subsequence `(6.3)`), while 6.2 and 6.3(b) additionally assume `B ≥ 0`, the paper's two trace identities, and (for 6.3(b)) `n ≤ 5`.
   - `MSS251.Thresh74.thm_7_1_pointwise_threshold` (`MSS251/Proofs/Thresh74.lean`): proves the pointwise implication `(7.1)` (`74 ≤ n ∧ (1/2) φ (n φ - a) < Nsq`) from explicit `PointwiseCriticalData n` (`B ≥ 0`, `B_ζ ≤ 0`), assuming the paper's trace equations, normal Euler identity `(7.7)`, `Nsq ≥ 0`, and Fourier inequality `(7.8)` with test integrability (closed-immersion exclusion omitted).
   - `MSS251.Opt74.thm_7_1_pointwise_optimality` (`MSS251/Proofs/Opt74.lean`): Theorem 7.1 final sharpness assertion — unconditional constructive sharpness via two-block Agmon ground-state supersolutions, producing strict `PointwiseCriticalData n` (`B > 0, B_ζ < 0`) in every dimension `n ≥ 74`, and for each `ε > 0` an example in some dimension `n ≥ 2` approaching the `1/2` normal-derivative barrier (Section 7.6 codimension-2 graph realization omitted).
4. **Free-Boundary Minimal Instabilities (Theorems 5.6, 5.7, 5.8):**
   - `MSS251.thm_5_6_crit_catenoid` (`MSS251/Statements/CritCatenoid.lean`): unconditional critical-profile calculation and instability for all `n ≥ 2`, with the general rotational collar reduction omitted (starts from the endpoint equations).
   - `MSS251.thm_5_7_crit_mobius` (`MSS251/Statements/CritMobius.lean`): unconditional first-principles verification of Fraser–Schoen's critical Möbius band in `B⁴`.
   - `MSS251.thm_5_8_opq_hypersurfaces` (`MSS251/Statements/OpqHypersurfaces.lean`): quantifies over smooth `O(p + 1) × O(q + 1)` profiles `OpqMinimalProfile p q` (requiring `L > 0`, initial data `(0, 1, 0)`, positive radii and continuous derivatives away from the core with `θ` continuously differentiable at the core, and assuming the paper's arclength and minimality ODEs and free-boundary condition).
5. **Conditional Spectral Bounds and Haar Constant Bounds:**
   - `MSS251.prop_4_4_spectrum` and `MSS251.prop_5_9_bhatia_davis` (`MSS251/Statements/SpectralBounds.lean`): take explicit `VariableCurvSpectralData` (requiring probability measures and integrability, and assuming the paper's boundary identities `|X| = 1`, `X · B = 0`, `X · AB = |B|²`, positivity, centering, spectral identities, and shifted-coordinate stability, plus `Λ_X ≤ b < n` a.e. for the third bound, and `a ≤ Λ_B ≤ b < n` a.e. together with the paper's unformalized equality-exclusion step `n - dB < varB` for narrow-band exclusion) and `ConstCurvSpectralData` (finite probability distribution with positive active weights, `c > 0`, and constant-curvature spectral identities; active eigenvalues `< n` for instability, and `≤ n` with nonnegative Rayleigh values for 2-type rigidity).
   - `MSS251.HaarConstants.thm_3_1_kappa_bounds` and `thm_3_1_numeric_bounds` (`MSS251/Statements/HaarConstants.lean`): unconditional constant inequalities, limits, two five-decimal lower bounds (`κ(3, 5)³ > 0.94395`, `κ_∞(3)³ > 0.67779`), and a five-decimal enclosure of `e^{-1/2}` (`0.60653 < e^{-1/2} < 0.60654`), supplying numerical inputs to Theorem 3.1(a),(c) (Haar projection integral, Table 1 in 3.1(b), and capacity inequalities not formalized).

### Results Not Formalized in This Release

This partial release does **not** formalize:
- Shifted/distinct-apex cones (`b_i ≠ 0`), mixed partitions combining cutting-rank-`≤ n + 4` cells with conical cells of cutting rank `> n + 4`, and the `m = 2` bound `V_C' ≤ π A_P(C)` of eq. `gc:eq:profiles` in Theorem 9.1 (`gc:thm:profiles`);
- Remark 3.8(b), Lemma 8.6 (`ch:lem:touching-n-1`), and the geometric-measure-theory and submanifold-PDE theorems: Theorems 2.1, 2.4, 2.5, Theorem 3.1 (Haar integral inequality), Theorem 3.2, Corollary 3.3 (cylindrical lift), Theorems 4.1, 4.3, 4.5, 4.6, 5.2, 5.3, 5.11–5.13, the general rotational collar reduction in Theorem 5.6, the submanifold PDE derivation of `PointwiseCriticalData` / `SatisfiesPointwiseFourier`, closed-immersion exclusion, and Section 7.6 graph realization in Theorem 7.1, Theorem 7.2 (Hessian ranks), Theorems 8.1–8.3, and Theorems 9.4, 9.9, 9.10, 9.13, 9.15, 9.20.

### Upstream Attribution

`MSS251/Upstream/IsoperimetricBasic.lean`, `MSS251/Upstream/PrekopaLeindler.lean` (proving Prékopa–Leindler on `Fin (d + 1) → ℝ` for measurable nonnegative extended-real functions `f, g, h ≥ 0` and `0 < θ < 1` satisfying `f(x)^{1-θ} g(y)^θ ≤ h(x + y)`), and `MSS251/Upstream/BrunnMinkowski.lean` (proving Brunn–Minkowski on `EuclideanSpace ℝ (Fin (d + 1))` for nonempty measurable sets with measurable sum) are adapted from Apache-2.0 `LeanPool` (Copyright (c) 2026 Jonathan Ho) for Lean `v4.35.0` / Mathlib `v4.35.0`; see `NOTICE`.

See `CLAIM_MAP.tsv` for the mapping of the 22 selected declarations and `PrintAxioms.lean` for the axiom audit of all 37 checked declarations.

### License

Copyright (C) Dave Goel 2026–now. New work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Earlier public version 2 files (`db20287c`, tag `v1.01`) and adapted upstream files in `MSS251/Upstream/` retain their Apache-2.0 grants; see [`../LICENSE`](../LICENSE), [`../NOTICE`](../NOTICE), and [`../third_party/Apache-2.0.txt`](../third_party/Apache-2.0.txt).

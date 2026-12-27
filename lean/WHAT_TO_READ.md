# Reading Guide — `MSS251` Lean 4 Formalization

## How to Read the Library Comments

The docstrings and inline comments in this library are short summaries intended to orient a reader. What is proved is the Lean statement below the comment.

## Architecture and Module Map

- **`RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`**:
  Standalone Mathlib-only comparison interface locking the six compared convex-geometry theorems (`MSS251.thm_3_6_gaussian_slice`, `MSS251.volume_second_diff_le_codim4`, `MSS251.fcp_codim_le4`, `MSS251.cor_3_7_conical_fcp`, `MSS251.cor_3_7_conical_cover_countable`, `MSS251.rem_3_8a_low_rank_wall_span_fcp`) with permitted axioms `[propext, Classical.choice, Quot.sound]` and `enable_nanoda: true`. All six are proved unconditionally with zero hidden hypotheses and zero input structures.
- **`MSS251/Upstream/{IsoperimetricBasic,PrekopaLeindler,BrunnMinkowski}.lean`**:
  Prékopa–Leindler on `Fin (d + 1) → ℝ` for measurable nonnegative extended-real functions `f, g, h ≥ 0` and `0 < θ < 1` satisfying `f(x)^{1-θ} g(y)^θ ≤ h(x + y)` (`PrekopaLeindler.lean`) and Brunn–Minkowski on `EuclideanSpace ℝ (Fin (d + 1))` for nonempty measurable sets with measurable sum (`BrunnMinkowski.lean`), adapted from Apache-2.0 `LeanPool` (Copyright (c) 2026 Jonathan Ho; see `NOTICE`). The Euclidean-space convex-combination Prékopa–Leindler theorem is derived in `MSS251/Proofs/GaussianSlice.lean`.
- **`MSS251/Defs/ConicalChallengeDefs.lean`, `MSS251/Defs/Basic.lean`, `MSS251/Defs/ConvexPartitions.lean`**:
  Core Euclidean definitions (`Euc`, `omega`, `centeredGaussian`, `maxParallelSection`, `IsFiniteConvexPartition`) isolated in `ConicalChallengeDefs.lean` matching `RegistryChallenge.lean` verbatim, together with `BinaryCutTree` and tree-decomposition definitions used by `TreewidthGram.lean`.
- **`MSS251/Proofs/GaussianSlice.lean`**:
  Complete proof of **Theorem 3.6** (`thm_3_6_gaussian_slice`, `ip:thm:gaussian-slice`) and the general-dimension slice theorem (`gaussian_central_slice_general`, for `ℓ + 1 ≤ d - n`) via convex-combination Prékopa–Leindler on `Euc k`, choosing `W` orthogonal to the conditional Gaussian barycenter of `C`, and Jensen's inequality.
- **`MSS251/Proofs/RayFourthPow.lean`, `MSS251/Proofs/InverseProfiles.lean`**:
  Complete proof of the finite second-difference version of `(9.1)` (`volume_second_diff_le_codim4`, `graph_capacity.tex:29–68`, eq. `gc:eq:profiles`, `m = 4`): Brunn–Minkowski convexity of inverse parallel-section epigraphs, layering representation, raywise finite second-difference bound `ρ(t+h)⁴ - 2 ρ(t)⁴ + ρ(t-h)⁴ ≤ 2 h²`, polar integration, and integration over `s ∈ (0, A_P(C))`.
- **`MSS251/Proofs/ConicalFCP.lean`, `MSS251/Witness/ConicalFCPWitness.lean`**:
  Complete proofs of **`fcp_codim_le4`** (codimension `≤ 4` FCP), **`cor_3_7_conical_fcp`** (Corollary 3.7, all dimensions and codimensions), **`conical_section_ge_omega_mul_gaussian`** (per-cone Gaussian lower bound `ω_n γ_d(K) ≤ A_P(K ∩ B^d)`), **`cor_3_7_conical_cover_countable`** (countable overlapping origin-centered conical cover), and **`rem_3_8a_low_rank_wall_span_fcp`** (Remark 3.8(a) low-rank wall-normal span FCP), together with concrete kernel-checked 2-cell half-space witnesses (`MSS251.WitnessConical.*`) in `ℝ⁵` and `ℝ⁶`.
- **`MSS251/Paper/Statements.lean`**:
  Exports the six compared theorems in namespace `MSS251` matching `RegistryChallenge.lean` verbatim, plus the retained v1 library declaration `MSS251.thm_3_4_tree_cert`.
- **Retained v1 Auxiliary Library Modules (Outside `comparator.json`)**:
  - `MSS251/Defs/TreeCert.lean`, `Proofs/TreeCert.lean`, `Witness/TreeCertWitness.lean`: unconditional proof of Theorem 3.4 (for finite degree-4 trees with at least two leaves, positive leaf probabilities, and balanced currents/forces) and star-4 witness.
  - `MSS251/Defs/{PointwiseFourier,Thresh74Gauss}.lean`, `Proofs/{EllipsoidCore,PolarGauss,Thresh74Bridge1,Thresh74Bridge2,Thresh74,Opt74}.lean`: pointwise spectral-Fourier sharp 73/74 bound (trace identities, normal Euler identity `(7.7)`, and Fourier inequality `(7.8)` supplied explicitly in `EllipsoidCore`/`Thresh74`) and unconditional Agmon supersolution sharpness in `Opt74` (strict examples in every `n ≥ 74`, and for each `ε > 0` an example in some `n ≥ 2`).
  - `MSS251/Defs/{CritCatenoid,CritMobius,OpqHypersurfaces,SpectralBounds}.lean` and corresponding `Statements/` & `Proofs/`: Theorem 5.7, profile calculations for Theorems 5.6 and 5.8, and conditional spectral calculations for Propositions 4.4 and 5.9.
  - `MSS251/Statements/HaarConstants.lean` and `MSS251/Proofs/TreewidthGram.lean`: Theorem 3.1 constant bounds / numerical inputs and Theorem 8.7 Gram realization (when every bag's normal span has dimension `≤ n + 4`) plus conditional reduction (for the binary-cut hypotheses of 8.7, `2 ≤ n ≤ d`) to cutting-rank-`≤ n + 4` Theorem 9.1.
- **`PrintAxioms.lean`**:
  Type-checks and prints axioms for 32 selected exported main and witness declarations, confirming all depend only on `[propext, Classical.choice, Quot.sound]`.

## Verification Commands

```bash
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
lake build MSS251 RegistrySolution
lake env lean PrintAxioms.lean
```

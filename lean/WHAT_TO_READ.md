# Reading Guide — `MSS251` Lean 4 Formalization

## How to Read the Library Comments

The docstrings and inline comments in this library are short summaries intended to orient a reader. What is proved is the Lean statement below the comment.

## Architecture and Module Map

- **`RegistryChallenge.lean` & `RegistrySolution.lean` (`comparator.json`)**:
  Standalone Mathlib-only comparison interface locking **`MSS251.thm_3_4_tree_cert`** (Theorem 3.4, `ip:thm:tree-cert`) with permitted axioms `[propext, Classical.choice, Quot.sound]` and `enable_nanoda: true`.
- **`MSS251/Defs/TreeCert.lean`, `MSS251/Proofs/TreeCert.lean`, `MSS251/Paper/Statements.lean`, `MSS251/Witness/TreeCertWitness.lean`**:
  Complete, self-contained formalization of Theorem 3.4 (`MSS251.thm_3_4_tree_cert`) and a concrete kernel-checked star-4 witness (`MSS251.Witness34.*`) proving all hypotheses are jointly inhabited and nontrivial.
- **`MSS251/Defs/PointwiseFourier.lean`, `MSS251/Defs/Thresh74Gauss.lean`, `MSS251/Proofs/EllipsoidCore.lean`, `MSS251/Proofs/PolarGauss.lean`, `MSS251/Proofs/Thresh74Bridge1.lean`, `MSS251/Proofs/Thresh74Bridge2.lean`, `MSS251/Proofs/Thresh74.lean`, `MSS251/Proofs/Opt74.lean`**:
  Complete pointwise spectral-Fourier sharp threshold package: Theorems 6.1, 6.2, Corollary 6.3(b), Theorem 7.1 Parts 1–2 (`74 ≤ n ∧ (1/2) φ (n φ - a) < Nsq`), and Theorem 7.1 Part 3 (unconditional constructive sharpness via two-block Agmon ground-state supersolutions). Note that `EllipsoidCore` and `Thresh74` take `SatisfiesPointwiseFourier` / `PointwiseCriticalData` as explicit hypotheses rather than deriving them from smooth submanifold PDEs; `Opt74` constructs concrete `PointwiseCriticalData` unconditionally for every `n ≥ 74` and every `ε > 0`.
- **`MSS251/Defs/CritCatenoid.lean`, `CritMobius.lean`, `OpqHypersurfaces.lean`, `SpectralBounds.lean` and corresponding `Statements/` & `Proofs/`**:
  Unconditional first-principles proofs of Theorem 5.6 (critical catenoids, all `n ≥ 2`) and Theorem 5.7 (Fraser–Schoen critical Möbius band in `B⁴`), profile-ODE proof of Theorem 5.8 (`O(p+1) × O(q+1)` hypersurfaces), and spectral variance / Bhatia–Davis bounds for Propositions 4.4 and 5.9 (taking `VariableCurvSpectralData` and `ConstCurvSpectralData` as explicit interfaces).
- **`MSS251/Defs/Basic.lean`, `MSS251/Statements/HaarConstants.lean`**:
  Unconditional bounds, limits, and 5-digit numerical enclosures for the Haar projection constants `κ_{n,m}` and `κ_{n,∞}` (Theorem 3.1 constants).
- **`MSS251/Defs/ConvexPartitions.lean`, `MSS251/Proofs/TreewidthGram.lean`**:
  Unconditional Gram-matrix realization in `ℝ^{n+4}` for treewidth-`≤ n + 3` binary cut trees (`treeDecomposition_gram_realize`) and reduction of Theorem 8.7 (`thm_8_7_from_thm_9_1`) to an explicit Theorem 9.1 low-rank conical profile hypothesis.
- **`PrintAxioms.lean`**:
  Type-checks and prints axioms for all 20 exported main and witness declarations, confirming all depend only on `[propext, Classical.choice, Quot.sound]`.

## Verification Commands

```bash
lake build MSS251 RegistrySolution
lake env lean PrintAxioms.lean
```

<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization of the paper: Theorem 3.4 (`MSS251.thm_3_4_tree_cert`) is compared with Comparator and proved unconditionally using only Lean's three standard axioms with no external results assumed, together with 14 auxiliary proved library theorems (scope listed below; zero `sorry`, zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_michael-simon-sobolev-projection-bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization of Selected Results from *Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality*

Theorem numbers as in version 1 of the paper.
Lean 4 source: https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds/tree/main/lean

## Scope (Partial Formalization)

This repository is a **partial Lean 4 (`v4.35.0`) formalization** of Dave Goel, *Random Projections Break the Dimension Barrier in the Michael-Simon-Sobolev (1973) Inequality* (Zenodo DOI v1 [`10.5281/zenodo.25522576`](https://doi.org/10.5281/zenodo.25522576), latest [`10.5281/zenodo.25522575`](https://doi.org/10.5281/zenodo.25522575), GitHub [`david44hello/paper_michael-simon-sobolev-projection-bounds`](https://github.com/david44hello/paper_michael-simon-sobolev-projection-bounds)).

Every Lean module in the library compiles with **zero `sorry`s** and uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Compared Theorem (`comparator.json`)

The standalone Mathlib-only comparison interface (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`) compares one completely self-contained, unconditional theorem with zero hidden hypotheses and zero input structures:

- **`MSS251.thm_3_4_tree_cert`** (**Theorem 3.4**, `ip:thm:tree-cert`, `MSS251/Paper/Statements.lean`):
  For every finite degree-4 tree `T` with `b ≥ 2` marked leaves and every strictly positive probability vector `η` on its leaves:
  1. Every `3 × 3` vertex matrix `A_i = diag(f(m_0), f(m_1), f(m_2)) + f(m_3) 1 1ᵀ` at a degree-4 vertex is positive definite, and every balanced scalar leaf current `x` obeys the telescoping quadratic bound `∑_{deg(i)=4} (T_i x)ᵀ A_i (T_i x) ≤ ∑_i Q_i(x) = ∑_ℓ f(η_ℓ) x_ℓ² ≤ ∑_ℓ x_ℓ² / η_ℓ`.
  2. The inverse-determinant budget obeys `∑_{deg(i)=4} (det A_i)⁻¹ ≤ 1/24 < 27/(64 π²)`.
  3. In every finite ambient dimension `d ≥ 3`, every balanced leaf force assignment `F : V → ℝ^d` satisfies `18 √2 (∑_i √D_i)² ≤ R³` with `8π < 18√2` (strictly beating the 3-ball constant `8π`).
  - A concrete, kernel-checked star-4 witness satisfying all hypotheses (`star4_isDegFourTree`, `etaStar4_isPosLeafProb`, `xStar4_isBalanced`, `FStar4_isBalanced`, `witness_extNorm_eq_one`) is proved in `MSS251/Witness/TreeCertWitness.lean`.

### Additional Proved Library Modules (Not in `comparator.json`)

The library also contains zero-`sorry`, standard-axiom proofs of the following results from the paper (kept outside `comparator.json` because several take explicit analytic/spectral interfaces whose geometric submanifold derivations are not formalized in Lean):

1. **Pointwise Spectral-Fourier Sharp Threshold Package (Theorems 6.1, 6.2, Corollary 6.3(b), Theorem 7.1 Parts 1–3):**
   - `MSS251.EllipsoidCore.thm_6_1_ellipsoid_pointwise`, `thm_6_2_nonumbilic_pointwise`, `cor_6_3_part_b_pointwise` (`MSS251/Proofs/EllipsoidCore.lean`): regularized ellipsoidal Fourier test (`L → ∞`), trace bound `a / φ ≥ n / 2` (strict for non-scalar `B ≥ 0`), and exclusion of `2 ≤ n ≤ 5` from `SatisfiesPointwiseFourier`.
   - `MSS251.Thresh74.thm_7_1_pointwise_threshold` (`MSS251/Proofs/Thresh74.lean`, supported by `PolarGauss.lean`, `Thresh74Bridge1.lean`, `Thresh74Bridge2.lean`): proves `74 ≤ n ∧ (1/2) φ (n φ - a) < Nsq` for every `PointwiseCriticalData n` (`n ≥ 2`) with `B ≥ 0` and `B_ζ ≤ 0`, via 2-point reciprocal-moment Gaussian determinant comparison and Beta-integral slope bounds.
   - `MSS251.Opt74.thm_7_1_pointwise_optimality` (`MSS251/Proofs/Opt74.lean`): unconditional constructive sharpness via two-block Agmon ground-state supersolutions, proving existence of strict `PointwiseCriticalData n` with `B > 0, B_ζ < 0` for every `n ≥ 74` and approach to the `1/2` normal-derivative barrier for every `ε > 0`.
2. **Explicit Free-Boundary Minimal Instabilities (Theorems 5.6, 5.7, 5.8):**
   - `MSS251.thm_5_6_crit_catenoid` (`MSS251/Statements/CritCatenoid.lean`): unconditional for all `n ≥ 2` (unique symmetric critical catenoid, nonexistence of asymmetric rotational collars, profile ODE, ball containment, Minkowski identity, `|II(ν, ν)|² < n - 1`, `I(1, -1) < 0`, strict MSS quotient instability along shifted-collar variation).
   - `MSS251.thm_5_7_crit_mobius` (`MSS251/Statements/CritMobius.lean`): unconditional first-principles verification of Fraser–Schoen's critical Möbius band in `B⁴`, `|II(ν, ν)|² = 2/9`, `I(cos θ) = -(4/9) π √3 < 0`, and strict MSS quotient instability.
   - `MSS251.thm_5_8_opq_hypersurfaces` (`MSS251/Statements/OpqHypersurfaces.lean`): profile ODE trapping, Minkowski identity, `n x_k ∈ (p, p + 1) \ {n p / (p + q)}`, and negative boundary-form Rayleigh quotient for smooth `O(p + 1) × O(q + 1)` profiles (`OpqMinimalProfile p q`).
3. **Spectral Bounds, Haar Constants, and Treewidth Gram Realization:**
   - `MSS251.prop_4_4_spectrum` and `MSS251.prop_5_9_bhatia_davis` (`MSS251/Statements/SpectralBounds.lean`), taking `VariableCurvSpectralData` and `ConstCurvSpectralData` as explicit inputs.
   - `MSS251.HaarConstants.thm_3_1_kappa_bounds` and `thm_3_1_numeric_bounds` (`MSS251/Statements/HaarConstants.lean`): unconditional inequalities, limits, and certified 5-digit bounds for `κ_{n,m}` and `κ_{n,∞}`.
   - `MSS251.TreewidthGram.treeDecomposition_gram_realize` and `thm_8_7_from_thm_9_1` (`MSS251/Proofs/TreewidthGram.lean`): unconditional isometric Gram realization in `ℝ^{n+4}` for treewidth-`≤ n + 3` binary cut trees, plus reduction of Theorem 8.7 to an explicit Theorem 9.1 low-rank conical profile hypothesis.

### Results Not Formalized in This Release

The full paper proves 34 theorems (26 carrying the abstract). This partial release does **not** formalize the geometric-measure-theory and submanifold-PDE theorems: Theorems 2.1, 2.4, 2.5, 3.1 (Haar integral inequality), 3.2/3.3 (cylindrical lift), 3.6/3.7 (Gaussian slice / conical FCP), 4.1, 4.3, 4.5, 4.6, 5.2, 5.3, 5.11–5.13, the geometric PDE derivation of `PointwiseCriticalData` / `SatisfiesPointwiseFourier` and Section 7.6 graph realization in Theorem 7.1, Theorem 7.2 (Hessian ranks), Theorems 8.1–8.3, and Theorems 9.1, 9.4, 9.9, 9.10, 9.15, 9.20.

## Verification

```bash
lake build MSS251 RegistrySolution
lake env lean PrintAxioms.lean
```

See `CLAIM_MAP.tsv` for the full theorem-by-theorem mapping and `PrintAxioms.lean` for the axiom audit of all 20 checked declarations.

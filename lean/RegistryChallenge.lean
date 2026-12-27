-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Comparator Challenge — Gaussian Central-Slice Theorem (Theorem 3.6), Codimension-≤4 Inverse
Radial Profiles & FCP (Section 9.1), All-Codimension Origin-Centered Conical FCP (Corollary 3.7
and Countable Overlapping Covers), and Low-Rank Wall-Span FCP (Remark 3.8(a))

Self-contained challenge file importing Mathlib only. All definitions below match
`MSS251/Defs/ConicalChallengeDefs.lean` verbatim, and all six theorem
statements match `MSS251/Paper/Statements.lean` verbatim.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Volume `ω_n = |B^n| = π^{n/2} / Γ(n/2 + 1)` of the unit Euclidean `n`-ball. -/
noncomputable def omega (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Centered isotropic Gaussian probability measure `γ_{d, σ}` on `ℝ^d` with covariance `σ² I_d`
(product of `d` independent `N(0, σ²)` marginals pushed forward to `Euc d`). -/
noncomputable def centeredGaussian (d : ℕ) (σ : ℝ) : Measure (Euc d) :=
  (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- For a compact set `C ⊂ ℝ^d` and an `n`-dimensional linear subspace `P ⊂ ℝ^d`,
the maximal parallel `n`-section volume `A_P(C) = sup_{b ∈ P⊥} μHE[n](C ∩ (b + P))`
(`graph_capacity.tex:10–12`, `caps_hinges.tex:185`). -/
noncomputable def maxParallelSection (n : ℕ) {d : ℕ}
    (P : Submodule ℝ (Euc d)) (C : Set (Euc d)) : ℝ :=
  sSup {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
    v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal}

/-- Finite convex partition of a set `K ⊂ ℝ^d` up to Lebesgue-null overlaps. -/
def IsFiniteConvexPartition {d : ℕ} (K : Set (Euc d)) {N : ℕ} (C : Fin N → Set (Euc d)) : Prop :=
  (∀ i, IsClosed (C i) ∧ Convex ℝ (C i) ∧ C i ⊆ K) ∧
  (⋃ i : Fin N, C i) = K ∧
  (∀ i j : Fin N, i ≠ j → volume (C i ∩ C j) = 0)

/-- **Theorem 3.6 (`ip:thm:gaussian-slice`, `proj_lift.tex:384–416`)**:
Let `C ⊂ ℝ^d` be a closed convex set, let `P ⊂ ℝ^d` be an `n`-dimensional linear subspace with
`n ≥ 1` and `m = d - n ≥ 5`, and set `ℓ = m - 4`. Then for every `σ > 0` there exists an
`ℓ`-plane `W ⊆ Pᗮ` such that `γ_{n + 4, σ}(C ∩ Wᗮ) ≥ γ_{d, σ}(C)`. -/
theorem thm_3_6_gaussian_slice
    {d n : ℕ} (hn : 1 ≤ n) (hm : n + 5 ≤ d)
    {C : Set (Euc d)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ W : Submodule ℝ (Euc d), W ≤ Pᗮ ∧ Module.finrank ℝ W = d - n - 4 ∧
      ∀ (e : Euc (n + 4) ≃ₗᵢ[ℝ] Wᗮ),
        centeredGaussian d σ C ≤ centeredGaussian (n + 4) σ {x : Euc (n + 4) | (e x : Euc d) ∈ C} := by
  sorry

/-- **Inverse Radial Profile Inequality (`graph_capacity.tex:29–68`, eq. `gc:eq:profiles`, `m = 4`)**:
For every `n ≥ 1`, every closed convex set `C ⊆ B^{n+4}`, every `n`-plane `P`, and every
`t, h` with `0 < h`, `0 ≤ t - h`, `t + h ≤ 1`:
`V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²`. -/
theorem volume_second_diff_le_codim4
    {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Euc (n + 4))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_ball : C ⊆ Metric.closedBall (0 : Euc (n + 4)) 1)
    {P : Submodule ℝ (Euc (n + 4))} (hP : Module.finrank ℝ P = n)
    {t h : ℝ} (hh : 0 < h) (ht_lo : 0 ≤ t - h) (ht_hi : t + h ≤ 1) :
    (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t + h)))).toReal -
    2 * (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt t))).toReal +
    (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t - h)))).toReal ≤
      Real.pi ^ 2 * maxParallelSection n P C * h ^ 2 := by
  sorry

/-- **Codimension-`≤ 4` Finite Convex-Partition Theorem (`graph_capacity.tex:14–68`,
codimension `m ≤ 4` core of Theorem 9.1 `gc:thm:profiles`)**:
For every `n ≥ 1`, every `d` with `n ≤ d ≤ n + 4`, every finite convex partition `{C_i}` of `B^d`,
and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem fcp_codim_le4 {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hd : d ≤ n + 4)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  sorry

/-- **Corollary 3.7 (`ip:cor:conical-fcp`, `proj_lift.tex:418–432`)**:
Origin-centered conical Finite Convex-Partition inequality in all dimensions `n ≥ 1` and all
codimensions `m = d - n ≥ 0`:
for every finite conical convex partition `{K_i ∩ B^d}_{i=1}^M` of `B^d` (with closed convex cones
`K_i ⊂ ℝ^d` having apex `0`) and arbitrary `n`-planes `P_i`,
`∑_{i=1}^M A_{P_i}(K_i ∩ B^d) ≥ ω_n`. -/
theorem cor_3_7_conical_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {K : Fin M → Set (Euc d)}
    (hK_closed : ∀ i, IsClosed (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hK_cone : ∀ i, ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ K i → c • z ∈ K i)
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1)
      (fun i => K i ∩ Metric.closedBall (0 : Euc d) 1))
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) := by
  sorry

/-- **Countable Overlapping Origin-Centered Conical Cover (`graph_capacity.tex:25–26`)**:
For every `n ≥ 1` and `d ≥ n`, any countable family `{K_i}_{i : ℕ}` of closed convex cones with
apex `0` covering `B^d` (allowing arbitrary overlaps), and arbitrary `n`-planes `P_i`,
`ω_n ≤ ∑' i, A_{P_i}(K_i ∩ B^d)` in `ℝ≥0∞`. -/
theorem cor_3_7_conical_cover_countable {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {K : ℕ → Set (Euc d)}
    (hK_closed : ∀ i, IsClosed (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hK_cone : ∀ i, ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ K i → c • z ∈ K i)
    (hcov : Metric.closedBall (0 : Euc d) 1 ⊆ ⋃ i : ℕ, K i)
    (P : ℕ → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    ENNReal.ofReal (omega n) ≤
      ∑' i : ℕ, ENNReal.ofReal (maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1)) := by
  sorry

/-- **Remark 3.8(a) (`ip:rem:wall-span-tube`, `proj_lift.tex:436–440`)**:
Low-rank wall-normal span Finite Convex-Partition inequality in all dimensions `n ≥ 1` and all
codimensions `m = d - n ≥ 0`:
if a finite convex partition `{C_i}` of `B^d` is cylindrical orthogonal to a subspace `U` with
`dim U ≤ 4` (which holds when every cell is cut out inside `B^d` by half-spaces with normals in
`U`), then for arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem rem_3_8a_low_rank_wall_span_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (U : Submodule ℝ (Euc d)) (hU_dim : Module.finrank ℝ U ≤ 4)
    (hU_cyl : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc d) 1, ∀ y ∈ Uᗮ,
      z + y ∈ Metric.closedBall (0 : Euc d) 1 → (z ∈ C i ↔ z + y ∈ C i))
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  sorry

end MSS251

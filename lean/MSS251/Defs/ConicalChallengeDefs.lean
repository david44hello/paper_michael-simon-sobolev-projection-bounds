/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# MSS251.Defs.ConicalChallengeDefs

The five core real-object definitions shared verbatim with `RegistryChallenge.lean`:
`Euc`, `omega`, `centeredGaussian`, `maxParallelSection`, and `IsFiniteConvexPartition`.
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

end MSS251

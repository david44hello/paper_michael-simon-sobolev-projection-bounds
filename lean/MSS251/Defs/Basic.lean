/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Geometry.Euclidean.Volume.Measure

@[expose] public section

/-!
# MSS251.Defs.Basic

Core Euclidean, Hilbert-space, volume, Jacobian, and closed-form constant definitions
for the Michael–Simon–Sobolev projection-bounds formalization (`Mathlib v4.35.0`).
-/

open scoped RealInnerProductSpace BigOperators

namespace MSS251

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Separable real Hilbert space `ℓ²`. -/
abbrev Ell2 := lp (fun _ : ℕ => ℝ) 2

/-- Volume `ω_n = |B^n| = π^{n/2} / Γ(n/2 + 1)` of the unit Euclidean `n`-ball. -/
noncomputable def omega (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

lemma omega_pos (n : ℕ) : 0 < omega n := by
  unfold omega
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos hpi n) hgam

lemma omega_eq_volume_ball (n : ℕ) [NeZero n] :
    MeasureTheory.volume (Metric.ball (0 : Euc n) 1) = ENNReal.ofReal (omega n) := by
  simpa [omega, Fintype.card_fin] using EuclideanSpace.volume_ball (Fin n) 0 1

/-- Gram matrix of a continuous linear map `L : E →L[ℝ] H` relative to an orthonormal basis
`b` of `E`. -/
noncomputable def gramMatrix {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis (Fin n) ℝ E) (L : E →L[ℝ] H) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => inner ℝ (L (b i)) (L (b j))

/-- `n`-dimensional exterior norm / Jacobian `Jac L = √det(Lᵀ L)` of a continuous linear map
`L : E →L[ℝ] H` with respect to an orthonormal basis `b` of `E`. -/
noncomputable def jacCLM {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis (Fin n) ℝ E) (L : E →L[ℝ] H) : ℝ :=
  Real.sqrt (gramMatrix b L).det

/-- Standard-basis Jacobian of `L : ℝ^n →L[ℝ] H`. -/
noncomputable def jacEuc {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Euc n →L[ℝ] H) : ℝ :=
  jacCLM (EuclideanSpace.basisFun (Fin n) ℝ) L

/-- Frobenius inner product `L₁ : L₂ = ∑ᵢ ⟪L₁(eᵢ), L₂(eᵢ)⟫` relative to an orthonormal basis. -/
noncomputable def frobInner {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis (Fin n) ℝ E) (L₁ L₂ : E →L[ℝ] H) : ℝ :=
  ∑ i : Fin n, inner ℝ (L₁ (b i)) (L₂ (b i))

/-- Frobenius (Hilbert-Schmidt) norm `‖L‖_F = √(∑ᵢ ‖L(eᵢ)‖²)` relative to an orthonormal basis. -/
noncomputable def frobNorm {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis (Fin n) ℝ E) (L : E →L[ℝ] H) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖L (b i)‖ ^ 2)

/-- Exterior norm `|v₁ ∧ ⋯ ∧ vₙ| = √det(⟪vᵢ, vⱼ⟫)` of an `n`-tuple of vectors in a Hilbert space. -/
noncomputable def wedgeNorm {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin n → H) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin n => inner ℝ (v i) (v j)).det

/-- Closed-form finite-codimension Haar projection constant `κ_{n,m}` from eq. (3.1)
(`proj_lift.tex:12-15`), for `n ≥ 3`, `m ≥ 5`, `D = n + m`, `k = n + 4`,
`p = 1/(n-1)`, `q = n/(n-1)`. -/
noncomputable def kappa (n m : ℕ) : ℝ :=
  let D : ℝ := (n + m : ℕ)
  let k : ℝ := (n + 4 : ℕ)
  let p : ℝ := 1 / ((n : ℝ) - 1)
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let num : ℝ := ∏ j ∈ Finset.Icc 1 n,
    (Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) * Real.Gamma ((D + 1 - (j : ℝ)) / 2)) /
    (Real.Gamma ((k + 1 - (j : ℝ)) / 2) * Real.Gamma ((D + 1 - (j : ℝ) + p) / 2))
  let den : ℝ :=
    (Real.Gamma ((k + q) / 2) * Real.Gamma (D / 2)) /
    (Real.Gamma (k / 2) * Real.Gamma ((D + q) / 2))
  (num / den) ^ (((n : ℝ) - 1) / (n : ℝ))

/-- Closed-form infinite-codimension (`ℓ²`) Haar projection constant `κ_{n,∞}` from eq. (3.1)
(`proj_lift.tex:12-15`). -/
noncomputable def kappaInf (n : ℕ) : ℝ :=
  let k : ℝ := (n + 4 : ℕ)
  let p : ℝ := 1 / ((n : ℝ) - 1)
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let num : ℝ := ∏ j ∈ Finset.Icc 1 n,
    Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((k + 1 - (j : ℝ)) / 2)
  let den : ℝ := Real.Gamma ((k + q) / 2) / Real.Gamma (k / 2)
  (num / den) ^ (((n : ℝ) - 1) / (n : ℝ))

end MSS251

/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# MSS251.Defs.PointwiseFourier

Real-object definitions for the pointwise critical-point Euler equations, regularized
ellipsoidal covariance matrix `W_δ`, and the full Fourier blowup stability inequality (7.8)
(`ellipsoidal_blowup.tex:11–90`, `scalar_stability.tex:193–215`).
-/

open scoped RealInnerProductSpace BigOperators ContDiff MeasureTheory
open MeasureTheory Set

namespace MSS251

/-- Traceless part `M₀ = M - (tr M / n) I` of an `n × n` real matrix. -/
noncomputable def tracelessMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M - (Matrix.trace M / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Frobenius (Hilbert-Schmidt) inner product `M : N = tr(Mᵀ N)` of `n × n` real matrices. -/
noncomputable def matFrobInner {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (M.transpose * N)

/-- Squared Frobenius norm `|M|² = tr(Mᵀ M)` of an `n × n` real matrix. -/
noncomputable def matFrobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matFrobInner M M

/-- Quadratic form `vᵀ M v` of a matrix `M` on `v : Euc n`. -/
noncomputable def matQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j

/-- Action of a matrix `M` on a vector `v : Euc n`. -/
noncomputable def matMulEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n => ∑ j : Fin n, M i j * v j

/-- Maximum Rayleigh quotient `λ_max(M) = sup_{‖v‖ = 1} vᵀ M v`. -/
noncomputable def symmLambdaMax {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = matQuad M v}

/-- Minimum Rayleigh quotient `λ_min(M) = inf_{‖v‖ = 1} vᵀ M v`. -/
noncomputable def symmLambdaMin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = matQuad M v}

/-- Operator norm `‖B‖ = sup_{‖v‖ = 1} ‖B v‖` of an `n × n` real matrix on Euclidean space. -/
noncomputable def matOpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = ‖matMulEuc M v‖}

/-- Regularized ellipsoidal weight `H_δ(θ) = (θ · A_δ θ)^{-(n-2)/4}` on `S^{n-1}`
(`ellipsoidal_blowup.tex:25`), where `A_δ = (ε B + δ I)⁻¹`. -/
noncomputable def ellipsoidWeight {n : ℕ} (Aδ : Matrix (Fin n) (Fin n) ℝ) (θ : Euc n) : ℝ :=
  (matQuad Aδ θ) ^ (-(((n : ℝ) - 2) / 4))

/-- Regularized trace-one covariance matrix `W_δ` on the unit sphere `S^{n-1}`
(`ellipsoidal_blowup.tex:26–30`). -/
noncomputable def ellipsoidCovMatrix {n : ℕ} [NeZero n]
    (Aδ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let σ : Measure (Metric.sphere (0 : Euc n) 1) := (MeasureTheory.volume : Measure (Euc n)).toSphere
  let Z : ℝ := ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂σ
  Matrix.of fun i j =>
    (∫ θ : Metric.sphere (0 : Euc n) 1,
      (θ.1 i) * (θ.1 j) * (ellipsoidWeight Aδ θ.1) ^ 2 ∂σ) / Z

/-- Full pointwise Fourier blowup inequality (`ellipsoidal_blowup.tex:16–18`,
`scalar_stability.tex:206–210`):
for every smooth `χ : ℝ^n → ℝ` compactly supported in `ℝ^n \ {0}`,
`∫_{ℝ^n} (|Π_θ B ∇χ|² + a (φ - 2 m(θ, θ)) |χ|² / |ξ|²) dξ ≥ 0`,
where `m = B - B_ζ`, `θ = ξ / |ξ|`, and `Π_θ v = v - ⟪v, θ⟫ θ`. -/
def SatisfiesPointwiseFourier {n : ℕ}
    (φ a : ℝ) (B Bζ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let m := B - Bζ
  ∀ χ : Euc n → ℝ,
    ContDiff ℝ ∞ χ →
    IsCompact (tsupport χ) →
    (0 : Euc n) ∉ tsupport χ →
    let integrand : Euc n → ℝ := fun ξ =>
      if ξ = 0 then 0
      else
        let θ : Euc n := ‖ξ‖⁻¹ • ξ
        let gradχ : Euc n := WithLp.toLp 2 fun i => fderiv ℝ χ ξ (EuclideanSpace.single i 1)
        let Bgrad : Euc n := matMulEuc B gradχ
        let projBgrad : Euc n := Bgrad - inner ℝ Bgrad θ • θ
        ‖projBgrad‖ ^ 2 + a * (φ - 2 * matQuad m θ) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2
    Integrable integrand volume ∧ 0 ≤ ∫ ξ, integrand ξ ∂volume

/-- Admissible critical-point data `(φ, a, B, B_ζ, Nsq)` satisfying the two pointwise Euler
equations (`tr B = n φ - a`, `tr B_ζ = -a`, normal identity `|B_ζ|² - |B|² = a φ + Nsq`,
with `φ > 0, a > 0, Nsq ≥ 0`) and the full Fourier inequality (7.8) (`scalar_stability.tex:195–210`). -/
structure PointwiseCriticalData (n : ℕ) where
  φ : ℝ
  a : ℝ
  Nsq : ℝ
  B : Matrix (Fin n) (Fin n) ℝ
  Bζ : Matrix (Fin n) (Fin n) ℝ
  hφ : 0 < φ
  ha : 0 < a
  hNsq : 0 ≤ Nsq
  hB_symm : B.IsSymm
  hBζ_symm : Bζ.IsSymm
  htrB : Matrix.trace B = (n : ℝ) * φ - a
  htrBζ : Matrix.trace Bζ = -a
  hnormal : matFrobNormSq Bζ - matFrobNormSq B = a * φ + Nsq
  hfourier : SatisfiesPointwiseFourier φ a B Bζ

end MSS251

/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# MSS251.Defs.CritMobius

Exact parameterization, induced conformal factor, normal curvature, boundary domain-variation
quadratic form `I(v)`, and Möbius-invariant domain variation family `(Ω_ε)` for
Fraser–Schoen's critical Möbius band `Σ² ⊂ B⁴` (`fold_stability.tex:200–211`, Theorem 5.7).
-/

open scoped RealInnerProductSpace BigOperators

namespace MSS251

/-- Half-width `T = arctanh(1 / √3) = (1/2) log(2 + √3)` of Fraser–Schoen's critical Möbius
band (`fold_stability.tex:206`). -/
noncomputable def mobiusT : ℝ :=
  Real.log (2 + Real.sqrt 3) / 2

/-- Fraser–Schoen's explicit conformal harmonic immersion `X : ℝ × ℝ → ℝ⁴`
(`fold_stability.tex:207–209`), invariant under the Möbius involution `(t, θ) ↦ (-t, θ + π)`
and `2π`-periodic in `θ`. -/
noncomputable def mobiusX (t θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    (2 * Real.sinh t * Real.cos θ) / Real.sqrt 6,
    (2 * Real.sinh t * Real.sin θ) / Real.sqrt 6,
    (Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6,
    (Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6
  ]

/-- Conformal factor `λ(t) = √((cosh(2t) + cosh(4t)) / 3)` of `mobiusX` (`fold_stability.tex:209`). -/
noncomputable def mobiusLambda (t : ℝ) : ℝ :=
  Real.sqrt ((Real.cosh (2 * t) + Real.cosh (4 * t)) / 3)

/-- Scaled conformal factor `u(t) = 3 λ(t)² = cosh(2t) + cosh(4t)` (`fold_stability.tex:210`). -/
noncomputable def mobiusU (t : ℝ) : ℝ :=
  Real.cosh (2 * t) + Real.cosh (4 * t)

/-- Partial derivative `∂_t X(t, θ)`. -/
noncomputable def mobiusXt (t θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    (2 * Real.cosh t * Real.cos θ) / Real.sqrt 6,
    (2 * Real.cosh t * Real.sin θ) / Real.sqrt 6,
    (2 * Real.sinh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6,
    (2 * Real.sinh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6
  ]

/-- Partial derivative `∂_θ X(t, θ)`. -/
noncomputable def mobiusXθ (t θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    (-2 * Real.sinh t * Real.sin θ) / Real.sqrt 6,
    (2 * Real.sinh t * Real.cos θ) / Real.sqrt 6,
    (-2 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6,
    (2 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6
  ]

/-- Second partial derivative `∂_{tt} X(t, θ)`. -/
noncomputable def mobiusXtt (t θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    (2 * Real.sinh t * Real.cos θ) / Real.sqrt 6,
    (2 * Real.sinh t * Real.sin θ) / Real.sqrt 6,
    (4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6,
    (4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6
  ]

/-- Second partial derivative `∂_{θθ} X(t, θ)`. -/
noncomputable def mobiusXθθ (t θ : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    (-2 * Real.sinh t * Real.cos θ) / Real.sqrt 6,
    (-2 * Real.sinh t * Real.sin θ) / Real.sqrt 6,
    (-4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6,
    (-4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6
  ]

/-- Normal component `II(ν, ν)(θ)` of the boundary acceleration `λ(T)⁻² ∂_{tt} X(T, θ)`
projected orthogonally to the tangent plane `span{X_t(T, θ), X_θ(T, θ)}`. -/
noncomputable def mobiusBdyII (θ : ℝ) : Euc 4 :=
  let e1 := (mobiusLambda mobiusT)⁻¹ • mobiusXt mobiusT θ
  let e2 := (mobiusLambda mobiusT)⁻¹ • mobiusXθ mobiusT θ
  let acc := ((mobiusLambda mobiusT) ^ 2)⁻¹ • mobiusXtt mobiusT θ
  acc - inner ℝ acc e1 • e1 - inner ℝ acc e2 • e2

/-- Boundary domain-variation quadratic form `I(v)` from eq. (5.5) (`fold_stability.tex:181–183`)
evaluated on a `2π`-periodic `C¹` function `v : ℝ → ℝ` on the boundary `S ≅ S¹` of length
`L = ∫_0^{2π} λ(T) dθ = 2π√3` of the critical Möbius band (`n = 2`). -/
noncomputable def mobiusBdyForm (v : ℝ → ℝ) : ℝ :=
  let L := ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), mobiusLambda mobiusT
  (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    ((deriv v θ / mobiusLambda mobiusT) ^ 2 +
      (‖mobiusBdyII θ‖ ^ 2 - 1) * (v θ) ^ 2) * mobiusLambda mobiusT) +
  (1 / L) * (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), v θ * mobiusLambda mobiusT) ^ 2

/-- Induced area `G(ε) = |Ω_ε|` of the quotient-invariant smooth deformed Möbius band
`Ω_ε = {(t, θ) : -T + ε cos θ ≤ t ≤ T + ε cos θ} / ((t, θ) ~ (-t, θ + π))` inside `mobiusX`. -/
noncomputable def mobiusDeformedArea (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    ∫ t : ℝ in (-mobiusT + ε * Real.cos θ)..(mobiusT + ε * Real.cos θ),
      (mobiusLambda t) ^ 2

/-- Induced boundary length `J(ε) = |∂Ω_ε|` of the boundary curve `θ ↦ mobiusX (T + ε cos θ) θ`
of the deformed Möbius band `Ω_ε` (with `f ≡ 1`, `H ≡ 0`, so `J = |∂Ω_ε|`). -/
noncomputable def mobiusDeformedLength (ε : ℝ) : ℝ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    ‖(-ε * Real.sin θ) • mobiusXt (mobiusT + ε * Real.cos θ) θ +
      mobiusXθ (mobiusT + ε * Real.cos θ) θ‖

/-- Actual `n = 2` (`q = 2`, `f ≡ 1`, `H ≡ 0`) Michael–Simon–Sobolev quotient
`Q(ε) = J(ε) / G(ε)^{1/2}` along the smooth Möbius-invariant variation `Ω_ε`. -/
noncomputable def mobiusMSSQuotient (ε : ℝ) : ℝ :=
  mobiusDeformedLength ε / Real.sqrt (mobiusDeformedArea ε)

end MSS251

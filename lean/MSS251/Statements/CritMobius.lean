/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.CritMobius
import MSS251.Proofs.CritMobius

@[expose] public section

/-!
# MSS251.Statements.CritMobius

Statement of Theorem 5.7 (`fs:thm:crit-mobius`, `fold_stability.tex:200–211`, Order #2):
Fraser–Schoen's critical Möbius band `Σ² ⊂ B⁴` is a free-boundary minimal immersion into `B⁴`
with `|II(ν, ν)|² = 2/9`, boundary-form test `I(cos θ) = -(4/9) π √3 < 0`, and strictly unstable
Michael–Simon–Sobolev quotient `J / G^{1/2}` along the quotient-invariant smooth variation `Ω_ε`.
-/

open scoped RealInnerProductSpace

namespace MSS251

/-- **Theorem 5.7** (`fs:thm:crit-mobius`, `fold_stability.tex:200–211`, Order #2):
Complete first-principles verification of Fraser–Schoen's critical Möbius band `Σ² ⊂ B⁴` and
its strict instability for `J / G^{1/q}` (`n = 2, q = 2, f ≡ 1`):
1. `tanh T = 1 / √3` and `mobiusX` is Möbius-involution invariant and `2π`-periodic.
2. `mobiusX` is conformal (`⟪X_t, X_θ⟫ = 0`, `‖X_t‖² = ‖X_θ‖² = λ(t)² > 0`) and harmonic
   (`X_{tt} + X_{θθ} = 0`), with `∂_t X = mobiusXt`, `∂_θ X = mobiusXθ`, `∂_{tt} X = mobiusXtt`,
   `∂_{θθ} X = mobiusXθθ`.
3. `mobiusX` maps `[-T, T] × ℝ` into the closed unit ball `B⁴`, meets `∂B⁴` orthogonally along
   `t = T` (`‖X(T, θ)‖ = 1`, `X_t(T, θ) = √3 • X(T, θ)`, `λ(T) = √3`), with boundary length
   `2π√3` and area `π√3`.
4. Its boundary normal curvature satisfies `‖II(ν, ν)(θ)‖² = 2/9` identically (matching
   `(1 / (2 λ(T)²)) (log u)''(T) = 2/9`).
5. Testing eq. (5.5) with `v(θ) = cos θ` gives `I(cos θ) = -(4/9) π √3 < 0`.
6. Along the Möbius-invariant smooth domain variation `Ω_ε`, `mobiusMSSQuotient` has
   strictly smaller values arbitrarily close to `ε = 0` (`∃ δ > 0, ∀ ε, 0 < |ε| → |ε| < δ →
   mobiusMSSQuotient ε < mobiusMSSQuotient 0`), proving strict instability for `J / G^{1/2}`. -/
theorem thm_5_7_crit_mobius :
    Real.tanh mobiusT = 1 / Real.sqrt 3 ∧
    (∀ t θ : ℝ, mobiusX (-t) (θ + Real.pi) = mobiusX t θ ∧
      mobiusX t (θ + 2 * Real.pi) = mobiusX t θ) ∧
    (∀ t θ : ℝ,
      HasDerivAt (fun s => mobiusX s θ) (mobiusXt t θ) t ∧
      HasDerivAt (fun φ => mobiusX t φ) (mobiusXθ t θ) θ ∧
      HasDerivAt (fun s => mobiusXt s θ) (mobiusXtt t θ) t ∧
      HasDerivAt (fun φ => mobiusXθ t φ) (mobiusXθθ t θ) θ ∧
      mobiusXtt t θ + mobiusXθθ t θ = 0 ∧
      inner ℝ (mobiusXt t θ) (mobiusXθ t θ) = 0 ∧
      ‖mobiusXt t θ‖ ^ 2 = (mobiusLambda t) ^ 2 ∧
      ‖mobiusXθ t θ‖ ^ 2 = (mobiusLambda t) ^ 2 ∧
      0 < mobiusLambda t) ∧
    (∀ t θ : ℝ, t ∈ Set.Icc (-mobiusT) mobiusT → ‖mobiusX t θ‖ ≤ 1) ∧
    (∀ θ : ℝ,
      ‖mobiusX mobiusT θ‖ = 1 ∧
      mobiusXt mobiusT θ = Real.sqrt 3 • mobiusX mobiusT θ ∧
      mobiusLambda mobiusT = Real.sqrt 3 ∧
      ‖mobiusBdyII θ‖ ^ 2 = 2 / 9) ∧
    mobiusDeformedArea 0 = Real.pi * Real.sqrt 3 ∧
    mobiusDeformedLength 0 = 2 * Real.pi * Real.sqrt 3 ∧
    mobiusBdyForm Real.cos = -(4 / 9 : ℝ) * Real.pi * Real.sqrt 3 ∧
    mobiusBdyForm Real.cos < 0 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      mobiusMSSQuotient ε < mobiusMSSQuotient 0) :=
  CritMobiusProof.thm_5_7_crit_mobius_proof

end MSS251

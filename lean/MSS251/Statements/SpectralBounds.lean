/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.SpectralBounds
import MSS251.Proofs.SpectralBounds

@[expose] public section

/-!
# MSS251.Statements.SpectralBounds

Statements of:
- **Proposition 5.9** (`fs:prop:bhatia-davis`, `fold_stability.tex:228–242`): unifying Bhatia–Davis
  spectral threshold for constant-`|H_S|` free-boundary minimal submanifolds.
- **Proposition 4.4** (`sr:prop:spectrum`, `scalar_rigidity.tex:386–430`, Abstract Sentence 9):
  variance bounds and narrow spectral band exclusion `√(n - a) - √(n - b) > 1`.
-/

namespace MSS251

open MeasureTheory
open scoped RealInnerProductSpace

/-- **Proposition 5.9** (`fs:prop:bhatia-davis`, `fold_stability.tex:228–242`):
For a non-flat free-boundary minimal submanifold `Σ^n ⊂ B^D` (`n ≥ 2`) with constant
`|II(ν, ν)| = c > 0`:
1. If every active eigenvalue satisfies `μ_α < n`, then the minimum active eigenvalue `μ_min`
   satisfies `μ_min + c² - (n - 1) < 0` (strict instability under eq. (5.5)).
2. If every active eigenvalue satisfies `μ_α ≤ n` and stability holds (`∀ α ∈ supp,
   μ_α + c² - (n - 1) ≥ 0`), then `X|_S` is 2-type on `{μ_min, n}` with `c² = (n - 1) - μ_min`. -/
theorem prop_5_9_bhatia_davis {α : Type*} {n : ℕ} (D : ConstCurvSpectralData α n) :
    let μ_min := D.supp.inf' D.hsupp D.eig
    ((∀ i ∈ D.supp, D.eig i < (n : ℝ)) → constCurvRayleigh n D.c μ_min < 0) ∧
    ((∀ i ∈ D.supp, D.eig i ≤ (n : ℝ)) →
      (∀ i ∈ D.supp, 0 ≤ constCurvRayleigh n D.c (D.eig i)) →
      (∀ i ∈ D.supp, D.eig i = μ_min ∨ D.eig i = (n : ℝ)) ∧
        D.c ^ 2 = ((n : ℝ) - 1) - μ_min) :=
  SpectralBoundsProof.prop_5_9_bhatia_davis_proof D

/-- **Proposition 4.4** (`sr:prop:spectrum`, `scalar_rigidity.tex:386–430`, Abstract Sentence 9):
For a non-flat free-boundary minimal submanifold `Σ^n ⊂ B^D` stable under domain motions:
1. `Var_S(c) ≥ E[(n - Λ_X)(Λ_X - k + m)²] + |E_S[c(X - B)]|² / m`.
2. `Var(Λ_B) ≥ n - E[Λ_B]`.
3. If `Λ_X ≤ b < n` (`ρ_X`-a.e.), then `Var_S(c) ≥ (n - b) m (1 + m)`.
4. If `a ≤ Λ_B ≤ b < n` (`ρ_B`-a.e.) and the equality case `Var(Λ_B) = n - E[Λ_B]` is excluded
   (i.e. `n - E[Λ_B] < Var(Λ_B)`), then `√(n - a) - √(n - b) > 1`. -/
theorem prop_4_4_spectrum {S : Type*} [MeasurableSpace S] {D n : ℕ}
    (M : VariableCurvSpectralData S D n) :
    let k : ℝ := (n : ℝ) - 1
    let m : ℝ := ∫ x, ‖M.B x‖ ^ 2 ∂M.μS
    let dB : ℝ := ∫ l, l ∂M.ρB
    let varC : ℝ := ∫ x, (‖M.B x‖ ^ 2 - m) ^ 2 ∂M.μS
    let varB : ℝ := ∫ l, (l - dB) ^ 2 ∂M.ρB
    -- (1) Curvature variance inequality
    (∫ l, ((n : ℝ) - l) * (l - k + m) ^ 2 ∂M.ρX +
        ‖∫ x, (‖M.B x‖ ^ 2) • (M.X x - M.B x) ∂M.μS‖ ^ 2 / m ≤ varC) ∧
    -- (2) Spectral variance bound for Λ_B
    ((n : ℝ) - dB ≤ varB) ∧
    -- (3) Spectral cap Λ_X ≤ b < n implies Var_S(c) ≥ (n - b) m (1 + m)
    (∀ b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρX, l ≤ b) →
      ((n : ℝ) - b) * m * (1 + m) ≤ varC) ∧
    -- (4) Narrow spectral band exclusion: a ≤ Λ_B ≤ b < n and strict variance bound
    --     implies √(n - a) - √(n - b) > 1
    (∀ a b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρB, a ≤ l ∧ l ≤ b) →
      (n : ℝ) - dB < varB →
      1 < Real.sqrt ((n : ℝ) - a) - Real.sqrt ((n : ℝ) - b)) :=
  SpectralBoundsProof.prop_4_4_spectrum_proof M

end MSS251

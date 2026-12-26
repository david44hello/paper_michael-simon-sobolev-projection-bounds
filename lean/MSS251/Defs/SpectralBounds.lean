/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic

@[expose] public section

/-!
# MSS251.Defs.SpectralBounds

First-principles definitions for:
- **Proposition 5.9** (`fs:prop:bhatia-davis`, `fold_stability.tex:228–242`): unifying Bhatia–Davis
  spectral threshold for constant-`|H_S|` free-boundary minimal submanifolds.
- **Proposition 4.4** (`sr:prop:spectrum`, `scalar_rigidity.tex:386–430`, Abstract Sentence 9):
  curvature variance bounds and narrow spectral band exclusion `√(n - a) - √(n - b) > 1` for
  free-boundary minimal submanifolds of variable boundary curvature.
-/

noncomputable section

namespace MSS251

open MeasureTheory
open scoped RealInnerProductSpace BigOperators

/-- Discrete spectral distribution of `X|_S = ∑_α X_α` into `L²(S)`-orthogonal eigencomponents of
`-Δ_S` on a compact non-flat free-boundary minimal submanifold `Σ^n ⊂ B^D` (`k = n - 1`) with
constant boundary normal curvature `|II(ν, ν)| = c > 0` (`fold_stability.tex:228–242`).
On a compact boundary `S`, `-Δ_S` has discrete spectrum diverging to `+∞`, so any coordinate
expansion supported below a finite bound has finite active support `supp : Finset α`. -/
structure ConstCurvSpectralData (α : Type*) (n : ℕ) where
  supp : Finset α
  hsupp : supp.Nonempty
  eig : α → ℝ
  weight : α → ℝ
  c : ℝ
  hc : 0 < c
  hweight_pos : ∀ i ∈ supp, 0 < weight i
  hweight_sum : ∑ i ∈ supp, weight i = 1
  hmean : ∑ i ∈ supp, weight i * eig i = (n : ℝ) - 1
  hvar : ∑ i ∈ supp, weight i * (eig i - ((n : ℝ) - 1)) ^ 2 = c ^ 2

/-- Normalized boundary stability Rayleigh quotient `I(v) / ∫_S v² = μ + c² - (n - 1)` for a
mean-zero eigenfunction `v` of `-Δ_S` with eigenvalue `μ` when `|II(ν, ν)| ≡ c`. -/
def constCurvRayleigh (n : ℕ) (c μ : ℝ) : ℝ :=
  μ + c ^ 2 - ((n : ℝ) - 1)

/-- Spectral and geometric boundary data for a compact non-flat free-boundary minimal submanifold
`Σ^n ⊂ B^D` (`k = n - 1`, `X = ν` on `S`, `f ≡ 1`, normalized boundary measure `μS`) as in
**Proposition 4.4** (`scalar_rigidity.tex:375–430`). -/
structure VariableCurvSpectralData (S : Type*) [MeasurableSpace S] (D n : ℕ) where
  μS : Measure S
  hprobS : IsProbabilityMeasure μS
  ρX : Measure ℝ
  hprobX : IsProbabilityMeasure ρX
  ρB : Measure ℝ
  hprobB : IsProbabilityMeasure ρB
  X : S → Euc D
  B : S → Euc D
  AB : S → Euc D
  /-- `c(x) = |B(x)|²` (`scalar_rigidity.tex:380`). -/
  c : S → ℝ := fun x => ‖B x‖ ^ 2
  /-- `m = E_S[c] > 0` (non-flatness). -/
  hm_pos : 0 < ∫ x, ‖B x‖ ^ 2 ∂μS
  /-- Pointwise unit sphere and orthogonality identities (`|X| = 1`, `X · B = 0`, `X · AB = c`). -/
  hX_norm : ∀ x : S, ‖X x‖ = 1
  hXB_orth : ∀ x : S, inner ℝ (X x) (B x) = 0
  hXAB_eq : ∀ x : S, inner ℝ (X x) (AB x) = ‖B x‖ ^ 2
  /-- Zero boundary means `E_S[X] = 0`, `E_S[B] = 0`. -/
  hX_mean : ∫ x, X x ∂μS = 0
  hB_mean : ∫ x, B x ∂μS = 0
  /-- Integrability of the boundary fields and spectral moments. -/
  hint_X : Integrable X μS
  hint_B : Integrable B μS
  hint_AB : Integrable AB μS
  hint_c : Integrable (fun x => ‖B x‖ ^ 2) μS
  hint_c2 : Integrable (fun x => (‖B x‖ ^ 2) ^ 2) μS
  hint_BAB : Integrable (fun x => inner ℝ (B x) (AB x)) μS
  hint_AB2 : Integrable (fun x => ‖AB x‖ ^ 2) μS
  hint_cXB : Integrable (fun x => (‖B x‖ ^ 2) • (X x - B x)) μS
  hint_ρX1 : Integrable (fun l : ℝ => l) ρX
  hint_ρX2 : Integrable (fun l : ℝ => l ^ 2) ρX
  hint_ρX3 : Integrable (fun l : ℝ => l ^ 3) ρX
  hint_ρB1 : Integrable (fun l : ℝ => l) ρB
  hint_ρB2 : Integrable (fun l : ℝ => l ^ 2) ρB
  /-- Mean-zero orthogonality of `AB` against constants: `∫_S AB = 0` (`A = -Δ_S` self-adjoint). -/
  hAB_mean : ∫ x, AB x ∂μS = 0
  /-- Spectral moments of `Λ_X`: `E[Λ_X] = k`, `E[(Λ_X - k)²] = m`, and
  `E_S[B · (A - n) B] = E[(Λ_X - k)² (Λ_X - n)]`. -/
  hρX_mean : ∫ l, l ∂ρX = (n : ℝ) - 1
  hρX_var : ∫ l, (l - ((n : ℝ) - 1)) ^ 2 ∂ρX = ∫ x, ‖B x‖ ^ 2 ∂μS
  hρX_BAB : ∫ x, inner ℝ (B x) (AB x - (n : ℝ) • B x) ∂μS =
    ∫ l, (l - ((n : ℝ) - 1)) ^ 2 * (l - (n : ℝ)) ∂ρX
  /-- Spectral moments of `Λ_B`: `m E[Λ_B] = E_S[B · AB]` and
  `m Var(Λ_B) = E_S[|(A - E[Λ_B]) B|²]`. -/
  hρB_mean : (∫ x, ‖B x‖ ^ 2 ∂μS) * (∫ l, l ∂ρB) = ∫ x, inner ℝ (B x) (AB x) ∂μS
  hρB_var : (∫ x, ‖B x‖ ^ 2 ∂μS) * (∫ l, (l - (∫ s, s ∂ρB)) ^ 2 ∂ρB) =
    ∫ x, ‖AB x - (∫ s, s ∂ρB) • B x‖ ^ 2 ∂μS
  /-- Domain-motion stability eq. (5.5) tested on every shifted coordinate field `X - B - d`
  (`scalar_rigidity.tex:397–405`). -/
  hstable_shift : ∀ d : Euc D,
    0 ≤ ∫ x, (inner ℝ (X x - B x - d) ((((n : ℝ) - 1) • X x + B x - AB x) -
          ((n : ℝ) - 1) • (X x - B x - d)) +
        ‖B x‖ ^ 2 * ‖X x - B x - d‖ ^ 2) ∂μS +
      ((n : ℝ) - 1) * ‖∫ x, (X x - B x - d) ∂μS‖ ^ 2

end MSS251

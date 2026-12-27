/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# MSS251.Defs.CritCatenoid

First-principles definitions for **Theorem 5.6** (`fs:thm:crit-catenoid`, `fold_stability.tex:183–198`,
Order #4): all $n$-dimensional critical catenoids and rotational minimal collars ($n \ge 2$).

We parameterize the unrescaled rotational minimal profile solving
`r r'' = (n - 1)(1 + r'^2)`, `r(0) = 1`, `r'(0) = 0`, `r'(t) = sgn(t) √(r(t)^(2n-2) - 1)`
by inverting the nonsingular arclength-axial integral
`t_n(u) = ∫_0^{√(u^(2n-2)-1)} (1/(n-1)) (1 + x^2)^((3 - 2n)/(2n - 2)) dx = ∫_1^u dw / √(w^(2n-2) - 1)`.
-/

noncomputable section

namespace MSS251

/-- Threshold radius `u₀ = n^(1 / (2n - 2)) > 1` where `g_n(u) = √(u^(2n-2) - 1) / u^n`
attains its maximum (`fold_stability.tex:190`). -/
def catenoidU0 (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2))

/-- Nonsingular integral representation of the axial height `t_n(u) = ∫_1^u dw / √(w^(2n-2) - 1)`
obtained via `w = (1 + x^2)^(1 / (2n - 2))`. Well-defined and smooth for all `u > 1`,
with `catenoidTime n 1 = 0` and derivative `(u^(2n-2) - 1)^(-1/2)`. -/
def catenoidTime (n : ℕ) (u : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.sqrt (u ^ (2 * n - 2) - 1),
    ((1 : ℝ) / ((n : ℝ) - 1)) * (1 + x ^ 2) ^ ((3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2))

/-- Center-alignment function `F_n(u) = t_n(u) - u / √(u^(2n-2) - 1)` (`fold_stability.tex:189`). -/
def catenoidF (n : ℕ) (u : ℝ) : ℝ :=
  catenoidTime n u - u / Real.sqrt (u ^ (2 * n - 2) - 1)

/-- Rescaling function `g_n(u) = √(u^(2n-2) - 1) / u^n = 1 / R` (`fold_stability.tex:189`). -/
def catenoidG (n : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (u ^ (2 * n - 2) - 1) / u ^ n

/-- Squared rescaling function in `z = u^2`: `h_n(z) = z⁻¹ - z⁻ⁿ` (`fold_stability.tex:191`). -/
def catenoidH (n : ℕ) (z : ℝ) : ℝ :=
  z⁻¹ - (z ^ n)⁻¹

/-- Symmetric rotational minimal profile `r_n(t)` solving `r_n(0) = 1`, `r_n(-t) = r_n(t)`,
`r_n(t_n(u)) = u` for all `u ≥ 1`, defined via the left inverse of `catenoidTime n` on `[1, ∞)`. -/
def catenoidRadius (n : ℕ) (t : ℝ) : ℝ :=
  Function.invFunOn (catenoidTime n) (Set.Ici (1 : ℝ)) |t|

/-- Rescaled boundary normal curvature squared `|II(ν, ν)|² = R² κ_t(T)² = (n - 1)² / (u^(2n-2) - 1)`
at boundary radius `u > 1` (`fold_stability.tex:196`). -/
def catenoidBdyIISq (n : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ) - 1) ^ 2 / (u ^ (2 * n - 2) - 1)

/-- Normalized boundary stability form `I(v) / |S_1|` (`fold_stability.tex` eq. (5.5)) evaluated on
a function taking constant values `v₁` on `S_1 = {t = T}` and `v₂` on `S_2 = {t = -T}`
(where `|S_1| = |S_2| = |S| / 2` and `∇_S v = 0`). -/
def catenoidConstBdyForm (n : ℕ) (u v₁ v₂ : ℝ) : ℝ :=
  (catenoidBdyIISq n u - ((n : ℝ) - 1)) * (v₁ ^ 2 + v₂ ^ 2) +
    (((n : ℝ) - 1) / 2) * (v₁ + v₂) ^ 2

/-- Volume of the shifted catenoid collar `t ∈ [-T + ε, T + ε]` rescaled by `R = 1 / g_n(u)`
(divided by the constant sphere volume `ω_{n-1} > 0`, which cancels in `J / G^((n-1)/n)`). -/
def catenoidShiftVol (n : ℕ) (u ε : ℝ) : ℝ :=
  let T := catenoidTime n u
  let R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
  R ^ (-(n : ℤ)) * ∫ t in (-T + ε)..(T + ε), (catenoidRadius n t) ^ (2 * n - 2)

/-- Boundary area of the shifted catenoid collar `t ∈ [-T + ε, T + ε]` rescaled by `R = 1 / g_n(u)`
(divided by the same constant sphere volume `ω_{n-1} > 0`). -/
def catenoidShiftBdy (n : ℕ) (u ε : ℝ) : ℝ :=
  let T := catenoidTime n u
  let R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
  R ^ (-((n - 1 : ℕ) : ℤ)) *
    ((catenoidRadius n (T + ε)) ^ (n - 1) + (catenoidRadius n (-T + ε)) ^ (n - 1))

/-- Rescaled Michael–Simon–Sobolev quotient `J / G^{(n-1)/n}` (up to the constant positive factor
`ω_{n-1}^{1/n}`) along the smooth shifted-collar variation `Σ_ε` (`f ≡ 1`, `H ≡ 0`). -/
def catenoidMSSQuotient (n : ℕ) (u ε : ℝ) : ℝ :=
  catenoidShiftBdy n u ε / (catenoidShiftVol n u ε) ^ (((n : ℝ) - 1) / (n : ℝ))

end MSS251

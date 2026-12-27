/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib

@[expose] public section

/-!
# MSS251.Defs.OpqHypersurfaces

First-principles definitions for **Theorem 5.8** (`fs:thm:opq-hypersurfaces`,
`fold_stability.tex:213–226`, Order #3): connected-boundary `O(p + 1) × O(q + 1)`-invariant
free-boundary minimal hypersurfaces `Σ^n ≅ D^{p+1} × S^q ⊂ B^{n+1} ⊂ B^D` (`p, q ≥ 1`,
`n = p + q + 1 ≥ 3`).
-/

noncomputable section

namespace MSS251

open Filter Topology

/-- Smooth arclength-parameterized profile `(r₁(s), r₂(s))` on `[0, L]` of an
`O(p + 1) × O(q + 1)`-invariant free-boundary minimal hypersurface `Σ^n ≅ D^{p+1} × S^q`
starting orthogonally from `(0, 1)` (`θ(0) = 0`) and meeting the sphere of radius
`R = √(r₁(L)² + r₂(L)²)` orthogonally at `s = L` (`r₁(L) sin θ(L) = r₂(L) cos θ(L)`). -/
structure OpqMinimalProfile (p q : ℕ) where
  L : ℝ
  r₁ : ℝ → ℝ
  r₂ : ℝ → ℝ
  θ : ℝ → ℝ
  θ0' : ℝ
  hL : 0 < L
  hr1_zero : r₁ 0 = 0
  hr2_zero : r₂ 0 = 1
  hθ_zero : θ 0 = 0
  hr1_cont : ContinuousOn r₁ (Set.Icc 0 L)
  hr2_cont : ContinuousOn r₂ (Set.Icc 0 L)
  hθ_cont : ContinuousOn θ (Set.Icc 0 L)
  hr1_pos : ∀ s : ℝ, s ∈ Set.Ioc 0 L → 0 < r₁ s
  hr2_pos : ∀ s : ℝ, s ∈ Set.Icc 0 L → 0 < r₂ s
  hr1_deriv : ∀ s : ℝ, s ∈ Set.Icc 0 L → HasDerivAt r₁ (Real.cos (θ s)) s
  hr2_deriv : ∀ s : ℝ, s ∈ Set.Icc 0 L → HasDerivAt r₂ (Real.sin (θ s)) s
  /-- Minimality ODE `θ'(s) = q cos θ / r₂ - p sin θ / r₁` on `(0, L]`. -/
  hθ_deriv_pos : ∀ s : ℝ, s ∈ Set.Ioc 0 L →
    HasDerivAt θ ((q : ℝ) * Real.cos (θ s) / r₂ s - (p : ℝ) * Real.sin (θ s) / r₁ s) s
  /-- Smoothness (`C¹`) of `θ` at the core `s = 0`. -/
  hθ_deriv_zero : HasDerivAt θ θ0' 0
  hθ_deriv_tendsto : Tendsto (deriv θ) (𝓝[>] (0 : ℝ)) (𝓝 θ0')
  /-- Free-boundary orthogonality at `s = L`: `(r₁(L), r₂(L)) ∥ (cos θ(L), sin θ(L))`. -/
  hfb_orth : r₁ L * Real.sin (θ L) = r₂ L * Real.cos (θ L)

/-- Rescaled squared radius `x_k = r₁(L)² / (r₁(L)² + r₂(L)²) ∈ (0, 1)` on the unit-ball
boundary `S ≅ S^p(√x_k) × S^q(√(1 - x_k))`. -/
def OpqMinimalProfile.boundaryX {p q : ℕ} (P : OpqMinimalProfile p q) : ℝ :=
  (P.r₁ P.L) ^ 2 / ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2)

/-- Unrescaled profile volume integral `∫_0^L r₁(s)^p r₂(s)^q ds` (equals `|Σ| / (ω_p ω_q)`). -/
def OpqMinimalProfile.profileVol {p q : ℕ} (P : OpqMinimalProfile p q) : ℝ :=
  ∫ s in (0 : ℝ)..P.L, (P.r₁ s) ^ p * (P.r₂ s) ^ q

/-- Unrescaled boundary area factor `r₁(L)^p r₂(L)^q √(r₁(L)² + r₂(L)²)`
(equals `R · |S| / (ω_p ω_q)` before rescaling by `R⁻ⁿ`, so `|S| = n |Σ|` reads
`profileBdy = (p + q + 1) * profileVol`). -/
def OpqMinimalProfile.profileBdy {p q : ℕ} (P : OpqMinimalProfile p q) : ℝ :=
  (P.r₁ P.L) ^ p * (P.r₂ P.L) ^ q * Real.sqrt ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2)

/-- Boundary normal curvature squared `|II(ν, ν)|²` on `S ≅ S^p(√x) × S^q(√(1 - x))`,
computed from minimality `H = 0` and the spherical principal curvatures `√(1 - x)/√x` (mult `p`)
and `-√x/√(1 - x)` (mult `q`):
`|II(ν, ν)|² = (p √(1 - x)/√x - q √x/√(1 - x))² = (p - (p + q) x)² / (x (1 - x))`. -/
def opqBdyIISq (p q : ℕ) (x : ℝ) : ℝ :=
  ((p : ℝ) * (Real.sqrt (1 - x) / Real.sqrt x) -
    (q : ℝ) * (Real.sqrt x / Real.sqrt (1 - x))) ^ 2

/-- Rayleigh quotient `I(v) / ∫_S v²` of the free-boundary stability form eq. (5.5)
(`fold_stability.tex:180`) on a mean-zero eigenfunction `v` of `-Δ_S` with eigenvalue `μ`,
where `n - 1 = p + q` and `|II(ν, ν)|² = opqBdyIISq p q x`. -/
def opqEigenRayleigh (p q : ℕ) (x μ : ℝ) : ℝ :=
  μ + (opqBdyIISq p q x - ((p : ℝ) + (q : ℝ)))

end MSS251

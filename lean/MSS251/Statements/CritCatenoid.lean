/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.CritCatenoid
import MSS251.Proofs.CritCatenoid

@[expose] public section

/-!
# MSS251.Statements.CritCatenoid

Statement of **Theorem 5.6** (`fs:thm:crit-catenoid`, `fold_stability.tex:183–198`, Order #4):
for every `n ≥ 2`, there is a unique symmetric `n`-dimensional critical catenoid in `B^{n+1} ⊂ B^D`
(`u_* > u_0`, `F_n(u_*) = 0`), no asymmetric rotational minimal collar satisfies `g_n(u_1) = g_n(u_2)`
and `F_n(u_1) + F_n(u_2) = 0`, the critical catenoid satisfies the exact free-boundary minimal
profile equations and Minkowski identity `|S| = n |Σ|`, its boundary normal curvature obeys
`|II(ν, ν)|² = (n - 1)² / (u_*^(2n-2) - 1) < n - 1` (so `I(1, -1) < 0`), and its
Michael–Simon–Sobolev quotient `J / G^{(n-1)/n}` is strictly unstable along the smooth
shifted-collar variation `Σ_ε`.
-/

namespace MSS251

/-- **Theorem 5.6** (`fs:thm:crit-catenoid`, `fold_stability.tex:183–198`, Order #4):
All critical catenoids and rotational minimal collars, every `n ≥ 2`. -/
theorem thm_5_6_crit_catenoid (n : ℕ) (hn : 2 ≤ n) :
    -- (1) Existence and uniqueness of the symmetric critical catenoid parameter u_* > u_0
    (∃! u : ℝ, 1 < u ∧ catenoidF n u = 0) ∧
    -- (2) No asymmetric rotational minimal collar exists
    (∀ u₁ u₂ : ℝ, 1 < u₁ → 1 < u₂ →
      catenoidG n u₁ = catenoidG n u₂ →
      catenoidF n u₁ + catenoidF n u₂ = 0 →
      u₁ = u₂) ∧
    -- (3) For the unique critical catenoid parameter u_*, full profile, geometry,
    --     boundary-form negativity, and direct strict MSS instability hold
    (∀ u : ℝ, 1 < u → catenoidF n u = 0 →
      let T := catenoidTime n u
      let R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
      -- (3a) Waist threshold u_* > u_0 and r'(T)^2 = u_*^(2n-2) - 1 > n - 1
      catenoidU0 n < u ∧
      ((n : ℝ) - 1) < u ^ (2 * n - 2) - 1 ∧
      -- (3b) Integral identity certifying catenoidTime n u = ∫_1^u dw / √(w^(2n-2) - 1)
      catenoidTime n 1 = 0 ∧
      (∀ w : ℝ, 1 < w →
        HasDerivAt (catenoidTime n) (1 / Real.sqrt (w ^ (2 * n - 2) - 1)) w) ∧
      -- (3c) Profile ODE and free-boundary containment in B^{n+1}
      catenoidRadius n 0 = 1 ∧
      catenoidRadius n T = u ∧
      (∀ t : ℝ, t ∈ Set.Icc (-T) T →
        (catenoidRadius n t) ^ 2 + t ^ 2 ≤ R ^ 2) ∧
      (catenoidRadius n T) ^ 2 + T ^ 2 = R ^ 2 ∧
      (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) →
        HasDerivAt (catenoidRadius n)
          (Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)) t ∧
        HasDerivAt (fun s => Real.sqrt ((catenoidRadius n s) ^ (2 * n - 2) - 1))
          (((n : ℝ) - 1) * (catenoidRadius n t) ^ (2 * n - 3)) t) ∧
      -- (3d) Free-boundary orthogonality: X_t(T, θ) = (1 / T) X(T, θ)
      Real.sqrt (u ^ (2 * n - 2) - 1) / u = 1 / T ∧
      -- (3e) Exact Minkowski identity |S| = n |Σ|
      catenoidShiftBdy n u 0 = (n : ℝ) * catenoidShiftVol n u 0 ∧
      -- (3f) Boundary normal curvature |II(ν, ν)|² < n - 1 and boundary form I(1, -1) < 0
      catenoidBdyIISq n u < (n : ℝ) - 1 ∧
      catenoidConstBdyForm n u 1 (-1) < 0 ∧
      -- (3g) Direct strict instability of J / G^{(n-1)/n} along Σ_ε
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        catenoidMSSQuotient n u ε < catenoidMSSQuotient n u 0)) :=
  CritCatenoidProof.thm_5_6_crit_catenoid_proof n hn

end MSS251

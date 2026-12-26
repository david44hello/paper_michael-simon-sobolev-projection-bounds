/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.OpqHypersurfaces
import MSS251.Proofs.OpqHypersurfaces

@[expose] public section

/-!
# MSS251.Statements.OpqHypersurfaces

Statement of **Theorem 5.8** (`fs:thm:opq-hypersurfaces`, `fold_stability.tex:213–226`, Order #3):
every compact smooth `O(p + 1) × O(q + 1)`-invariant free-boundary minimal hypersurface
`Σ^n ≅ D^{p+1} × S^q ⊂ B^{n+1} ⊂ B^D` (`p, q ≥ 1`, `n = p + q + 1 ≥ 3`) with connected boundary
`S ≅ S^p(√x_k) × S^q(√(1 - x_k))` is strictly unstable under eq. (5.5), tested on either a first
spherical harmonic on `S^p(√x_k)` (eigenvalue `p / x_k`) or on `S^q(√(1 - x_k))` (eigenvalue
`q / (1 - x_k)`).
-/

namespace MSS251

/-- **Theorem 5.8** (`fs:thm:opq-hypersurfaces`, `fold_stability.tex:213–226`, Order #3):
For every `p, q ≥ 1` (`n = p + q + 1 ≥ 3`) and every smooth `O(p + 1) × O(q + 1)`-invariant
free-boundary minimal profile `P` from `(0, 1)` to `s = L > 0`:
1. The initial slope satisfies `θ'(0) = q / (p + 1) > 0` and the tangent angle is trapped strictly
   in `(0, π / 2)` for all `s ∈ (0, L]`.
2. The Minkowski identity `|S| = n |Σ|` (`P.profileBdy = (p + q + 1) * P.profileVol`) and
   Laplacian projection identity hold, forcing `n * x_k ∈ (p, p + 1)` where `x_k = P.boundaryX ∈ (0, 1)`.
3. By ODE uniqueness against the Clifford ray, `x_k ≠ p / (p + q)`.
4. `|II(ν, ν)|² = (p - (p + q) x_k)² / (x_k (1 - x_k))`, and a first spherical harmonic on either
   `S^p(√x_k)` (`μ = p / x_k`) or `S^q(√(1 - x_k))` (`μ = q / (1 - x_k)`) makes the boundary
   stability form eq. (5.5) strictly negative (`I(v) / ∫_S v² < 0`). -/
theorem thm_5_8_opq_hypersurfaces (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (P : OpqMinimalProfile p q) :
    let n : ℕ := p + q + 1
    let x := P.boundaryX
    let t := (p : ℝ) - ((p : ℝ) + (q : ℝ)) * x
    P.θ0' = (q : ℝ) / ((p : ℝ) + 1) ∧
    (∀ s : ℝ, s ∈ Set.Ioc 0 P.L → 0 < P.θ s ∧ P.θ s < Real.pi / 2) ∧
    0 < P.profileVol ∧
    P.profileBdy = (n : ℝ) * P.profileVol ∧
    0 < x ∧ x < 1 ∧
    (p : ℝ) < (n : ℝ) * x ∧ (n : ℝ) * x < (p : ℝ) + 1 ∧
    x ≠ (p : ℝ) / ((p : ℝ) + (q : ℝ)) ∧
    opqBdyIISq p q x = t ^ 2 / (x * (1 - x)) ∧
    (opqEigenRayleigh p q x ((p : ℝ) / x) < 0 ∨
      opqEigenRayleigh p q x ((q : ℝ) / (1 - x)) < 0) :=
  OpqHypersurfacesProof.thm_5_8_opq_hypersurfaces_proof p q hp hq P

end MSS251

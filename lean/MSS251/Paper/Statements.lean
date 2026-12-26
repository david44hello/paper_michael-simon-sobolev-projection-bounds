/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.TreeCert
import MSS251.Proofs.TreeCert

@[expose] public section

/-!
# Main Statements — Theorem 3.4 (`ip:thm:tree-cert`)

Each declaration matches the corresponding printed theorem in `proj_lift.tex`.
-/

namespace MSS251

open scoped BigOperators

/-- Theorem 3.4 (`ip:thm:tree-cert`, `proj_lift.tex:276–297`):
Explicit `n = 3` degree-4 tree certificate for scalar quadratic duality.

For every finite degree-4 tree `T` with `b ≥ 2` marked leaves and every strictly positive
probability vector `η` on its leaves:
- (a) Every `3 × 3` vertex matrix `A_i` at a degree-4 vertex is positive definite, and for every
  balanced scalar leaf current vector `x`,
  `∑_{deg(i)=4} (T_i x)^T A_i (T_i x) ≤ ∑_i Q_i(x) = ∑_ℓ f(η_ℓ) x_ℓ^2 ≤ ∑_ℓ x_ℓ^2 / η_ℓ`.
- (b) The inverse-determinant budget obeys `∑_{deg(i)=4} (det A_i)⁻¹ ≤ 1/24 < 27/(64 π^2)`.
- Consequence (`ip:eq:tree-strict-ball`): In every finite ambient dimension `d ≥ 3`, every balanced
  leaf force assignment `F` satisfies `18√2 (∑_i √D_i)^2 ≤ R^3`, with `8π < 18√2`. -/
theorem thm_3_4_tree_cert
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : IsDegFourTree T)
    (e : ∀ i : V, T.degree i = 4 → (Fin 4 ≃ T.neighborFinset i)) :
    (∀ (η : V → ℝ), IsPosLeafProb T η →
      (∀ (i : V) (hi : T.degree i = 4), (vertexMatrix T η i (e i hi)).PosDef) ∧
      (∀ (x : V → ℝ), IsBalancedLeafCurrent T x →
        (∑ i : {v : V // T.degree v = 4},
          dotProduct (vertexCurrentVec T x i.1 (e i.1 i.2))
            ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
              (vertexCurrentVec T x i.1 (e i.1 i.2))))
          ≤ ∑ i : V, vertexQuadForm T η x i ∧
        (∑ i : V, vertexQuadForm T η x i =
          ∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2) ∧
        (∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2 ≤
          ∑ ℓ ∈ leaves T, (x ℓ) ^ 2 / η ℓ)) ∧
      ((∑ i : {v : V // T.degree v = 4},
          (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹) ≤ 1 / 24 ∧
        (1 : ℝ) / 24 < 27 / (64 * Real.pi ^ 2))) ∧
    (∀ (d : ℕ), 3 ≤ d → ∀ (F : V → EuclideanSpace ℝ (Fin d)), IsBalancedLeafForce T F →
      18 * Real.sqrt 2 * (∑ i : V, Real.sqrt (vertexExtNorm T F e i)) ^ 2 ≤
        (totalLeafForce T F) ^ 3 ∧
      8 * Real.pi < 18 * Real.sqrt 2) :=
  thm_3_4_tree_cert_proof T hT e

end MSS251

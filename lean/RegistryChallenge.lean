-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Comparator Challenge — Theorem 3.4 (`ip:thm:tree-cert`)

Self-contained challenge file importing Mathlib only. States **Theorem 3.4** (`ip:thm:tree-cert`,
`proj_lift.tex:276–297`): the explicit `n = 3` degree-4 tree certificate for scalar quadratic
duality and the strict 3-ball beating bound `18 √2 (∑_i √D_i)² ≤ R³` (`8π < 18√2`) in every
finite ambient dimension `d ≥ 3`.

All definitions below match `MSS251/Defs/TreeCert.lean` verbatim, and the theorem statement matches
`MSS251/Paper/Statements.lean` verbatim.
-/

namespace MSS251

open scoped BigOperators

section TreeDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of leaves (degree-1 vertices) of a finite simple graph. -/
def leaves (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  Finset.univ.filter (fun v => T.degree v = 1)

/-- A finite degree-4 tree with at least 2 marked leaves (every leaf is marked,
all vertices have degree at most 4). -/
def IsDegFourTree (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ 2 ≤ (leaves T).card ∧ ∀ v : V, T.degree v ≤ 4

/-- Strictly positive probability vector supported on the leaves of `T`. -/
def IsPosLeafProb (T : SimpleGraph V) [DecidableRel T.Adj] (η : V → ℝ) : Prop :=
  (∀ v : V, T.degree v = 1 → 0 < η v) ∧
  (∀ v : V, T.degree v ≠ 1 → η v = 0) ∧
  ∑ ℓ ∈ leaves T, η ℓ = 1

/-- Balanced scalar leaf current vector supported on the leaves of `T`. -/
def IsBalancedLeafCurrent (T : SimpleGraph V) [DecidableRel T.Adj] (x : V → ℝ) : Prop :=
  (∀ v : V, T.degree v ≠ 1 → x v = 0) ∧
  ∑ ℓ ∈ leaves T, x ℓ = 0

/-- Balanced vector-valued leaf forces in `ℝ^d` supported on the leaves of `T`. -/
def IsBalancedLeafForce {d : ℕ} (T : SimpleGraph V) [DecidableRel T.Adj]
    (F : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ v : V, T.degree v ≠ 1 → F v = 0) ∧
  ∑ ℓ ∈ leaves T, F ℓ = 0

/-- The vertex set of the branch on the `v`-side obtained by deleting edge `{u, v}` from `T`. -/
noncomputable def branchSet (T : SimpleGraph V) (u v : V) : Finset V :=
  letI := Classical.decPred (fun w : V => (T.deleteEdges {s(u, v)}).Reachable v w)
  Finset.univ.filter (fun w => (T.deleteEdges {s(u, v)}).Reachable v w)

/-- The `η`-mass of the branch on the `v`-side of directed edge `(u, v)`. -/
noncomputable def branchMass (T : SimpleGraph V) (η : V → ℝ) (u v : V) : ℝ :=
  ∑ w ∈ branchSet T u v, η w

/-- The unique outgoing scalar Kirchhoff tree current from `u` toward `v` induced by
balanced leaf currents `x`. -/
noncomputable def treeCurrent (T : SimpleGraph V) (x : V → ℝ) (u v : V) : ℝ :=
  ∑ w ∈ branchSet T u v, x w

/-- The unique outgoing vector-valued Kirchhoff tree current from `u` toward `v` in `ℝ^d`
induced by balanced leaf forces `F`. -/
noncomputable def vecTreeCurrent {d : ℕ} (T : SimpleGraph V)
    (F : V → EuclideanSpace ℝ (Fin d)) (u v : V) : EuclideanSpace ℝ (Fin d) :=
  ∑ w ∈ branchSet T u v, F w

/-- The odd rational edge weight `f(m) = 1/m - 1/(1 - m)`. -/
noncomputable def oddWeight (m : ℝ) : ℝ :=
  1 / m - 1 / (1 - m)

/-- The vertex quadratic form `Q_i(x)`: zero at marked leaves, and
`∑_{j ∼ i} f(m_{ij}) x_{ij}^2` at interior vertices. -/
noncomputable def vertexQuadForm (T : SimpleGraph V) [DecidableRel T.Adj]
    (η x : V → ℝ) (i : V) : ℝ :=
  if T.degree i = 1 then 0
  else ∑ j ∈ T.neighborFinset i, oddWeight (branchMass T η i j) * (treeCurrent T x i j) ^ 2

/-- The `3 × 3` symmetric matrix `A_i = diag(f(m_0), f(m_1), f(m_2)) + f(m_3) 1 1^T`
at a degree-4 vertex `i` with neighbor enumeration `e : Fin 4 ≃ T.neighborFinset i`. -/
noncomputable def vertexMatrix (T : SimpleGraph V) [DecidableRel T.Adj]
    (η : V → ℝ) (i : V) (e : Fin 4 ≃ T.neighborFinset i) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun r : Fin 3 => oddWeight (branchMass T η i (e (Fin.castSucc r)))) +
    Matrix.of (fun _ _ => oddWeight (branchMass T η i (e 3)))

/-- The vector `T_i x ∈ ℝ^3` of the first three outgoing tree currents at a degree-4 vertex `i`. -/
noncomputable def vertexCurrentVec (T : SimpleGraph V) [DecidableRel T.Adj]
    (x : V → ℝ) (i : V) (e : Fin 4 ≃ T.neighborFinset i) : Fin 3 → ℝ :=
  fun r => treeCurrent T x i (e (Fin.castSucc r))

/-- The `3 × 3` Gram matrix of the first three outgoing vector currents at a degree-4 vertex `i`. -/
noncomputable def vertexGramMatrix {d : ℕ} (T : SimpleGraph V) [DecidableRel T.Adj]
    (F : V → EuclideanSpace ℝ (Fin d)) (i : V)
    (e : Fin 4 ≃ T.neighborFinset i) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun r s =>
    inner ℝ (vecTreeCurrent T F i (e (Fin.castSucc r)))
      (vecTreeCurrent T F i (e (Fin.castSucc s))))

/-- The simple 3-vector exterior norm `D_i = |w_{i1} ∧ w_{i2} ∧ w_{i3}|` at each vertex `i`:
`√(det G_i)` at degree-4 vertices and `0` at all vertices of degree `≠ 4`. -/
noncomputable def vertexExtNorm {d : ℕ} (T : SimpleGraph V) [DecidableRel T.Adj]
    (F : V → EuclideanSpace ℝ (Fin d))
    (e : ∀ i : V, T.degree i = 4 → (Fin 4 ≃ T.neighborFinset i)) (i : V) : ℝ :=
  if h : T.degree i = 4 then
    Real.sqrt (Matrix.det (vertexGramMatrix T F i (e i h)))
  else 0

/-- Total leaf force `R = ∑_{ℓ ∈ leaves T} ‖F ℓ‖`. -/
noncomputable def totalLeafForce {d : ℕ} (T : SimpleGraph V) [DecidableRel T.Adj]
    (F : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ℓ ∈ leaves T, ‖F ℓ‖

end TreeDefs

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
      8 * Real.pi < 18 * Real.sqrt 2) := by
  sorry

end MSS251

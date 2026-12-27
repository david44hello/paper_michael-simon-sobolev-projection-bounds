/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Definitions for the Degree-4 Tree Quadratic Certificate (Theorem 3.4)

Real-object definitions for Section 3.2 (Theorem 3.4, `ip:thm:tree-cert`):
finite degree-4 trees with marked leaves, branch masses, odd rational weight `f(m)`,
Kirchhoff tree currents, vertex quadratic forms `Q_i`, vertex matrices `A_i`,
and simple 3-vector exterior norms `D_i` via Gram determinants.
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

end MSS251

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# MSS251.Defs.ConicalChallengeDefs

All core real-object definitions shared verbatim with `RegistryChallenge.lean` (with identical
Mathlib imports): `Euc`, `omega`, `centeredGaussian`, `maxParallelSection`,
`IsFiniteConvexPartition`, `HasCuttingRankAtMost`, `BinaryCutTree`, `cooccurrenceGraph`, and
`TreeDecomposition`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Volume `ω_n = |B^n| = π^{n/2} / Γ(n/2 + 1)` of the unit Euclidean `n`-ball. -/
noncomputable def omega (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Centered isotropic Gaussian probability measure `γ_{d, σ}` on `ℝ^d` with covariance `σ² I_d`
(product of `d` independent `N(0, σ²)` marginals pushed forward to `Euc d`). -/
noncomputable def centeredGaussian (d : ℕ) (σ : ℝ) : Measure (Euc d) :=
  (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- For a compact set `C ⊂ ℝ^d` and an `n`-dimensional linear subspace `P ⊂ ℝ^d`,
the maximal parallel `n`-section volume `A_P(C) = sup_{b ∈ P⊥} μHE[n](C ∩ (b + P))`
(`graph_capacity.tex:10–12`, `caps_hinges.tex:185`). -/
noncomputable def maxParallelSection (n : ℕ) {d : ℕ}
    (P : Submodule ℝ (Euc d)) (C : Set (Euc d)) : ℝ :=
  sSup {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
    v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal}

/-- Finite convex partition of a set `K ⊂ ℝ^d` up to Lebesgue-null overlaps. -/
def IsFiniteConvexPartition {d : ℕ} (K : Set (Euc d)) {N : ℕ} (C : Fin N → Set (Euc d)) : Prop :=
  (∀ i, IsClosed (C i) ∧ Convex ℝ (C i) ∧ C i ⊆ K) ∧
  (⋃ i : Fin N, C i) = K ∧
  (∀ i j : Fin N, i ≠ j → volume (C i ∩ C j) = 0)

/-- `C` is cut out in `B^d` by finitely many half-spaces whose normals span dimension `≤ r`. -/
def HasCuttingRankAtMost {d : ℕ} (r : ℕ) (C : Set (Euc d)) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Euc d) (s : Fin m → ℝ),
    Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ r ∧
    C = Metric.closedBall (0 : Euc d) 1 ∩ {z : Euc d | ∀ a : Fin m, inner ℝ (u a) z ≤ s a}

/-- A genuine finite binary hyperplane-cut tree of `B^d` (`caps_hinges.tex:180–190`):
every internal node cuts its piece along `u · z = s` (`‖u‖ = 1`) into a left piece (`u · z ≤ s`,
sign `+1`) and a right piece (`u · z ≥ s`, sign `-1`). -/
inductive BinaryCutTree (d : ℕ) where
  | leaf : BinaryCutTree d
  | node (u : Euc d) (hu : ‖u‖ = 1) (s : ℝ)
      (left right : BinaryCutTree d) : BinaryCutTree d

/-- Internal node positions of a `BinaryCutTree` (inductive finite index type). -/
inductive BinaryCutTree.InternalNode {d : ℕ} : BinaryCutTree d → Type where
  | root {u hu s l r} : InternalNode (.node u hu s l r)
  | inLeft {u hu s l r} (k : InternalNode l) : InternalNode (.node u hu s l r)
  | inRight {u hu s l r} (k : InternalNode r) : InternalNode (.node u hu s l r)
deriving DecidableEq

/-- Leaf positions of a `BinaryCutTree` (inductive finite index type). -/
inductive BinaryCutTree.Leaf {d : ℕ} : BinaryCutTree d → Type where
  | here : Leaf .leaf
  | inLeft {u hu s l r} (i : Leaf l) : Leaf (.node u hu s l r)
  | inRight {u hu s l r} (i : Leaf r) : Leaf (.node u hu s l r)
deriving DecidableEq

/-- Pure-term `Fintype` instance on `T.InternalNode` (no tactic proofs). -/
@[instance_reducible]
noncomputable def BinaryCutTree.fintypeInternalNode {d : ℕ} :
    (T : BinaryCutTree d) → Fintype T.InternalNode
  | .leaf =>
    Fintype.ofEquiv Empty
      { toFun := Empty.elim
        invFun := fun k => nomatch k
        left_inv := fun e => Empty.elim e
        right_inv := fun k => nomatch k }
  | .node _ _ _ l r =>
    letI := l.fintypeInternalNode
    letI := r.fintypeInternalNode
    Fintype.ofEquiv (Unit ⊕ l.InternalNode ⊕ r.InternalNode)
      { toFun := fun
          | .inl () => .root
          | .inr (.inl k) => .inLeft k
          | .inr (.inr k) => .inRight k
        invFun := fun
          | .root => .inl ()
          | .inLeft k => .inr (.inl k)
          | .inRight k => .inr (.inr k)
        left_inv := fun
          | .inl () => rfl
          | .inr (.inl _) => rfl
          | .inr (.inr _) => rfl
        right_inv := fun
          | .root => rfl
          | .inLeft _ => rfl
          | .inRight _ => rfl }

/-- Pure-term `Fintype` instance on `T.Leaf` (no tactic proofs). -/
@[instance_reducible]
noncomputable def BinaryCutTree.fintypeLeaf {d : ℕ} :
    (T : BinaryCutTree d) → Fintype T.Leaf
  | .leaf =>
    Fintype.ofEquiv Unit
      { toFun := fun _ => .here
        invFun := fun _ => ()
        left_inv := fun () => rfl
        right_inv := fun | .here => rfl }
  | .node _ _ _ l r =>
    letI := l.fintypeLeaf
    letI := r.fintypeLeaf
    Fintype.ofEquiv (l.Leaf ⊕ r.Leaf)
      { toFun := fun
          | .inl i => .inLeft i
          | .inr i => .inRight i
        invFun := fun
          | .inLeft i => .inl i
          | .inRight i => .inr i
        left_inv := fun
          | .inl _ => rfl
          | .inr _ => rfl
        right_inv := fun
          | .inLeft _ => rfl
          | .inRight _ => rfl }

noncomputable instance BinaryCutTree.instFintypeInternalNode {d : ℕ} (T : BinaryCutTree d) :
    Fintype T.InternalNode :=
  T.fintypeInternalNode

noncomputable instance BinaryCutTree.instFintypeLeaf {d : ℕ} (T : BinaryCutTree d) :
    Fintype T.Leaf :=
  T.fintypeLeaf

/-- Unit normal `u_k` at internal node `k`. -/
def BinaryCutTree.normal {d : ℕ} : {T : BinaryCutTree d} → T.InternalNode → Euc d
  | .node u _ _ _ _, .root => u
  | .node _ _ _ _ _, .inLeft k => BinaryCutTree.normal k
  | .node _ _ _ _ _, .inRight k => BinaryCutTree.normal k

/-- Cut level `s_k` at internal node `k`. -/
def BinaryCutTree.level {d : ℕ} : {T : BinaryCutTree d} → T.InternalNode → ℝ
  | .node _ _ s _ _, .root => s
  | .node _ _ _ _ _, .inLeft k => BinaryCutTree.level k
  | .node _ _ _ _ _, .inRight k => BinaryCutTree.level k

/-- Ancestor relation: internal node `k` lies on the path from root to leaf `i`. -/
def BinaryCutTree.IsAnc {d : ℕ} : {T : BinaryCutTree d} → T.Leaf → T.InternalNode → Prop
  | .node _ _ _ _ _, .inLeft _, .root => True
  | .node _ _ _ _ _, .inRight _, .root => True
  | .node _ _ _ _ _, .inLeft i, .inLeft k => BinaryCutTree.IsAnc i k
  | .node _ _ _ _ _, .inRight i, .inRight k => BinaryCutTree.IsAnc i k
  | .node _ _ _ _ _, .inLeft _, .inRight _ => False
  | .node _ _ _ _ _, .inRight _, .inLeft _ => False

instance BinaryCutTree.decidableIsAnc {d : ℕ} :
    {T : BinaryCutTree d} → (i : T.Leaf) → (k : T.InternalNode) → Decidable (T.IsAnc i k)
  | .node _ _ _ _ _, .inLeft _, .root => isTrue trivial
  | .node _ _ _ _ _, .inRight _, .root => isTrue trivial
  | .node _ _ _ _ _, .inLeft i, .inLeft k => BinaryCutTree.decidableIsAnc i k
  | .node _ _ _ _ _, .inRight i, .inRight k => BinaryCutTree.decidableIsAnc i k
  | .node _ _ _ _ _, .inLeft _, .inRight _ => isFalse id
  | .node _ _ _ _ _, .inRight _, .inLeft _ => isFalse id

/-- Ancestor `Finset` of leaf `i`. -/
noncomputable def BinaryCutTree.anc {d : ℕ} (T : BinaryCutTree d) (i : T.Leaf) :
    Finset T.InternalNode :=
  Finset.univ.filter fun k => T.IsAnc i k

/-- Sign `ε_{ik} ∈ {+1, -1}` of leaf `i` at internal node `k` (`+1` in left subtree,
`-1` in right subtree; defaults to `+1` for non-ancestors). -/
def BinaryCutTree.sgn {d : ℕ} : {T : BinaryCutTree d} → T.Leaf → T.InternalNode → ℝ
  | .node _ _ _ _ _, .inLeft _, .root => 1
  | .node _ _ _ _ _, .inRight _, .root => -1
  | .node _ _ _ _ _, .inLeft i, .inLeft k => BinaryCutTree.sgn i k
  | .node _ _ _ _ _, .inRight i, .inRight k => BinaryCutTree.sgn i k
  | .node _ _ _ _ _, .inLeft _, .inRight _ => 1
  | .node _ _ _ _ _, .inRight _, .inLeft _ => 1

/-- Cell `K_i` of leaf `i` cut out of `B^d` by all its ancestors, or relaxed cell `K̂_i` cut out
by a subset `N_i ⊆ T.anc i` (`caps_hinges.tex:186–187`). -/
def BinaryCutTree.cellSubset {d : ℕ} (T : BinaryCutTree d) (i : T.Leaf)
    (N_i : Finset T.InternalNode) : Set (Euc d) :=
  Metric.closedBall (0 : Euc d) 1 ∩
    {z : Euc d | ∀ k ∈ N_i, T.sgn i k * (inner ℝ (T.normal k) z - T.level k) ≤ 0}

/-- Full leaf cell `K_i = T.cellSubset i (T.anc i)`. -/
noncomputable def BinaryCutTree.cell {d : ℕ} (T : BinaryCutTree d) (i : T.Leaf) : Set (Euc d) :=
  T.cellSubset i (T.anc i)

/-- Leaf cell `K'_i` cut out of `B^{d'}` using alternative normals `u' : T.InternalNode → Euc d'`
with the same ancestor sets, signs, and levels (`caps_hinges.tex:199–201`). -/
noncomputable def BinaryCutTree.relabeledCell {d d' : ℕ} (T : BinaryCutTree d)
    (u' : T.InternalNode → Euc d') (i : T.Leaf) : Set (Euc d') :=
  Metric.closedBall (0 : Euc d') 1 ∩
    {z : Euc d' | ∀ k ∈ T.anc i, T.sgn i k * (inner ℝ (u' k) z - T.level k) ≤ 0}

/-- Co-occurrence graph `Γ` on `T.InternalNode` (`caps_hinges.tex:206–207`):
distinct internal nodes `k ≠ l` are adjacent iff some leaf `i` has both `k, l ∈ N i`. -/
def cooccurrenceGraph {d : ℕ} (T : BinaryCutTree d)
    (N : T.Leaf → Finset T.InternalNode) : SimpleGraph T.InternalNode where
  Adj k l := k ≠ l ∧ ∃ i : T.Leaf, k ∈ N i ∧ l ∈ N i
  symm := ⟨fun _ _ ⟨hne, i, hk, hl⟩ => ⟨hne.symm, i, hl, hk⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Tree decomposition of a simple graph `Γ` on a finite vertex set `V`
(`caps_hinges.tex:206–210`): a finite tree `G_tree` on `Fin B` with bags `bag : Fin B → Finset V`
covering every vertex and every edge, with connected occurrence subgraphs. -/
structure TreeDecomposition {V : Type*} (Γ : SimpleGraph V) where
  B : ℕ
  hB : 0 < B
  G_tree : SimpleGraph (Fin B)
  h_tree : G_tree.IsTree
  bag : Fin B → Finset V
  cover_vert : ∀ v : V, ∃ t : Fin B, v ∈ bag t
  cover_edge : ∀ u v : V, Γ.Adj u v → ∃ t : Fin B, u ∈ bag t ∧ v ∈ bag t
  connected_occ : ∀ v : V, ∀ t₁ t₂ : Fin B, v ∈ bag t₁ → v ∈ bag t₂ →
    ∃ p : G_tree.Walk t₁ t₂, ∀ t ∈ p.support, v ∈ bag t

end MSS251

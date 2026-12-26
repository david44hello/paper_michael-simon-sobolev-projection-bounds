/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# MSS251.Defs.ConvexPartitions

Real-object definitions for parallel `n`-sections `A_P(C)`, projection volumes `|Π_P(C)|`,
finite convex partitions, cutting rank, inductive binary hyperplane-cut trees (`BinaryCutTree`,
fixing `251_fresh/B_gemini.md` Defect #7), tree decompositions, and centered Gaussian measures
on Euclidean spaces (`proj_lift.tex:380–425`, `caps_hinges.tex:180–215`, `graph_capacity.tex:10–27`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251

/-- Centered isotropic Gaussian probability measure `γ_{d, σ}` on `ℝ^d` with covariance `σ² I_d`
(product of `d` independent `N(0, σ²)` marginals pushed forward to `Euc d`). -/
noncomputable def centeredGaussian (d : ℕ) (σ : ℝ) : Measure (Euc d) :=
  (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- Maximal parallel `n`-section volume `A_P(C) = sup_{b ∈ P⊥} μHE[n](C ∩ (b + P))`
(`graph_capacity.tex:10–12`, `caps_hinges.tex:185`). -/
noncomputable def maxParallelSection (n : ℕ) {d : ℕ}
    (P : Submodule ℝ (Euc d)) (C : Set (Euc d)) : ℝ :=
  sSup {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
    v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal}

/-- Orthogonal projection `n`-volume `|Π_P(C)| = μHE[n](Π_P(C))` (`graph_capacity.tex:978`). -/
noncomputable def projVolume (n : ℕ) {d : ℕ}
    (P : Submodule ℝ (Euc d)) (C : Set (Euc d)) : ℝ :=
  haveI : P.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace P
  (μHE[n] ((fun x : Euc d => ((P.orthogonalProjectionOnto x : P) : Euc d)) '' C)).toReal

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

/-! ### Inductive Binary Hyperplane-Cut Tree (fixes `B_gemini.md` Defect #7) -/

/-- A genuine finite binary hyperplane-cut tree of `B^d` (`caps_hinges.tex:180–190`):
every internal node cuts its piece along `u · z = s` (`‖u‖ = 1`) into a left piece (`u · z ≤ s`,
sign `+1`) and a right piece (`u · z ≥ s`, sign `-1`). -/
inductive BinaryCutTree (d : ℕ) where
  | leaf : BinaryCutTree d
  | node (u : Euc d) (hu : ‖u‖ = 1) (s : ℝ)
      (left right : BinaryCutTree d) : BinaryCutTree d

/-- Number of internal cut nodes of a `BinaryCutTree`. -/
def BinaryCutTree.numNodes {d : ℕ} : BinaryCutTree d → ℕ
  | .leaf => 0
  | .node _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Number of leaves of a `BinaryCutTree`. -/
def BinaryCutTree.numLeaves {d : ℕ} : BinaryCutTree d → ℕ
  | .leaf => 1
  | .node _ _ _ l r => l.numLeaves + r.numLeaves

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

/-- Equivalence between `T.InternalNode` and `Fin T.numNodes`. -/
def BinaryCutTree.internalNodeEquiv {d : ℕ} : (T : BinaryCutTree d) → T.InternalNode ≃ Fin T.numNodes
  | .leaf =>
    { toFun := fun k => nomatch k
      invFun := fun i => Fin.elim0 i
      left_inv := fun k => nomatch k
      right_inv := fun i => Fin.elim0 i }
  | .node _ _ _ l r =>
    let el := l.internalNodeEquiv
    let er := r.internalNodeEquiv
    { toFun := fun
        | .root => ⟨0, by simp [numNodes]⟩
        | .inLeft k => ⟨1 + (el k).val, by have := (el k).isLt; simp [numNodes]; omega⟩
        | .inRight k => ⟨1 + l.numNodes + (er k).val, by have := (er k).isLt; simp [numNodes]⟩
      invFun := fun i =>
        if h0 : i.val = 0 then .root
        else if h1 : i.val < 1 + l.numNodes then .inLeft (el.symm ⟨i.val - 1, by omega⟩)
        else .inRight (er.symm ⟨i.val - (1 + l.numNodes), by have := i.isLt; simp only [numNodes] at this; omega⟩)
      left_inv := fun k => by
        cases k with
        | root => simp
        | inLeft k =>
          have hk : (el k).val < l.numNodes := (el k).isLt
          simp [hk]
        | inRight k =>
          have hne : ¬ (1 + l.numNodes + (er k).val = 0) := by omega
          have hlt : ¬ (1 + l.numNodes + (er k).val < 1 + l.numNodes) := by omega
          simp [hlt]
      right_inv := fun i => by
        dsimp only
        by_cases h0 : i.val = 0
        · apply Fin.ext; simp [h0]
        · by_cases h1 : i.val < 1 + l.numNodes
          · apply Fin.ext; simp [h0, h1]; omega
          · apply Fin.ext; simp [h0, h1]; omega }

/-- Equivalence between `T.Leaf` and `Fin T.numLeaves`. -/
def BinaryCutTree.leafEquiv {d : ℕ} : (T : BinaryCutTree d) → T.Leaf ≃ Fin T.numLeaves
  | .leaf =>
    { toFun := fun _ => ⟨0, by simp [numLeaves]⟩
      invFun := fun _ => .here
      left_inv := fun i => by cases i; rfl
      right_inv := fun i => by
        dsimp only
        apply Fin.ext
        have hi : i.val < 1 := i.isLt
        dsimp only
        omega }
  | .node _ _ _ l r =>
    let el := l.leafEquiv
    let er := r.leafEquiv
    { toFun := fun
        | .inLeft i => ⟨(el i).val, by have := (el i).isLt; simp [numLeaves]; omega⟩
        | .inRight i => ⟨l.numLeaves + (er i).val, by have := (er i).isLt; simp [numLeaves]⟩
      invFun := fun i =>
        if h : i.val < l.numLeaves then .inLeft (el.symm ⟨i.val, h⟩)
        else .inRight (er.symm ⟨i.val - l.numLeaves, by have := i.isLt; simp only [numLeaves] at this; omega⟩)
      left_inv := fun i => by
        cases i with
        | inLeft i =>
          have hi : (el i).val < l.numLeaves := (el i).isLt
          simp [hi]
        | inRight i =>
          have hlt : ¬ (l.numLeaves + (er i).val < l.numLeaves) := by omega
          simp [hlt]
      right_inv := fun i => by
        dsimp only
        by_cases h : i.val < l.numLeaves
        · apply Fin.ext; simp [h]
        · apply Fin.ext; simp [h]; omega }

noncomputable instance {d : ℕ} (T : BinaryCutTree d) : Fintype T.InternalNode :=
  Fintype.ofEquiv (Fin T.numNodes) T.internalNodeEquiv.symm

noncomputable instance {d : ℕ} (T : BinaryCutTree d) : Fintype T.Leaf :=
  Fintype.ofEquiv (Fin T.numLeaves) T.leafEquiv.symm

/-- Unit normal `u_k` at internal node `k`. -/
def BinaryCutTree.normal {d : ℕ} : {T : BinaryCutTree d} → T.InternalNode → Euc d
  | .node u _ _ _ _, .root => u
  | .node _ _ _ _ _, .inLeft k => BinaryCutTree.normal k
  | .node _ _ _ _ _, .inRight k => BinaryCutTree.normal k

lemma BinaryCutTree.norm_normal {d : ℕ} : {T : BinaryCutTree d} → (k : T.InternalNode) →
    ‖T.normal k‖ = 1
  | .node _ hu _ _ _, .root => hu
  | .node _ _ _ _ _, .inLeft k => BinaryCutTree.norm_normal k
  | .node _ _ _ _ _, .inRight k => BinaryCutTree.norm_normal k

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

/-- Re-label the unit normals of a binary cut tree in a possibly different ambient dimension `d'`,
keeping the exact same tree topology, levels `s_k`, and signs `ε_{ik}` (`caps_hinges.tex:199–201`). -/
def BinaryCutTree.relabel {d d' : ℕ} : (T : BinaryCutTree d) →
    (u' : T.InternalNode → Euc d') → (∀ k, ‖u' k‖ = 1) → BinaryCutTree d'
  | .leaf, _, _ => .leaf
  | .node _ _ s l r, u', hu' =>
    .node (u' .root) (hu' .root) s
      (l.relabel (fun k => u' (.inLeft k)) (fun k => hu' (.inLeft k)))
      (r.relabel (fun k => u' (.inRight k)) (fun k => hu' (.inRight k)))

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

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

Auxiliary helpers for projection volumes `|Π_P(C)|` and `Fin`-indexed equivalences / relabeling
on `BinaryCutTree`. The core challenge definitions (`HasCuttingRankAtMost`, `BinaryCutTree`,
`cooccurrenceGraph`, `TreeDecomposition`) live in `MSS251.Defs.ConicalChallengeDefs` and match
`RegistryChallenge.lean` verbatim.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251

/-- Orthogonal projection `n`-volume `|Π_P(C)| = μHE[n](Π_P(C))` (`graph_capacity.tex:978`). -/
noncomputable def projVolume (n : ℕ) {d : ℕ}
    (P : Submodule ℝ (Euc d)) (C : Set (Euc d)) : ℝ :=
  haveI : P.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace P
  (μHE[n] ((fun x : Euc d => ((P.orthogonalProjectionOnto x : P) : Euc d)) '' C)).toReal

/-- Number of internal cut nodes of a `BinaryCutTree`. -/
def BinaryCutTree.numNodes {d : ℕ} : BinaryCutTree d → ℕ
  | .leaf => 0
  | .node _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Number of leaves of a `BinaryCutTree`. -/
def BinaryCutTree.numLeaves {d : ℕ} : BinaryCutTree d → ℕ
  | .leaf => 1
  | .node _ _ _ l r => l.numLeaves + r.numLeaves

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

lemma BinaryCutTree.norm_normal {d : ℕ} : {T : BinaryCutTree d} → (k : T.InternalNode) →
    ‖T.normal k‖ = 1
  | .node _ hu _ _ _, .root => hu
  | .node _ _ _ _ _, .inLeft k => BinaryCutTree.norm_normal k
  | .node _ _ _ _ _, .inRight k => BinaryCutTree.norm_normal k

/-- Re-label the unit normals of a binary cut tree in a possibly different ambient dimension `d'`,
keeping the exact same tree topology, levels `s_k`, and signs `ε_{ik}` (`caps_hinges.tex:199–201`). -/
def BinaryCutTree.relabel {d d' : ℕ} : (T : BinaryCutTree d) →
    (u' : T.InternalNode → Euc d') → (∀ k, ‖u' k‖ = 1) → BinaryCutTree d'
  | .leaf, _, _ => .leaf
  | .node _ _ s l r, u', hu' =>
    .node (u' .root) (hu' .root) s
      (l.relabel (fun k => u' (.inLeft k)) (fun k => hu' (.inLeft k)))
      (r.relabel (fun k => u' (.inRight k)) (fun k => hu' (.inRight k)))

end MSS251

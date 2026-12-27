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
# Comparator Challenge — Gaussian Central-Slice Theorem (Theorem 3.6), Codimension-≤4 Inverse
Radial Profiles & FCP (Section 9.1), All-Codimension Origin-Centered Conical FCP (Corollary 3.7
and Countable Overlapping Covers), Low-Rank Wall-Span FCP (Remark 3.8(a)), Cutting-Rank-`≤ n + 4`
FCP (Theorem 9.1), and Unconditional Binary-Cut Hinge Realization (Theorem 8.7)

Self-contained challenge file importing Mathlib only. All definitions below match
`MSS251/Defs/ConicalChallengeDefs.lean` verbatim, and all
eight theorem statements match `MSS251/Paper/Statements.lean` verbatim.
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

/-- **Theorem 3.6 (`ip:thm:gaussian-slice`, `proj_lift.tex:384–416`)**:
Let `C ⊂ ℝ^d` be a closed convex set, let `P ⊂ ℝ^d` be an `n`-dimensional linear subspace with
`n ≥ 1` and `m = d - n ≥ 5`, and set `ℓ = m - 4`. Then for every `σ > 0` there exists an
`ℓ`-plane `W ⊆ Pᗮ` such that `γ_{n + 4, σ}(C ∩ Wᗮ) ≥ γ_{d, σ}(C)`. -/
theorem thm_3_6_gaussian_slice
    {d n : ℕ} (hn : 1 ≤ n) (hm : n + 5 ≤ d)
    {C : Set (Euc d)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ W : Submodule ℝ (Euc d), W ≤ Pᗮ ∧ Module.finrank ℝ W = d - n - 4 ∧
      ∀ (e : Euc (n + 4) ≃ₗᵢ[ℝ] Wᗮ),
        centeredGaussian d σ C ≤ centeredGaussian (n + 4) σ {x : Euc (n + 4) | (e x : Euc d) ∈ C} := by
  sorry

/-- **Inverse Radial Profile Inequality (`graph_capacity.tex:29–68`, eq. `gc:eq:profiles`, `m = 4`)**:
For every `n ≥ 1`, every closed convex set `C ⊆ B^{n+4}`, every `n`-plane `P`, and every
`t, h` with `0 < h`, `0 ≤ t - h`, `t + h ≤ 1`:
`V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²`. -/
theorem volume_second_diff_le_codim4
    {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Euc (n + 4))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_ball : C ⊆ Metric.closedBall (0 : Euc (n + 4)) 1)
    {P : Submodule ℝ (Euc (n + 4))} (hP : Module.finrank ℝ P = n)
    {t h : ℝ} (hh : 0 < h) (ht_lo : 0 ≤ t - h) (ht_hi : t + h ≤ 1) :
    (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t + h)))).toReal -
    2 * (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt t))).toReal +
    (volume (C ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t - h)))).toReal ≤
      Real.pi ^ 2 * maxParallelSection n P C * h ^ 2 := by
  sorry

/-- **Codimension-`≤ 4` Finite Convex-Partition Theorem (`graph_capacity.tex:14–68`,
codimension `m ≤ 4` core of Theorem 9.1 `gc:thm:profiles`)**:
For every `n ≥ 1`, every `d` with `n ≤ d ≤ n + 4`, every finite convex partition `{C_i}` of `B^d`,
and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem fcp_codim_le4 {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hd : d ≤ n + 4)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  sorry

/-- **Corollary 3.7 (`ip:cor:conical-fcp`, `proj_lift.tex:418–432`)**:
Origin-centered conical Finite Convex-Partition inequality in all dimensions `n ≥ 1` and all
codimensions `m = d - n ≥ 0`:
for every finite conical convex partition `{K_i ∩ B^d}_{i=1}^M` of `B^d` (with closed convex cones
`K_i ⊂ ℝ^d` having apex `0`) and arbitrary `n`-planes `P_i`,
`∑_{i=1}^M A_{P_i}(K_i ∩ B^d) ≥ ω_n`. -/
theorem cor_3_7_conical_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {K : Fin M → Set (Euc d)}
    (hK_closed : ∀ i, IsClosed (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hK_cone : ∀ i, ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ K i → c • z ∈ K i)
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1)
      (fun i => K i ∩ Metric.closedBall (0 : Euc d) 1))
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) := by
  sorry

/-- **Countable Overlapping Origin-Centered Conical Cover (`graph_capacity.tex:25–26`)**:
For every `n ≥ 1` and `d ≥ n`, any countable family `{K_i}_{i : ℕ}` of closed convex cones with
apex `0` covering `B^d` (allowing arbitrary overlaps), and arbitrary `n`-planes `P_i`,
`ω_n ≤ ∑' i, A_{P_i}(K_i ∩ B^d)` in `ℝ≥0∞`. -/
theorem cor_3_7_conical_cover_countable {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {K : ℕ → Set (Euc d)}
    (hK_closed : ∀ i, IsClosed (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hK_cone : ∀ i, ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ K i → c • z ∈ K i)
    (hcov : Metric.closedBall (0 : Euc d) 1 ⊆ ⋃ i : ℕ, K i)
    (P : ℕ → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    ENNReal.ofReal (omega n) ≤
      ∑' i : ℕ, ENNReal.ofReal (maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1)) := by
  sorry

/-- **Remark 3.8(a) (`ip:rem:wall-span-tube`, `proj_lift.tex:436–440`)**:
Low-rank wall-normal span Finite Convex-Partition inequality in all dimensions `n ≥ 1` and all
codimensions `m = d - n ≥ 0`:
if a finite convex partition `{C_i}` of `B^d` is cylindrical orthogonal to a subspace `U` with
`dim U ≤ 4` (which holds when every cell is cut out inside `B^d` by half-spaces with normals in
`U`), then for arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem rem_3_8a_low_rank_wall_span_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (U : Submodule ℝ (Euc d)) (hU_dim : Module.finrank ℝ U ≤ 4)
    (hU_cyl : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc d) 1, ∀ y ∈ Uᗮ,
      z + y ∈ Metric.closedBall (0 : Euc d) 1 → (z ∈ C i ↔ z + y ∈ C i))
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  sorry

/-- **Theorem 9.1 (Cutting-Rank `≤ n + 4` Finite Convex-Partition Inequality, `gc:thm:profiles`,
`graph_capacity.tex:14–120`)**:
For every `1 ≤ n ≤ d`, every finite convex partition `{C_i}` of `B^d` whose full-dimensional cells
each have cutting rank `≤ n + 4` (with individual `(n+4)`-dimensional cutting subspaces allowed to
vary arbitrarily by cell), and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem thm_9_1_cutting_rank_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n)
    (hcut : ∀ i, (interior (C i)).Nonempty → HasCuttingRankAtMost (n + 4) (C i)) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  sorry

/-- **Theorem 8.7 (`ch:thm:hinge-realization`, `caps_hinges.tex:196–215`)**:
Unconditional binary-cut independent wall rotation and tree-decomposition Gram realization in
`ℝ^{n+4}`: for every `2 ≤ n ≤ d`, every binary hyperplane-cut tree `T` of `B^d`, arbitrary
`n`-planes `P_i`, and ancestor subsets `N_i ⊆ T.anc i`:
(1) any unit-normal relabeling `u'` in any `ℝ^{d'}` preserving intra-`N_i` inner products with
    cutting rank `≤ n + 4` on full-dimensional relabeled cells implies both
    `ω_n ≤ ∑_i A_{P_i}(K̂_i)` and the drop-defect bound
    `ω_n - ∑_i (A_{P_i}(K̂_i) - A_{P_i}(K_i)) ≤ ∑_i A_{P_i}(K_i)`;
(2) any tree decomposition of the co-occurrence graph `Γ(T, N)` whose bags each have normal span
    dimension `≤ n + 4` yields a unit-normal realization `u'` in `ℝ^{n+4}` preserving intra-`N_i`
    inner products and unconditionally implies `ω_n ≤ ∑_i A_{P_i}(K̂_i)`. -/
theorem thm_8_7_hinge_realization
    {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d)
    (T : BinaryCutTree d)
    (P : T.Leaf → Submodule ℝ (Euc d))
    (hP_dim : ∀ i, Module.finrank ℝ (P i) = n)
    (N : T.Leaf → Finset T.InternalNode)
    (hN_sub : ∀ i, N i ⊆ T.anc i) :
    ((∃ (d' : ℕ) (u' : T.InternalNode → Euc d'),
        (∀ k, ‖u' k‖ = 1) ∧
        (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
          inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l)) ∧
        (∀ i : T.Leaf,
          (interior (T.relabeledCell u' i)).Nonempty →
          HasCuttingRankAtMost (n + 4) (T.relabeledCell u' i))) →
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i)) ∧
      omega n - ∑ i : T.Leaf,
          (maxParallelSection n (P i) (T.cellSubset i (N i)) -
            maxParallelSection n (P i) (T.cell i)) ≤
        ∑ i : T.Leaf, maxParallelSection n (P i) (T.cell i)) ∧
    ((∃ td : TreeDecomposition (cooccurrenceGraph T N),
        ∀ t : Fin td.B,
          Module.finrank ℝ
            (Submodule.span ℝ ((fun k => T.normal k) '' (td.bag t : Set T.InternalNode))) ≤
            n + 4) →
      (∃ u' : T.InternalNode → Euc (n + 4),
        (∀ k, ‖u' k‖ = 1) ∧
        (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
          inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l))) ∧
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i))) := by
  sorry

end MSS251

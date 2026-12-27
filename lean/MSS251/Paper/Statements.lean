-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Defs.Basic
public import MSS251.Defs.ConvexPartitions
public import MSS251.Defs.TreeCert
import MSS251.Proofs.ConicalFCP
import MSS251.Proofs.CuttingRankFCP
import MSS251.Proofs.GaussianSlice
import MSS251.Proofs.InverseProfiles
import MSS251.Proofs.TreeCert

@[expose] public section

/-!
# Main Statements — `MSS251`

Top-level paper theorem declarations in namespace `MSS251`, matching `RegistryChallenge.lean`
verbatim for the eight compared convex-geometry theorems (Theorem 3.6, Inverse Radial Profile
eq. `gc:eq:profiles`, Codimension-`≤ 4` FCP, Corollary 3.7, Countable Overlapping Origin-Centered
Conical Cover, Remark 3.8(a), Cutting-Rank-`≤ n + 4` Theorem 9.1, and Unconditional Theorem 8.7),
together with the v1 library declaration `thm_3_4_tree_cert`.
-/

namespace MSS251

open scoped BigOperators MeasureTheory
open MeasureTheory Set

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
        centeredGaussian d σ C ≤ centeredGaussian (n + 4) σ {x : Euc (n + 4) | (e x : Euc d) ∈ C} :=
  MSS251.GaussianSlice.thm_3_6_gaussian_slice hn hm hC_closed hC_conv hP hσ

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
      Real.pi ^ 2 * maxParallelSection n P C * h ^ 2 :=
  MSS251.InverseProfiles.volume_second_diff_le_codim4 hn hC_closed hC_conv hC_ball hP hh ht_lo ht_hi

/-- **Codimension-`≤ 4` Finite Convex-Partition Theorem (`graph_capacity.tex:14–68`,
codimension `m ≤ 4` core of Theorem 9.1 `gc:thm:profiles`)**:
For every `n ≥ 1`, every `d` with `n ≤ d ≤ n + 4`, every finite convex partition `{C_i}` of `B^d`,
and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem fcp_codim_le4 {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hd : d ≤ n + 4)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) :=
  MSS251.ConicalFCP.fcp_codim_le4 hn hnd hd hpart P hP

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
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) :=
  MSS251.ConicalFCP.cor_3_7_conical_fcp hn hnd hK_closed hK_conv hK_cone hpart P hP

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
      ∑' i : ℕ, ENNReal.ofReal (maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1)) :=
  MSS251.ConicalFCP.cor_3_7_conical_cover_countable hn hnd hK_closed hK_conv hK_cone hcov P hP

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
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) :=
  MSS251.ConicalFCP.rem_3_8a_low_rank_wall_span_fcp hn hnd hpart U hU_dim hU_cyl P hP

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
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) :=
  MSS251.CuttingRankFCP.thm_9_1_cutting_rank_fcp hn hnd hpart P hP hcut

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
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i))) :=
  MSS251.CuttingRankFCP.thm_8_7_hinge_realization hn hd T P hP_dim N hN_sub

/-- Theorem 3.4 (`ip:thm:tree-cert`, `proj_lift.tex:276–297`, retained in the library;
not listed in `v2` `comparator.json`):
Explicit `n = 3` degree-4 tree certificate for scalar quadratic duality and strict 3-ball bound. -/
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

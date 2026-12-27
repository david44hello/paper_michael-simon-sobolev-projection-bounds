/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic
public import MSS251.Defs.ConvexPartitions
public import MSS251.Defs.TreeCert
import MSS251.Proofs.ConicalFCP
import MSS251.Proofs.GaussianSlice
import MSS251.Proofs.InverseProfiles
import MSS251.Proofs.TreeCert

@[expose] public section

/-!
# Main Statements — `MSS251`

Top-level paper theorem declarations in namespace `MSS251`, matching `RegistryChallenge.lean`
verbatim for the six compared convex-geometry theorems (Theorem 3.6, Inverse Radial Profile
eq. `gc:eq:profiles`, Codimension-`≤ 4` FCP, Corollary 3.7, Countable Overlapping Origin-Centered
Conical Cover, and Remark 3.8(a)), together with the v1 library declaration `thm_3_4_tree_cert`.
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

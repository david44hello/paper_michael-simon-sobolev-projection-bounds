/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Proofs.GaussianSlice
public import MSS251.Proofs.InverseProfiles
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# MSS251.Proofs.ConicalFCP

Unconditional proofs of:
1. **`fcp_codim4` & `fcp_codim_le4`** (`graph_capacity.tex:29–68`, codimension `m ≤ 4` core of
   Theorem 9.1 `gc:thm:profiles`): for every `n ≥ 1`, `n ≤ d ≤ n + 4`, every finite convex
   partition `{C_i}` of `B^d`, and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`.
2. **`cor_3_7_conical_fcp`** (**Corollary 3.7**, `ip:cor:conical-fcp`, `proj_lift.tex:418–432`):
   origin-centered conical Finite Convex-Partition inequality `∑_i A_{P_i}(K_i ∩ B^d) ≥ ω_n` in
   **ALL dimensions `n ≥ 1` and ALL codimensions `m ≥ 0`**, combining Theorem 3.6
   (`MSS251.GaussianSlice.thm_3_6_gaussian_slice`) with the codimension-4 inverse radial profile
   estimate (`MSS251.InverseProfiles.volume_second_diff_le_codim4`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.GaussianSlice MSS251.InverseProfiles

namespace MSS251.ConicalFCP

/-! ### Part 0: Reusable Parallel-Section Upper Bound Helper -/

private lemma muHE_section_le_omega {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1)
    {b : Euc d} (hb : b ∈ Pᗮ) :
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) ≤ ENNReal.ofReal (omega n) := by
  let eP : Euc n ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr.symm
  let f : Euc n → Euc d := fun x => b + (eP x : Euc d)
  have hf : Isometry f := Isometry.of_dist_eq fun x₁ x₂ => by
    dsimp only [f]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub, ← map_sub]
    exact eP.norm_map (x₁ - x₂)
  have hsub : C ∩ ((fun x => b + x) '' (P : Set (Euc d))) ⊆
      f '' Metric.closedBall (0 : Euc n) 1 := by
    rintro z ⟨hzC, x, hxP, rfl⟩
    have hzn : ‖b + x‖ ≤ 1 := by
      have := hC hzC; simpa [Metric.mem_closedBall, dist_zero_right] using this
    have horth : inner ℝ x b = 0 := (Submodule.mem_orthogonal P _).mp hb _ hxP
    have horth' : inner ℝ b x = 0 := by rw [real_inner_comm, horth]
    have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        add_comm b x, inner_add_left, inner_add_right, inner_add_right, horth, horth',
        add_zero, zero_add]
    have hxn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg (b + x), sq_nonneg ‖b‖]
    refine ⟨eP.symm ⟨x, hxP⟩, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, eP.symm.norm_map]; exact hxn
    · simp [f]
  have hmu_eq : (μHE[n] : Measure (Euc n)) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc n)
    rwa [finrank_euclideanSpace_fin] at h
  calc
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))
      ≤ μHE[n] (f '' Metric.closedBall (0 : Euc n) 1) := measure_mono hsub
    _ = μHE[n] (Metric.closedBall (0 : Euc n) 1) := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
      rw [hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
    _ = ENNReal.ofReal (omega n) := by
      rw [hmu_eq, volume_closedBall_euc n zero_le_one, one_pow, mul_one]

private lemma bddAbove_maxParallelSection_of_subset {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1) :
    BddAbove {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal} := by
  refine ⟨omega n, ?_⟩
  rintro w ⟨b, hb, rfl⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (muHE_section_le_omega P hP hC hb)
  rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto

private lemma maxParallelSection_nonneg_of_subset {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1) :
    0 ≤ maxParallelSection n P C := by
  unfold maxParallelSection
  exact le_trans ENNReal.toReal_nonneg
    (le_csSup (bddAbove_maxParallelSection_of_subset P hP hC) ⟨0, Submodule.zero_mem _, rfl⟩)

/-! ### Part 1: Second-Difference Limit of `t ↦ t^α` -/

private lemma rpow_second_diff_bound {α t M : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ t → t + h ≤ 1 →
      (t + h) ^ α - 2 * t ^ α + (t - h) ^ α ≤ M * h ^ 2) :
    α * (α - 1) * t ^ (α - 2) ≤ M := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt (fun ξ : ℝ => α * (α - 1) * ξ ^ (α - 2)) t := by
    refine ContinuousAt.mul continuousAt_const ?_
    exact Real.continuousAt_rpow_const t (α - 2) (Or.inl (ne_of_gt ht))
  have hmem : {ξ : ℝ | M < α * (α - 1) * ξ ^ (α - 2)} ∈ nhds t :=
    hcont.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem
  let h : ℝ := min (min (δ / 2) (t / 2)) ((1 - t) / 2)
  have hh_pos : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hh_lt_t : h < t := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hh_le_1 : t + h ≤ 1 := by
    have : h ≤ (1 - t) / 2 := min_le_right _ _
    linarith
  let φ : ℝ → ℝ := fun u => (t + u) ^ α + (t - u) ^ α - 2 * t ^ α
  let φ' : ℝ → ℝ := fun u => α * (t + u) ^ (α - 1) - α * (t - u) ^ (α - 1)
  have hφ_deriv : ∀ u ∈ Icc (0 : ℝ) h, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu_pos1 : 0 < t + u := by linarith [hu.1]
    have hu_pos2 : 0 < t - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => (t + x) ^ α) (α * (t + u) ^ (α - 1)) u := by
      have ha := Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt hu_pos1))
      have hb : HasDerivAt (fun x : ℝ => t + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add t
      have hc := ha.comp u hb
      have hfun : (fun x : ℝ => (t + x) ^ α) = (fun y : ℝ => y ^ α) ∘ fun x => t + x := rfl
      rw [hfun]; convert hc using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ => (t - x) ^ α) (-(α * (t - u) ^ (α - 1))) u := by
      have ha := Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt hu_pos2))
      have hb : HasDerivAt (fun x : ℝ => t - x) (-1) u := by
        have h1 := (hasDerivAt_const u t).sub (hasDerivAt_id u)
        have hfun : (fun x : ℝ => t - x) = (fun _ => t) - id := rfl
        rw [hfun]; convert h1 using 1; norm_num
      have hc := ha.comp u hb
      have hfun : (fun x : ℝ => (t - x) ^ α) = (fun y : ℝ => y ^ α) ∘ fun x => t - x := rfl
      rw [hfun]; convert hc using 1; ring
    have hsum := (hd1.add hd2).sub_const (2 * t ^ α)
    have hfun : φ = fun x => ((t + x) ^ α + (t - x) ^ α) - 2 * t ^ α := rfl
    rw [hfun]; convert hsum using 1
  have hψ_deriv : ∀ u ∈ Icc (0 : ℝ) h, HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := fun u _ => by
    simpa using hasDerivAt_pow 2 u
  have hφ_cont : ContinuousOn φ (Icc 0 h) := fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn (fun x : ℝ => x ^ 2) (Icc 0 h) := continuousOn_pow 2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hh_pos
    hφ_cont (fun u hu => hφ_deriv u (Ioo_subset_Icc_self hu))
    (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x)
    hψ_cont (fun u hu => hψ_deriv u (Ioo_subset_Icc_self hu))
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  rw [hφ0, sub_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hc_eq
  let g' : ℝ → ℝ := fun ξ => α * ξ ^ (α - 1)
  let g'' : ℝ → ℝ := fun ξ => α * (α - 1) * ξ ^ (α - 2)
  have hg'_deriv : ∀ ξ ∈ Icc (t - c) (t + c), HasDerivAt g' (g'' ξ) ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := by linarith [hξ.1, hc_mem.2]
    have hd := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (ne_of_gt hξ_pos))).const_mul α
    convert hd using 1
    dsimp only [g'']
    have hsub : α - 1 - 1 = α - 2 := by ring
    rw [hsub]; ring
  have hg'_cont : ContinuousOn g' (Icc (t - c) (t + c)) :=
    fun ξ hξ => (hg'_deriv ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g' g''
    (show t - c < t + c by linarith [hc_mem.1]) hg'_cont
    (fun ξ hξ => hg'_deriv ξ (Ioo_subset_Icc_self hξ))
  have hξ_ball : ξ ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hξ_mem.1, hξ_mem.2, hc_mem.2]
  have hξ_gt : M < g'' ξ := hδ_ball hξ_ball
  have hdenom : t + c - (t - c) = 2 * c := by ring
  rw [hdenom] at hξ_eq
  have hφ_eq : φ h = h ^ 2 * g'' ξ := by
    have hc_ne : 2 * c ≠ 0 := by linarith [hc_mem.1]
    have h1 : φ' c = g' (t + c) - g' (t - c) := rfl
    have h2 : φ' c = (2 * c) * g'' ξ := by rw [h1, hξ_eq, mul_div_cancel₀ _ hc_ne]
    have h3 : (2 * c) * φ h = h ^ 2 * φ' c := by linarith
    have h4 : (2 * c) * φ h = (2 * c) * (h ^ 2 * g'' ξ) := by rw [h3, h2]; ring
    exact mul_left_cancel₀ hc_ne h4
  have hbd := hbound h hh_pos (le_of_lt hh_lt_t) hh_le_1
  have hφ_h : φ h = (t + h) ^ α - 2 * t ^ α + (t - h) ^ α := by dsimp only [φ]; ring
  have hpos_h2 : 0 < h ^ 2 := pow_pos hh_pos 2
  nlinarith

private lemma measure_biUnion_ae_finset {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → AEDisjoint μ (f i) (f j))
    (hmeas : ∀ i ∈ s, MeasurableSet (f i)) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : AEDisjoint μ (f a) (⋃ i ∈ t, f i) := by
      change μ (f a ∩ ⋃ i ∈ t, f i) = 0
      rw [Set.inter_iUnion₂]
      refine measure_biUnion_null_iff t.countable_toSet |>.mpr fun i hi => ?_
      exact hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun hEq => ha (hEq ▸ hi))
    have hmeas_t : MeasurableSet (⋃ i ∈ t, f i) :=
      Finset.measurableSet_biUnion t fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
    have hadd := measure_union_add_inter (μ := μ) (f a) hmeas_t
    rw [show μ (f a ∩ ⋃ i ∈ t, f i) = 0 from hdisj_a, add_zero] at hadd
    rw [hadd,
      ih (fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
        (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))]

private lemma volume_partition_sum {d M : ℕ} {K : Set (Euc d)}
    {C : Fin M → Set (Euc d)} (hpart : IsFiniteConvexPartition K C)
    {B : Set (Euc d)} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ K)
    (hB_fin : volume B ≠ ⊤) :
    ∑ i : Fin M, (volume (C i ∩ B)).toReal = (volume B).toReal := by
  have hC_meas : ∀ i : Fin M, MeasurableSet (C i ∩ B) := fun i =>
    (hpart.1 i).1.measurableSet.inter hB_meas
  have hC_disj : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ (Finset.univ : Finset (Fin M)),
      i ≠ j → AEDisjoint volume (C i ∩ B) (C j ∩ B) := by
    intro i _ j _ hne
    change volume ((C i ∩ B) ∩ (C j ∩ B)) = 0
    have hsub : (C i ∩ B) ∩ (C j ∩ B) ⊆ C i ∩ C j := fun _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
    exact measure_mono_null hsub (hpart.2.2 i j hne)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin M)), C i ∩ B) = B := by
    simp only [Finset.mem_univ, iUnion_true]
    rw [← Set.iUnion_inter, hpart.2.1, Set.inter_eq_right.mpr hB_sub]
  have hsum_enn : volume B = ∑ i : Fin M, volume (C i ∩ B) := by
    conv_lhs => rw [← hunion]
    exact measure_biUnion_ae_finset volume Finset.univ (fun i => C i ∩ B) hC_disj
      (fun i _ => hC_meas i)
  have hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin M)), volume (C i ∩ B) ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) hB_fin.lt_top)
  rw [hsum_enn, ENNReal.toReal_sum hfin_i]

/-! ### Part 2: Codimension `m = 4` and `m ≤ 4` Finite Convex-Partition Inequality -/

/-- **Codimension-4 Finite Convex-Partition Inequality** (`graph_capacity.tex:29–68`, core of
Theorem 9.1): for every `n ≥ 1`, every finite convex partition `{C_i}` of `B^{n+4}`, and
arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem fcp_codim4 {n M : ℕ} (hn : 1 ≤ n)
    {C : Fin M → Set (Euc (n + 4))}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc (n + 4)) 1) C)
    (P : Fin M → Submodule ℝ (Euc (n + 4))) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  let S : ℝ := ∑ i : Fin M, maxParallelSection n (P i) (C i)
  have hball_vol : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (volume (Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ))).toReal =
        omega (n + 4) * τ ^ (((n : ℝ) + 4) / 2) := by
    intro τ hτ0 _
    rw [volume_closedBall_euc (n + 4) (Real.sqrt_nonneg τ),
      ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (omega_pos _)) (pow_nonneg (Real.sqrt_nonneg _) _))]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]
    congr 1
    push_cast; ring
  have hfor_t : ∀ t : ℝ, 0 < t → t < 1 → omega n * t ^ ((n : ℝ) / 2) ≤ S := by
    intro t ht0 ht1
    have hbound : ∀ h : ℝ, 0 < h → h ≤ t → t + h ≤ 1 →
        (t + h) ^ (((n : ℝ) + 4) / 2) - 2 * t ^ (((n : ℝ) + 4) / 2) +
          (t - h) ^ (((n : ℝ) + 4) / 2) ≤ (Real.pi ^ 2 * S / omega (n + 4)) * h ^ 2 := by
      intro h hh hht hth1
      have hsum_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          ∑ i : Fin M, (volume (C i ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ))).toReal =
            omega (n + 4) * τ ^ (((n : ℝ) + 4) / 2) := fun τ hτ0 hτ1 => by
        have hsub : Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ) ⊆
            Metric.closedBall (0 : Euc (n + 4)) 1 :=
          Metric.closedBall_subset_closedBall (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1)
        have hfin : volume (Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ)) ≠ ⊤ := by
          rw [volume_closedBall_euc (n + 4) (Real.sqrt_nonneg τ)]; exact ENNReal.ofReal_ne_top
        rw [volume_partition_sum hpart Metric.isClosed_closedBall.measurableSet hsub hfin,
          hball_vol τ hτ0 hτ1]
      have hsum_ineq :
          ∑ i : Fin M,
            ((volume (C i ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t + h)))).toReal -
             2 * (volume (C i ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt t))).toReal +
             (volume (C i ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt (t - h)))).toReal) ≤
          ∑ i : Fin M, (Real.pi ^ 2 * maxParallelSection n (P i) (C i) * h ^ 2) :=
        Finset.sum_le_sum fun i _ =>
          volume_second_diff_le_codim4 hn (hpart.1 i).1 (hpart.1 i).2.1 (hpart.1 i).2.2
            (hP i) hh (by linarith) hth1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_step (t + h) (by linarith) hth1, hsum_step t (le_of_lt ht0) (le_of_lt ht1),
        hsum_step (t - h) (by linarith) (by linarith)] at hsum_ineq
      have hrhs : ∑ i : Fin M, (Real.pi ^ 2 * maxParallelSection n (P i) (C i) * h ^ 2) =
          Real.pi ^ 2 * S * h ^ 2 := by
        dsimp only [S]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrhs] at hsum_ineq
      have hω : 0 < omega (n + 4) := omega_pos (n + 4)
      have hfac :
          omega (n + 4) * ((t + h) ^ (((n : ℝ) + 4) / 2) - 2 * t ^ (((n : ℝ) + 4) / 2) +
            (t - h) ^ (((n : ℝ) + 4) / 2)) ≤ Real.pi ^ 2 * S * h ^ 2 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hω]
      linarith
    have hderiv := rpow_second_diff_bound ht0 ht1 hbound
    have h1 : (((n : ℝ) + 4) / 2) - 1 = ((n : ℝ) + 2) / 2 := by ring
    have h2 : (((n : ℝ) + 4) / 2) - 2 = (n : ℝ) / 2 := by ring
    rw [h1, h2] at hderiv
    have hω : 0 < omega (n + 4) := omega_pos (n + 4)
    have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    have hmul := (le_div_iff₀ hω).mp hderiv
    have htmp : (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4) =
        Real.pi ^ 2 * omega n := by linarith [omega_add_four n]
    have hcoef : (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) * omega (n + 4) =
        Real.pi ^ 2 * (omega n * t ^ ((n : ℝ) / 2)) := by
      calc
        (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) * omega (n + 4)
          = ((((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4)) * t ^ ((n : ℝ) / 2) := by ring
        _ = (Real.pi ^ 2 * omega n) * t ^ ((n : ℝ) / 2) := by rw [htmp]
        _ = Real.pi ^ 2 * (omega n * t ^ ((n : ℝ) / 2)) := by ring
    rw [hcoef] at hmul
    exact le_of_mul_le_mul_left hmul hpi
  have hlim : Filter.Tendsto (fun t : ℝ => omega n * t ^ ((n : ℝ) / 2)) (nhdsWithin 1 (Iio 1))
      (nhds (omega n)) := by
    have hc : ContinuousAt (fun t : ℝ => omega n * t ^ ((n : ℝ) / 2)) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), omega n * t ^ ((n : ℝ) / 2) ≤ S := by
    have hpos : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), (0 : ℝ) < t :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht1 ht0
    exact hfor_t t ht0 ht1
  haveI : Filter.NeBot (nhdsWithin (1 : ℝ) (Iio 1)) := nhdsWithin_Iio_neBot le_rfl
  exact le_of_tendsto hlim hev

/-- Isometric coordinate inclusion `Euc d →ₗᵢ[ℝ] Euc D` for `d ≤ D`. -/
private noncomputable def embedEuc {d D : ℕ} (h : d ≤ D) : Euc d →ₗᵢ[ℝ] Euc D where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0
      map_add' := fun x y => by
        ext i
        change (if hi : i.val < d then (x + y) ⟨i.val, hi⟩ else 0) =
          (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) + (if hi : i.val < d then y ⟨i.val, hi⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r x => by
        ext i
        change (if hi : i.val < d then (r • x) ⟨i.val, hi⟩ else 0) =
          r * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0)
        split_ifs <;> simp }
  norm_map' := fun x => by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin D, ‖if hi : i.val < d then x ⟨i.val, hi⟩ else 0‖ ^ 2 = ∑ j : Fin d, ‖x j‖ ^ 2
      have hsplit : ∑ i : Fin D, ‖if hi : i.val < d then x ⟨i.val, hi⟩ else 0‖ ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < d),
            ‖if hi : i.val < d then x ⟨i.val, hi⟩ else 0‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      rw [hsplit]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ => ⟨Fin.castLE h j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => by
          have hlt : i.val < d := (Finset.mem_filter.mp hi).2
          simp [hlt])
    change ‖WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)‖ = ‖x‖
    have h1 := norm_nonneg (WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0))
    have h2 := norm_nonneg x
    nlinarith

/-- Coordinate projection `Euc D →L[ℝ] Euc d` left-inverse to `embedEuc` (`d ≤ D`). -/
private noncomputable def projEuc {d D : ℕ} (h : d ≤ D) : Euc D →L[ℝ] Euc d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun j : Fin d => z (Fin.castLE h j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma projEuc_comp_embedEuc {d D : ℕ} (h : d ≤ D) (x : Euc d) :
    projEuc h (embedEuc h x) = x := by
  ext j
  change (if hi : j.val < d then x ⟨j.val, hi⟩ else 0) = x j
  simp [j.isLt]

private lemma norm_projEuc_le {d D : ℕ} (h : d ≤ D) (z : Euc D) :
    ‖projEuc h z‖ ≤ ‖z‖ := by
  have hsq : ‖projEuc h z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ j : Fin d, ‖z (Fin.castLE h j)‖ ^ 2 ≤ ∑ i : Fin D, ‖z i‖ ^ 2
    have hle : ∑ j : Fin d, ‖z (Fin.castLE h j)‖ ^ 2 =
        ∑ i ∈ Finset.univ.image (Fin.castLE h), ‖z i‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ heq => Fin.castLE_injective h heq)]
    rw [hle]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  nlinarith [norm_nonneg (projEuc h z), norm_nonneg z]

private lemma inner_embedEuc_projEuc {d D : ℕ} (h : d ≤ D) (x : Euc d) (z : Euc D) :
    inner ℝ (embedEuc h x) z = inner ℝ x (projEuc h z) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ i : Fin D, z i * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) =
    ∑ j : Fin d, z (Fin.castLE h j) * x j
  have hsplit : ∑ i : Fin D, z i * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < d),
        z i * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [hsplit]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ => ⟨Fin.castLE h j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun i hi => by
      have hlt : i.val < d := (Finset.mem_filter.mp hi).2
      simp [hlt])

/-- **Codimension `≤ 4` Finite Convex-Partition Inequality**:
For every `n ≥ 1`, every `d` with `n ≤ d ≤ n + 4`, every finite convex partition `{C_i}` of `B^d`,
and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem fcp_codim_le4 {n d M : ℕ} (hn : 1 ≤ n) (_hnd : n ≤ d) (hd : d ≤ n + 4)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  let ι : Euc d →ₗᵢ[ℝ] Euc (n + 4) := embedEuc hd
  let π : Euc (n + 4) →L[ℝ] Euc d := projEuc hd
  let C' : Fin M → Set (Euc (n + 4)) := fun i =>
    Metric.closedBall (0 : Euc (n + 4)) 1 ∩ π ⁻¹' (C i)
  let P' : Fin M → Submodule ℝ (Euc (n + 4)) := fun i => (P i).map ι.toLinearMap
  have hP'_dim : ∀ i, Module.finrank ℝ (P' i) = n := fun i => by
    have hinj : Function.Injective (ι.toLinearMap.comp (P i).subtype) :=
      ι.injective.comp Subtype.val_injective
    have hr : LinearMap.range (ι.toLinearMap.comp (P i).subtype) = P' i := by
      ext z; simp [P', LinearMap.mem_range, Submodule.mem_map]
    rw [← hr]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm.trans (hP i)
  have hpart' : IsFiniteConvexPartition (Metric.closedBall (0 : Euc (n + 4)) 1) C' := by
    refine ⟨fun i => ?_, ?_, fun i j hne => ?_⟩
    · refine ⟨Metric.isClosed_closedBall.inter ((hpart.1 i).1.preimage π.continuous), ?_,
        inter_subset_left⟩
      exact (convex_closedBall (0 : Euc (n + 4)) 1).inter ((hpart.1 i).2.1.linear_preimage π.toLinearMap)
    · apply Subset.antisymm
      · exact iUnion_subset fun i => inter_subset_left
      · intro z hz
        have hπz : π z ∈ Metric.closedBall (0 : Euc d) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
          exact le_trans (norm_projEuc_le hd z) hz
        have hmem : π z ∈ ⋃ i : Fin M, C i := hpart.2.1.symm ▸ hπz
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hz, hi⟩
    · have hsub : C' i ∩ C' j ⊆ π ⁻¹' (C i ∩ C j) := fun z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩
      refine measure_mono_null hsub ?_
      let K : Submodule ℝ (Euc (n + 4)) := LinearMap.range ι.toLinearMap
      have hK_dim : Module.finrank ℝ K = d := by
        rw [(LinearEquiv.ofInjective ι.toLinearMap ι.injective).finrank_eq.symm,
          finrank_euclideanSpace_fin]
      have hKperp_dim : Module.finrank ℝ Kᗮ = n + 4 - d := by
        have h := Submodule.finrank_add_finrank_orthogonal K
        rw [finrank_euclideanSpace_fin, hK_dim] at h; omega
      let eK : Euc d ≃ₗᵢ[ℝ] K :=
        { toLinearEquiv := LinearEquiv.ofInjective ι.toLinearMap ι.injective
          norm_map' := fun x => ι.norm_map x }
      let eKp : Euc (n + 4 - d) ≃ₗᵢ[ℝ] Kᗮ :=
        ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hKperp_dim)).repr.symm
      let Φ : Euc d × Euc (n + 4 - d) → Euc (n + 4) := fun q => (eK q.1 : _) + (eKp q.2 : _)
      have hmp := measurePreserving_volume_split (d := n + 4) (by omega) K eK eKp
      have hπΦ : ∀ q : Euc d × Euc (n + 4 - d), π (Φ q) = q.1 := by
        intro ⟨x, y⟩
        have hπy : π (eKp y : Euc (n + 4)) = 0 := by
          apply ext_inner_right ℝ; intro w
          rw [inner_zero_left, real_inner_comm]
          have h1 : inner ℝ w (π (eKp y : Euc (n + 4))) = inner ℝ (ι w) (eKp y : Euc (n + 4)) :=
            (inner_embedEuc_projEuc hd w (eKp y : Euc (n + 4))).symm
          rw [h1]
          exact (Submodule.mem_orthogonal K _).mp (eKp y).2 _ ⟨w, rfl⟩
        change π (ι x + (eKp y : Euc (n + 4))) = x
        rw [map_add, projEuc_comp_embedEuc hd x, hπy, add_zero]
      have hmeas_ij : MeasurableSet (C i ∩ C j) :=
        (hpart.1 i).1.measurableSet.inter (hpart.1 j).1.measurableSet
      rw [← hmp.measure_preimage (hmeas_ij.preimage π.continuous.measurable).nullMeasurableSet]
      have hpre : Φ ⁻¹' (π ⁻¹' (C i ∩ C j)) = (C i ∩ C j) ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp [hπΦ]
      rw [hpre, Measure.prod_prod, hpart.2.2 i j hne, zero_mul]
  have hsec_le : ∀ i : Fin M, maxParallelSection n (P' i) (C' i) ≤ maxParallelSection n (P i) (C i) := by
    intro i
    unfold maxParallelSection
    have hne : {v : ℝ | ∃ b : Euc (n + 4), b ∈ (P' i)ᗮ ∧
        v = (μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc (n + 4)))))).toReal}.Nonempty :=
      ⟨_, 0, Submodule.zero_mem _, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨b, hbP', rfl⟩
    let b₀ : Euc d := π b
    have hb₀ : b₀ ∈ (P i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hxP
      have h1 : ι x ∈ P' i := ⟨x, hxP, rfl⟩
      have h0 : inner ℝ (ι x) b = 0 := (Submodule.mem_orthogonal (P' i) _).mp hbP' _ h1
      rwa [inner_embedEuc_projEuc hd x b] at h0
    let y : Euc (n + 4) := b - ι b₀
    let g : Euc d → Euc (n + 4) := fun w => ι w + y
    have hg : Isometry g := Isometry.of_dist_eq fun w₁ w₂ => by
      dsimp only [g]
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, ι.norm_map]
    have hsub : C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc (n + 4)))) ⊆
        g '' (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := by
      rintro z ⟨⟨_, hπz⟩, q, ⟨x, hxP, rfl⟩, rfl⟩
      refine ⟨b₀ + x, ⟨?_, x, hxP, rfl⟩, ?_⟩
      · have hπq : π (b + ι x) = b₀ + x := by
          rw [map_add, projEuc_comp_embedEuc hd x]
        change π (b + ι x) ∈ C i at hπz
        rwa [hπq] at hπz
      · change ι (b₀ + x) + (b - ι b₀) = b + ι x
        rw [ι.map_add]
        abel
    have hmu_le :
        μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc (n + 4))))) ≤
        μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := by
      calc
        μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc (n + 4)))))
          ≤ μHE[n] (g '' (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d))))) := measure_mono hsub
        _ = μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := by
          simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
          rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
    have hfin : μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega (P i) (hP i) (hpart.1 i).2.2 hb₀)
        ENNReal.ofReal_lt_top)
    exact le_trans (ENNReal.toReal_mono hfin hmu_le)
      (le_csSup (bddAbove_maxParallelSection_of_subset (P i) (hP i) (hpart.1 i).2.2) ⟨b₀, hb₀, rfl⟩)
  calc
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P' i) (C' i) := fcp_codim4 hn hpart' P' hP'_dim
    _ ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := Finset.sum_le_sum fun i _ => hsec_le i

/-! ### Part 3: Polar Cone Volume = `ω_k * γ_k(K)` and Corollary 3.7 (Conical FCP) -/

private lemma cone_volume_eq_omega_mul_gaussian {k : ℕ} (hk : 1 ≤ k)
    {K : Set (Euc k)} (hK_meas : MeasurableSet K)
    (hK_cone : ∀ c : ℝ, 0 < c → ∀ z : Euc k, z ∈ K → c • z ∈ K) :
    volume (K ∩ Metric.closedBall (0 : Euc k) 1) =
      ENNReal.ofReal (omega k) * centeredGaussian k 1 K := by
  haveI : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  let H := homeomorphUnitSphereProd (Euc k)
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (Euc k)))
  let A : Set (Metric.sphere (0 : Euc k) 1) := {θ | (θ : Euc k) ∈ K}
  have hpolar_radial : ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      ∀ (S : Set (Euc k)), MeasurableSet S → (∀ c : ℝ, 0 < c → ∀ z : Euc k, z ∈ S → c • z ∈ S) →
      ∫⁻ z in S, w ‖z‖ =
        (volume : Measure (Euc k)).toSphere {θ | (θ : Euc k) ∈ S} *
        ∫⁻ r : Ioi (0 : ℝ), w r.1 ∂Measure.volumeIoiPow (k - 1) := by
    intro w hw S hS_meas hS_cone
    have hS0 : ∫⁻ z in S, w ‖z‖ = ∫⁻ z in S \ {0}, w ‖z‖ := by
      rw [setLIntegral_congr (diff_null_ae_eq_self (measure_singleton 0)).symm]
    rw [hS0]
    let S_sub : Set {z : Euc k // z ≠ 0} := Subtype.val ⁻¹' S
    have hS_sub_meas : MeasurableSet S_sub := hS_meas.preimage continuous_subtype_val.measurable
    have hcomap : ∫⁻ z in S \ {0}, w ‖z‖ =
        ∫⁻ x in S_sub, w ‖(x : Euc k)‖ ∂((volume : Measure (Euc k)).comap Subtype.val) := by
      rw [← lintegral_indicator (hS_meas.diff (measurableSet_singleton 0)),
        ← lintegral_indicator hS_sub_meas]
      have hmap : ((volume : Measure (Euc k)).comap
          (Subtype.val : {z : Euc k // z ≠ 0} → Euc k)).map Subtype.val =
          (volume : Measure (Euc k)).restrict {(0 : Euc k)}ᶜ := by
        ext s hs
        have hmeas_img : ∀ t : Set {z : Euc k // z ≠ 0}, MeasurableSet t →
            MeasurableSet (Subtype.val '' t) :=
          fun t ht => (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image.mpr ht
        rw [Measure.map_apply continuous_subtype_val.measurable hs,
          Measure.comap_apply Subtype.val Subtype.val_injective hmeas_img volume
            (hs.preimage continuous_subtype_val.measurable),
          Measure.restrict_apply hs]
        congr 1; ext z; simp
      have h2 := lintegral_map
        (μ := (volume : Measure (Euc k)).comap (Subtype.val : {z : Euc k // z ≠ 0} → Euc k))
        ((hw.comp continuous_norm.measurable).indicator (hS_meas.diff (measurableSet_singleton 0)))
        (continuous_subtype_val (p := fun z : Euc k => z ≠ 0)).measurable
      have hcompl : ({(0 : Euc k)}ᶜ : Set (Euc k)) =ᵐ[volume] Set.univ := by
        rw [ae_eq_univ, compl_compl]
        exact measure_singleton 0
      rw [hmap, Measure.restrict_congr_set hcompl, Measure.restrict_univ] at h2
      change ∫⁻ (a : Euc k), (S \ {0}).indicator (w ∘ fun a => ‖a‖) a ∂volume = _
      rw [h2]
      refine lintegral_congr fun x => ?_
      by_cases hx : (x : Euc k) ∈ S <;> simp [S_sub, hx, x.2]
    rw [hcomap]
    let A_S : Set (Metric.sphere (0 : Euc k) 1) := {θ | (θ : Euc k) ∈ S}
    have himg : H '' S_sub = A_S ×ˢ Set.univ := by
      ext ⟨θ, r⟩
      simp only [mem_prod, mem_univ, and_true]
      constructor
      · rintro ⟨x, hx, hHx⟩
        have hinv : x = H.symm (θ, r) := by rw [← hHx, H.symm_apply_apply]
        have hval : (x : Euc k) = r.1 • (θ : Euc k) := by
          rw [hinv]; simp [H, homeomorphUnitSphereProd_symm_apply_coe]
        have hxS : r.1 • (θ : Euc k) ∈ S := by rwa [← hval]
        have hinv_smul := hS_cone r.1⁻¹ (inv_pos.mpr r.2.out) _ hxS
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt r.2.out), one_smul] at hinv_smul
      · intro hθ
        refine ⟨H.symm (θ, r), ?_, H.apply_symm_apply (θ, r)⟩
        change (H.symm (θ, r) : Euc k) ∈ S
        simp only [H, homeomorphUnitSphereProd_symm_apply_coe]
        exact hS_cone r.1 r.2.out _ hθ
    have hcomp := hmp.setLIntegral_comp_preimage_emb H.measurableEmbedding
      (fun p : Metric.sphere (0 : Euc k) 1 × Ioi (0 : ℝ) => (1 : ℝ≥0∞) * w p.2.1) (A_S ×ˢ Set.univ)
    have hpre_eq : (homeomorphUnitSphereProd (Euc k)) ⁻¹' (A_S ×ˢ Set.univ) = S_sub := by
      rw [← himg]; exact H.preimage_image S_sub
    rw [hpre_eq] at hcomp
    have hnorm_H : ∀ a : ({(0 : Euc k)}ᶜ : Set (Euc k)),
        ((homeomorphUnitSphereProd (Euc k) a).2 : ℝ) = ‖(a : Euc k)‖ := fun a => by
      simp [homeomorphUnitSphereProd, homeomorphSphereProd]
    have hcomp' : ∫⁻ x in S_sub, w ‖(x : Euc k)‖ ∂((volume : Measure (Euc k)).comap Subtype.val) =
        ∫⁻ p in A_S ×ˢ Set.univ, (1 : ℝ≥0∞) * w p.2.1
          ∂((volume : Measure (Euc k)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc k) - 1))) := by
      calc
        ∫⁻ x in S_sub, w ‖(x : Euc k)‖ ∂((volume : Measure (Euc k)).comap Subtype.val)
          = ∫⁻ x in S_sub, (1 : ℝ≥0∞) * w ((homeomorphUnitSphereProd (Euc k) x).2 : ℝ)
              ∂((volume : Measure (Euc k)).comap Subtype.val) :=
            setLIntegral_congr_fun hS_sub_meas fun x _ => by rw [one_mul, hnorm_H x]
        _ = ∫⁻ p in A_S ×ˢ Set.univ, (1 : ℝ≥0∞) * w p.2.1
              ∂((volume : Measure (Euc k)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc k) - 1))) :=
            hcomp
    rw [hcomp', finrank_euclideanSpace_fin, ← Measure.prod_restrict, Measure.restrict_univ]
    have hprod_mul := lintegral_prod_mul
      (μ := ((volume : Measure (Euc k)).toSphere).restrict A_S)
      (ν := Measure.volumeIoiPow (k - 1))
      (f := fun _ : Metric.sphere (0 : Euc k) 1 => (1 : ℝ≥0∞)) (g := fun r : Ioi (0 : ℝ) => w r.1)
      aemeasurable_const (hw.comp continuous_subtype_val.measurable).aemeasurable
    rw [hprod_mul, lintegral_const, one_mul, Measure.restrict_apply_univ]
  let w₁ : ℝ → ℝ≥0∞ := (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)
  let w₂ : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal ((2 * Real.pi * 1 ^ 2) ^ (-(k : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * 1 ^ 2)))
  have hw₁_m : Measurable w₁ := measurable_const.indicator measurableSet_Iic
  have hw₂_m : Measurable w₂ := by unfold w₂; fun_prop
  have hB_K : volume (K ∩ Metric.closedBall (0 : Euc k) 1) = ∫⁻ z in K, w₁ ‖z‖ := by
    rw [← lintegral_indicator_one (hK_meas.inter Metric.isClosed_closedBall.measurableSet),
      ← lintegral_indicator hK_meas]
    refine lintegral_congr fun z => ?_
    by_cases hzK : z ∈ K <;> by_cases hzB : ‖z‖ ≤ 1 <;>
      simp [w₁, hzK, hzB, Metric.mem_closedBall, dist_zero_right]
  have hB_univ : volume (Metric.closedBall (0 : Euc k) 1) = ∫⁻ z in (Set.univ : Set (Euc k)), w₁ ‖z‖ := by
    rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet, Measure.restrict_univ]
    refine lintegral_congr fun z => ?_
    by_cases hzB : ‖z‖ ≤ 1 <;> simp [w₁, hzB, Metric.mem_closedBall, dist_zero_right]
  have hG_K : centeredGaussian k 1 K = ∫⁻ z in K, w₂ ‖z‖ := by
    rw [centeredGaussian_eq_withDensity zero_lt_one, withDensity_apply _ hK_meas]
    rfl
  have hG_univ : (1 : ℝ≥0∞) = ∫⁻ z in (Set.univ : Set (Euc k)), w₂ ‖z‖ := by
    rw [← measure_univ (μ := centeredGaussian k 1), centeredGaussian_eq_withDensity zero_lt_one,
      withDensity_apply _ MeasurableSet.univ]
    rfl
  have h1 := hpolar_radial w₁ hw₁_m K hK_meas hK_cone
  have h2 := hpolar_radial w₁ hw₁_m Set.univ MeasurableSet.univ (fun _ _ _ _ => trivial)
  have h3 := hpolar_radial w₂ hw₂_m K hK_meas hK_cone
  have h4 := hpolar_radial w₂ hw₂_m Set.univ MeasurableSet.univ (fun _ _ _ _ => trivial)
  rw [← hB_K] at h1
  rw [← hB_univ, volume_closedBall_euc k zero_le_one, one_pow, mul_one] at h2
  rw [← hG_K] at h3
  rw [← hG_univ] at h4
  set S_univ := (volume : Measure (Euc k)).toSphere {θ | (θ : Euc k) ∈ (Set.univ : Set (Euc k))}
  set I₁ := ∫⁻ r : Ioi (0 : ℝ), w₁ r.1 ∂Measure.volumeIoiPow (k - 1)
  set I₂ := ∫⁻ r : Ioi (0 : ℝ), w₂ r.1 ∂Measure.volumeIoiPow (k - 1)
  have hSuniv_eq : S_univ = (volume : Measure (Euc k)).toSphere Set.univ := rfl
  have hSuniv_ne0 : S_univ ≠ 0 := by
    rw [hSuniv_eq, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    haveI : NeZero k := ⟨by omega⟩
    rw [omega_eq_volume_ball k]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.ofReal_ne_zero_iff.mpr (omega_pos k))
  have hSuniv_ne_top : S_univ ≠ ⊤ := measure_ne_top _ _
  have hI₁_eq : ENNReal.ofReal (omega k) * I₂ = I₁ := by
    have hmul : S_univ * (ENNReal.ofReal (omega k) * I₂) = S_univ * I₁ := by
      calc
        S_univ * (ENNReal.ofReal (omega k) * I₂)
          = ENNReal.ofReal (omega k) * (S_univ * I₂) := by ring
        _ = ENNReal.ofReal (omega k) * 1 := by rw [← h4]
        _ = ENNReal.ofReal (omega k) := mul_one _
        _ = S_univ * I₁ := h2
    exact (ENNReal.mul_right_inj hSuniv_ne0 hSuniv_ne_top).mp hmul
  rw [h1, h3, ← hI₁_eq]
  ring

private lemma cone_ball_scaling {k : ℕ}
    {K : Set (Euc k)} (hK_cone : ∀ c : ℝ, 0 < c → ∀ z : Euc k, z ∈ K → c • z ∈ K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (volume (K ∩ Metric.closedBall (0 : Euc k) (Real.sqrt τ))).toReal =
      τ ^ ((k : ℝ) / 2) * (volume (K ∩ Metric.closedBall (0 : Euc k) 1)).toReal := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [Real.sqrt_zero, Metric.closedBall_zero]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : Metric.closedBall (0 : Euc 0) 1 = {(0 : Euc 0)} := by
        ext x; simp [Subsingleton.elim x 0]
      simp [h1]
    · haveI : Nontrivial (Euc k) := by
        have : 0 < Module.finrank ℝ (Euc k) := by rw [finrank_euclideanSpace_fin]; omega
        exact Module.nontrivial_of_finrank_pos this
      have hsub : K ∩ {(0 : Euc k)} ⊆ {(0 : Euc k)} := inter_subset_right
      rw [measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero,
        Real.zero_rpow (by positivity), zero_mul]
  · have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
    have hset : K ∩ Metric.closedBall (0 : Euc k) (Real.sqrt τ) =
        Real.sqrt τ • (K ∩ Metric.closedBall (0 : Euc k) 1) := by
      ext z
      simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right, mem_smul_set]
      constructor
      · rintro ⟨hzK, hzn⟩
        refine ⟨(Real.sqrt τ)⁻¹ • z, ⟨hK_cone _ (inv_pos.mpr hr) z hzK, ?_⟩, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr)),
            inv_mul_le_iff₀ hr, mul_one]
          exact hzn
        · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
      · rintro ⟨w, ⟨hwK, hwn⟩, rfl⟩
        refine ⟨hK_cone _ hr w hwK, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
        nlinarith
    rw [hset, Measure.addHaar_smul volume (Real.sqrt τ), finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr k), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) k)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hτ_pos)]
    congr 1
    ring

/-- **Corollary 3.7 (`ip:cor:conical-fcp`, `proj_lift.tex:418–432`)**:
Origin-centered conical Finite Convex-Partition inequality in **ALL dimensions `n ≥ 1` and ALL
codimensions `m = d - n ≥ 0`**:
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
  by_cases hd : d ≤ n + 4
  · exact fcp_codim_le4 hn hnd hd hpart P hP
  · have hm : n + 5 ≤ d := by omega
    have hcell : ∀ i : Fin M,
        omega n * (centeredGaussian d 1 (K i)).toReal ≤
          maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) := by
      intro i
      obtain ⟨W, hWP, hWdim, hW_slice⟩ :=
        thm_3_6_gaussian_slice hn hm (hK_closed i) (hK_conv i) (hP i) zero_lt_one
      have hWperp_dim : Module.finrank ℝ Wᗮ = n + 4 := by
        have h := Submodule.finrank_add_finrank_orthogonal W
        rw [finrank_euclideanSpace_fin, hWdim] at h; omega
      let e : Euc (n + 4) ≃ₗᵢ[ℝ] Wᗮ :=
        ((stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hWperp_dim)).repr.symm
      have hgauss_le : centeredGaussian d 1 (K i) ≤
          centeredGaussian (n + 4) 1 {x : Euc (n + 4) | (e x : Euc d) ∈ K i} := hW_slice e
      let K' : Set (Euc (n + 4)) := {x : Euc (n + 4) | (e x : Euc d) ∈ K i}
      let E' : Set (Euc (n + 4)) := K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1
      have hK'_closed : IsClosed K' :=
        (hK_closed i).preimage (continuous_subtype_val.comp e.continuous)
      have hK'_conv : Convex ℝ K' :=
        (hK_conv i).linear_preimage (Wᗮ.subtype.comp e.toLinearEquiv.toLinearMap)
      have hK'_cone : ∀ c : ℝ, 0 < c → ∀ x : Euc (n + 4), x ∈ K' → c • x ∈ K' := by
        intro c hc x hx
        change (e (c • x) : Euc d) ∈ K i
        rw [map_smul, Submodule.coe_smul]
        exact hK_cone i c (le_of_lt hc) _ hx
      have hE'_closed : IsClosed E' := hK'_closed.inter Metric.isClosed_closedBall
      have hE'_conv : Convex ℝ E' := hK'_conv.inter (convex_closedBall _ _)
      have hP_le_Wperp : P i ≤ Wᗮ := le_trans (Submodule.le_orthogonal_orthogonal (P i))
        (Submodule.orthogonal_le hWP)
      let Q : Submodule ℝ (Euc (n + 4)) := (P i).comap (Wᗮ.subtype.comp e.toLinearEquiv.toLinearMap)
      have hQ_dim : Module.finrank ℝ Q = n := by
        let φ : P i →ₗ[ℝ] Q :=
          { toFun := fun x => ⟨e.symm ⟨x.1, hP_le_Wperp x.2⟩, by
              change (e (e.symm ⟨x.1, hP_le_Wperp x.2⟩) : Euc d) ∈ P i
              simp [x.2]⟩
            map_add' := fun x y => by
              apply Subtype.ext; exact e.symm.map_add ⟨x.1, hP_le_Wperp x.2⟩ ⟨y.1, hP_le_Wperp y.2⟩
            map_smul' := fun r x => by
              apply Subtype.ext; exact e.symm.map_smul r ⟨x.1, hP_le_Wperp x.2⟩ }
        let ψ : Q →ₗ[ℝ] P i :=
          { toFun := fun q => ⟨(e q.1 : Euc d), q.2⟩
            map_add' := fun q₁ q₂ => by apply Subtype.ext; simp
            map_smul' := fun r q => by apply Subtype.ext; simp }
        let eqv : Q ≃ₗ[ℝ] P i := LinearEquiv.ofLinear ψ φ
          (by ext x; simp [φ, ψ])
          (by ext q; simp [φ, ψ])
        rw [eqv.finrank_eq, hP i]
      have hsec_Q : omega n * (centeredGaussian (n + 4) 1 K').toReal ≤ maxParallelSection n Q E' := by
        have hvol_K' : (volume E').toReal = omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal := by
          rw [cone_volume_eq_omega_mul_gaussian (by omega) hK'_closed.measurableSet hK'_cone,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (omega_pos _))]
        have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
            omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2) ≤
              maxParallelSection n Q E' := by
          intro t ht0 ht1
          by_cases hγ0 : (centeredGaussian (n + 4) 1 K').toReal = 0
          · rw [hγ0, mul_zero, zero_mul]
            exact maxParallelSection_nonneg_of_subset Q hQ_dim inter_subset_right
          · have hγ_pos : 0 < (centeredGaussian (n + 4) 1 K').toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hγ0)
            have hbound : ∀ h : ℝ, 0 < h → h ≤ t → t + h ≤ 1 →
                (t + h) ^ (((n : ℝ) + 4) / 2) - 2 * t ^ (((n : ℝ) + 4) / 2) +
                  (t - h) ^ (((n : ℝ) + 4) / 2) ≤
                (Real.pi ^ 2 * maxParallelSection n Q E' /
                  (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal)) * h ^ 2 := by
              intro h hh hht hth1
              have hstep := volume_second_diff_le_codim4 hn hE'_closed hE'_conv inter_subset_right
                hQ_dim hh (by linarith) hth1
              have hscale : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
                  (volume (E' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ))).toReal =
                    (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal) *
                      τ ^ (((n : ℝ) + 4) / 2) := fun τ hτ0 hτ1 => by
                have hinter : E' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ) =
                    K' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ) := by
                  rw [inter_assoc, inter_eq_right.mpr (Metric.closedBall_subset_closedBall
                    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1))]
                rw [hinter, cone_ball_scaling hK'_cone hτ0, hvol_K']
                have hexp : ((n + 4 : ℕ) : ℝ) / 2 = ((n : ℝ) + 4) / 2 := by push_cast; ring
                rw [hexp]; ring
              rw [hscale (t + h) (by linarith) hth1, hscale t (le_of_lt ht0) (le_of_lt ht1),
                hscale (t - h) (by linarith) (by linarith)] at hstep
              have hden_pos : 0 < omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal :=
                mul_pos (omega_pos _) hγ_pos
              rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
              linarith
            have hderiv := rpow_second_diff_bound ht0 ht1 hbound
            have h1 : (((n : ℝ) + 4) / 2) - 1 = ((n : ℝ) + 2) / 2 := by ring
            have h2 : (((n : ℝ) + 4) / 2) - 2 = (n : ℝ) / 2 := by ring
            rw [h1, h2] at hderiv
            have hden_pos : 0 < omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal :=
              mul_pos (omega_pos _) hγ_pos
            have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
            have hmul := (le_div_iff₀ hden_pos).mp hderiv
            have htmp : (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4) =
                Real.pi ^ 2 * omega n := by linarith [omega_add_four n]
            have hcoef :
                (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) *
                  (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal) =
                Real.pi ^ 2 * (omega n * (centeredGaussian (n + 4) 1 K').toReal *
                  t ^ ((n : ℝ) / 2)) := by
              calc
                (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) *
                    (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal)
                  = ((((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4)) *
                    ((centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) := by ring
                _ = (Real.pi ^ 2 * omega n) *
                    ((centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) := by rw [htmp]
                _ = Real.pi ^ 2 * (omega n * (centeredGaussian (n + 4) 1 K').toReal *
                    t ^ ((n : ℝ) / 2)) := by ring
            rw [hcoef] at hmul
            exact le_of_mul_le_mul_left hmul hpi
        have hlim : Filter.Tendsto
            (fun t : ℝ => omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2))
            (nhdsWithin 1 (Iio 1)) (nhds (omega n * (centeredGaussian (n + 4) 1 K').toReal)) := by
          have hc : ContinuousAt
              (fun t : ℝ => omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) 1 :=
            continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1),
            omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2) ≤
              maxParallelSection n Q E' := by
          have hpos : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), (0 : ℝ) < t :=
            eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
          filter_upwards [self_mem_nhdsWithin, hpos] with t ht1 ht0
          exact hfor_t t ht0 ht1
        haveI : Filter.NeBot (nhdsWithin (1 : ℝ) (Iio 1)) := nhdsWithin_Iio_neBot le_rfl
        exact le_of_tendsto hlim hev
      have hsec_mono : maxParallelSection n Q E' ≤
          maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) := by
        unfold maxParallelSection
        have hne : {v : ℝ | ∃ b : Euc (n + 4), b ∈ Qᗮ ∧
            v = (μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))).toReal}.Nonempty :=
          ⟨_, 0, Submodule.zero_mem _, rfl⟩
        refine csSup_le hne ?_
        rintro v ⟨b, hbQ, rfl⟩
        have hebP : (e b : Euc d) ∈ (P i)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro x hxP
          let q : Euc (n + 4) := e.symm ⟨x, hP_le_Wperp hxP⟩
          have hqQ : q ∈ Q := by change (e q : Euc d) ∈ P i; simp [q, hxP]
          have h0 : inner ℝ q b = 0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hqQ
          calc
            inner ℝ x (e b : Euc d) = inner ℝ (e q : Euc d) (e b : Euc d) := by simp [q]
            _ = inner ℝ q b := e.inner_map_map q b
            _ = 0 := h0
        let g : Euc (n + 4) → Euc d := fun x => (e x : Euc d)
        have hg : Isometry g := Isometry.of_dist_eq fun x₁ x₂ => by
          dsimp only [g]
          rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← map_sub]
          exact e.norm_map (x₁ - x₂)
        have hsub : g '' (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ⊆
            (K i ∩ Metric.closedBall (0 : Euc d) 1) ∩
              ((fun x => (e b : Euc d) + x) '' (P i : Set (Euc d))) := by
          rintro _ ⟨z, ⟨⟨hzK, hzB⟩, x, hxQ, rfl⟩, rfl⟩
          refine ⟨⟨hzK, ?_⟩, (e x : Euc d), hxQ, ?_⟩
          · simp only [Metric.mem_closedBall, dist_zero_right] at hzB ⊢
            change ‖(e (b + x) : Euc d)‖ ≤ 1
            have hn' : ‖(e (b + x) : Euc d)‖ = ‖b + x‖ := e.norm_map (b + x)
            rwa [hn']
          · simp [g, map_add]
        have hmu_le :
            μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ≤
            μHE[n] ((K i ∩ Metric.closedBall (0 : Euc d) 1) ∩
              ((fun x => (e b : Euc d) + x) '' (P i : Set (Euc d)))) := by
          calc
            μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))
              = μHE[n] (g '' (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))) := by
                simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
                rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
            _ ≤ μHE[n] ((K i ∩ Metric.closedBall (0 : Euc d) 1) ∩
                  ((fun x => (e b : Euc d) + x) '' (P i : Set (Euc d)))) := measure_mono hsub
        have hfin : μHE[n] ((K i ∩ Metric.closedBall (0 : Euc d) 1) ∩
            ((fun x => (e b : Euc d) + x) '' (P i : Set (Euc d)))) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega (P i) (hP i) inter_subset_right hebP)
            ENNReal.ofReal_lt_top)
        exact le_trans (ENNReal.toReal_mono hfin hmu_le)
          (le_csSup (bddAbove_maxParallelSection_of_subset (P i) (hP i) inter_subset_right)
            ⟨(e b : Euc d), hebP, rfl⟩)
      have hgauss_real : (centeredGaussian d 1 (K i)).toReal ≤ (centeredGaussian (n + 4) 1 K').toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hgauss_le
      calc
        omega n * (centeredGaussian d 1 (K i)).toReal
          ≤ omega n * (centeredGaussian (n + 4) 1 K').toReal :=
            mul_le_mul_of_nonneg_left hgauss_real (le_of_lt (omega_pos n))
        _ ≤ maxParallelSection n Q E' := hsec_Q
        _ ≤ maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) := hsec_mono
    have hsum_gauss : ∑ i : Fin M, (centeredGaussian d 1 (K i)).toReal = 1 := by
      have hunion : (⋃ i : Fin M, K i) = Set.univ := by
        ext z; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hz : z = 0
        · subst hz
          have h0 : (0 : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by simp
          rw [← hpart.2.1] at h0
          rcases mem_iUnion.mp h0 with ⟨i, hi⟩
          exact ⟨i, hi.1⟩
        · have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          have hu : (‖z‖⁻¹ • z) ∈ Metric.closedBall (0 : Euc d) 1 := by
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)),
              inv_mul_cancel₀ (ne_of_gt hn_pos), le_rfl]
          rw [← hpart.2.1] at hu
          rcases mem_iUnion.mp hu with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          have h := hK_cone i ‖z‖ (le_of_lt hn_pos) _ hi.1
          rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hn_pos), one_smul] at h
      have hdisj : Pairwise fun i j : Fin M => AEDisjoint (centeredGaussian d 1) (K i) (K j) := by
        intro i j hne
        change centeredGaussian d 1 (K i ∩ K j) = 0
        rw [centeredGaussian_eq_withDensity zero_lt_one,
          withDensity_apply _ ((hK_closed i).measurableSet.inter (hK_closed j).measurableSet)]
        have hvol0 : volume (K i ∩ K j) = 0 := by
          have hcov : K i ∩ K j ⊆ ⋃ m : ℕ, ((m : ℝ) + 1) •
              ((K i ∩ Metric.closedBall (0 : Euc d) 1) ∩ (K j ∩ Metric.closedBall (0 : Euc d) 1)) := by
            intro z ⟨hzi, hzj⟩
            obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
            refine mem_iUnion.mpr ⟨m, ?_⟩
            have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            refine ⟨((m : ℝ) + 1)⁻¹ • z, ⟨⟨hK_cone i _ (inv_nonneg.mpr (le_of_lt hm_pos)) z hzi, ?_⟩,
              ⟨hK_cone j _ (inv_nonneg.mpr (le_of_lt hm_pos)) z hzj, ?_⟩⟩, ?_⟩
            · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))]
              rw [inv_mul_le_iff₀ hm_pos, mul_one]; linarith
            · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))]
              rw [inv_mul_le_iff₀ hm_pos, mul_one]; linarith
            · dsimp only
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_pos), one_smul]
          refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
          rw [Measure.addHaar_smul volume ((m : ℝ) + 1), hpart.2.2 i j hne, mul_zero]
        exact setLIntegral_measure_zero _ _ hvol0
      have htot : (1 : ℝ≥0∞) = ∑ i : Fin M, centeredGaussian d 1 (K i) := by
        have hunion' : (⋃ i ∈ (Finset.univ : Finset (Fin M)), K i) = Set.univ := by
          simpa using hunion
        rw [← measure_univ (μ := centeredGaussian d 1), ← hunion',
          measure_biUnion_ae_finset (centeredGaussian d 1) Finset.univ K
            (fun i _ j _ hne => hdisj hne) (fun i _ => (hK_closed i).measurableSet)]
      have hto := congrArg ENNReal.toReal htot
      rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at hto
      exact hto.symm
    calc
      omega n = omega n * 1 := (mul_one _).symm
      _ = omega n * ∑ i : Fin M, (centeredGaussian d 1 (K i)).toReal := by rw [hsum_gauss]
      _ = ∑ i : Fin M, omega n * (centeredGaussian d 1 (K i)).toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin M, maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1) :=
        Finset.sum_le_sum fun i _ => hcell i

/-! ### Part 4: Per-Cone Gaussian Bound, Countable Overlapping Conical Covers, and Remark 3.8(a) -/

private lemma centeredGaussian_preimage_projEuc {d D : ℕ} (hd : d ≤ D)
    {S : Set (Euc d)} (hS_meas : MeasurableSet S) :
    centeredGaussian D 1 (projEuc hd ⁻¹' S) = centeredGaussian d 1 S := by
  let ι : Euc d →ₗᵢ[ℝ] Euc D := embedEuc hd
  let π : Euc D →L[ℝ] Euc d := projEuc hd
  let K : Submodule ℝ (Euc D) := LinearMap.range ι.toLinearMap
  have hK_dim : Module.finrank ℝ K = d := by
    rw [(LinearEquiv.ofInjective ι.toLinearMap ι.injective).finrank_eq.symm,
      finrank_euclideanSpace_fin]
  have hKperp_dim : Module.finrank ℝ Kᗮ = D - d := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, hK_dim] at h; omega
  let eK : Euc d ≃ₗᵢ[ℝ] K :=
    { toLinearEquiv := LinearEquiv.ofInjective ι.toLinearMap ι.injective
      norm_map' := fun x => ι.norm_map x }
  let eKp : Euc (D - d) ≃ₗᵢ[ℝ] Kᗮ :=
    ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hKperp_dim)).repr.symm
  let Φ : Euc d × Euc (D - d) → Euc D := fun q => (eK q.1 : _) + (eKp q.2 : _)
  have hmp := measurePreserving_volume_split (d := D) (by omega) K eK eKp
  have hπΦ : ∀ q : Euc d × Euc (D - d), π (Φ q) = q.1 := by
    intro ⟨x, y⟩
    have hπy : π (eKp y : Euc D) = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [inner_zero_left, real_inner_comm]
      have h1 : inner ℝ w (π (eKp y : Euc D)) = inner ℝ (ι w) (eKp y : Euc D) :=
        (inner_embedEuc_projEuc hd w (eKp y : Euc D)).symm
      rw [h1]
      exact (Submodule.mem_orthogonal K _).mp (eKp y).2 _ ⟨w, rfl⟩
    change π (ι x + (eKp y : Euc D)) = x
    rw [map_add, projEuc_comp_embedEuc hd x, hπy, add_zero]
  have hnormΦ : ∀ q : Euc d × Euc (D - d), ‖Φ q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    intro ⟨x, y⟩
    have horth : inner ℝ (eK x : Euc D) (eKp y : Euc D) = 0 :=
      (Submodule.mem_orthogonal K _).mp (eKp y).2 _ (eK x).2
    have horth' : inner ℝ (eKp y : Euc D) (eK x : Euc D) = 0 := by rw [real_inner_comm, horth]
    change ‖(eK x : Euc D) + (eKp y : Euc D)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change ‖eK x‖ ^ 2 + ‖eKp y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
    rw [eK.norm_map, eKp.norm_map]
  let g : (k : ℕ) → Euc k → ℝ≥0∞ := fun k z =>
    ENNReal.ofReal ((2 * Real.pi * 1 ^ 2) ^ (-(k : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * 1 ^ 2)))
  have hg_meas : ∀ k, Measurable (g k) := fun k => by unfold g; fun_prop
  have hg_split : ∀ q : Euc d × Euc (D - d), g D (Φ q) = g d q.1 * g (D - d) q.2 := by
    intro ⟨x, y⟩
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (by positivity), hnormΦ (x, y)]
    congr 1
    have hD : (D : ℝ) = (d : ℝ) + ((D - d : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hd).symm
    have hpow : (2 * Real.pi * 1 ^ 2) ^ (-(D : ℝ) / 2) =
        (2 * Real.pi * 1 ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.pi * 1 ^ 2) ^ (-((D - d : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi * 1 ^ 2)]
      congr 1; linarith
    have hexp : Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * 1 ^ 2)) =
        Real.exp (-‖x‖ ^ 2 / (2 * 1 ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * 1 ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpow, hexp]; ring
  rw [centeredGaussian_eq_withDensity zero_lt_one,
    withDensity_apply _ (hS_meas.preimage π.continuous.measurable)]
  have hΦ_meas : Measurable Φ := by
    dsimp only [Φ]
    exact (continuous_subtype_val.comp eK.continuous |>.comp continuous_fst).add
      (continuous_subtype_val.comp eKp.continuous |>.comp continuous_snd) |>.measurable
  have hΦ_emb : MeasurableEmbedding Φ := by
    let eΦ_lin : (Euc d × Euc (D - d)) ≃ₗ[ℝ] Euc D :=
      LinearEquiv.ofBijective
        ((K.subtype.comp eK.toLinearEquiv.toLinearMap).coprod
          (Kᗮ.subtype.comp eKp.toLinearEquiv.toLinearMap))
        (by
          constructor
          · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
            have heq' : (eK x₁ : Euc D) + (eKp y₁ : Euc D) = (eK x₂ : Euc D) + (eKp y₂ : Euc D) :=
              heq
            have hdiff : (eK (x₁ - x₂) : Euc D) + (eKp (y₁ - y₂) : Euc D) = 0 := by
              calc
                (eK (x₁ - x₂) : Euc D) + (eKp (y₁ - y₂) : Euc D)
                  = ((eK x₁ : Euc D) + (eKp y₁ : Euc D)) - ((eK x₂ : Euc D) + (eKp y₂ : Euc D)) := by
                    rw [map_sub, map_sub, Submodule.coe_sub, Submodule.coe_sub]; abel
                _ = 0 := sub_eq_zero.mpr heq'
            have hsq : ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 = 0 := by
              have := hnormΦ (x₁ - x₂, y₁ - y₂)
              change ‖(eK (x₁ - x₂) : Euc D) + (eKp (y₁ - y₂) : Euc D)‖ ^ 2 = _ at this
              rw [hdiff, norm_zero, zero_pow (by norm_num)] at this
              exact this.symm
            have hx0 : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]))
            have hy0 : y₁ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]))
            exact Prod.ext hx0 hy0
          · intro z
            have hmem : z ∈ K ⊔ Kᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
            rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, rfl⟩
            refine ⟨(eK.symm ⟨u, hu⟩, eKp.symm ⟨v, hv⟩), ?_⟩
            simp)
    exact eΦ_lin.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hcomp := hmp.setLIntegral_comp_preimage_emb hΦ_emb (g D) (π ⁻¹' S)
  have hpre : Φ ⁻¹' (π ⁻¹' S) = S ×ˢ Set.univ := by ext ⟨x, y⟩; simp [hπΦ]
  rw [hpre] at hcomp
  change ∫⁻ z in π ⁻¹' S, g D z = centeredGaussian d 1 S
  rw [← hcomp]
  have hcongr : ∫⁻ q in S ×ˢ Set.univ, g D (Φ q) ∂(volume.prod volume) =
      ∫⁻ q in S ×ˢ Set.univ, g d q.1 * g (D - d) q.2 ∂(volume.prod volume) :=
    setLIntegral_congr_fun (hS_meas.prod MeasurableSet.univ) fun q _ => hg_split q
  rw [hcongr, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_mul (hg_meas d).aemeasurable (hg_meas (D - d)).aemeasurable]
  have h1 : ∫⁻ x, g d x ∂(volume.restrict S) = centeredGaussian d 1 S := by
    rw [centeredGaussian_eq_withDensity zero_lt_one, withDensity_apply _ hS_meas]; rfl
  have h2 : ∫⁻ y, g (D - d) y ∂volume = 1 := by
    have := measure_univ (μ := centeredGaussian (D - d) 1)
    rw [centeredGaussian_eq_withDensity zero_lt_one, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at this
    exact this
  rw [h1, h2, mul_one]

/-- **Per-Cone Gaussian Section Lower Bound (all `1 ≤ n ≤ d`)**:
For every `1 ≤ n ≤ d`, every closed convex cone `K ⊂ ℝ^d` with apex `0`, and every `n`-plane `P`,
`ω_n · γ_d(K) ≤ A_P(K ∩ B^d)`. -/
theorem conical_section_ge_omega_mul_gaussian {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {K : Set (Euc d)} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ K → c • z ∈ K)
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n) :
    omega n * (centeredGaussian d 1 K).toReal ≤
      maxParallelSection n P (K ∩ Metric.closedBall (0 : Euc d) 1) := by
  -- Reusable codimension-4 core: for any closed convex cone `K'` in `Euc (n + 4)` and `n`-plane `Q`,
  -- `omega n * (centeredGaussian (n + 4) 1 K').toReal ≤ maxParallelSection n Q (K' ∩ B^{n+4})`.
  have hcore : ∀ (K' : Set (Euc (n + 4))) (hK'_closed : IsClosed K') (hK'_conv : Convex ℝ K')
      (hK'_cone : ∀ c : ℝ, 0 < c → ∀ x : Euc (n + 4), x ∈ K' → c • x ∈ K')
      (Q : Submodule ℝ (Euc (n + 4))) (hQ_dim : Module.finrank ℝ Q = n),
      omega n * (centeredGaussian (n + 4) 1 K').toReal ≤
        maxParallelSection n Q (K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) := by
    intro K' hK'_closed hK'_conv hK'_cone Q hQ_dim
    let E' : Set (Euc (n + 4)) := K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1
    have hE'_closed : IsClosed E' := hK'_closed.inter Metric.isClosed_closedBall
    have hE'_conv : Convex ℝ E' := hK'_conv.inter (convex_closedBall _ _)
    have hvol_K' : (volume E').toReal = omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal := by
      rw [cone_volume_eq_omega_mul_gaussian (by omega) hK'_closed.measurableSet hK'_cone,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (omega_pos _))]
    have hfor_t : ∀ t : ℝ, 0 < t → t < 1 →
        omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2) ≤
          maxParallelSection n Q E' := by
      intro t ht0 ht1
      by_cases hγ0 : (centeredGaussian (n + 4) 1 K').toReal = 0
      · rw [hγ0, mul_zero, zero_mul]
        exact maxParallelSection_nonneg_of_subset Q hQ_dim inter_subset_right
      · have hγ_pos : 0 < (centeredGaussian (n + 4) 1 K').toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hγ0)
        have hbound : ∀ h : ℝ, 0 < h → h ≤ t → t + h ≤ 1 →
            (t + h) ^ (((n : ℝ) + 4) / 2) - 2 * t ^ (((n : ℝ) + 4) / 2) +
              (t - h) ^ (((n : ℝ) + 4) / 2) ≤
            (Real.pi ^ 2 * maxParallelSection n Q E' /
              (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal)) * h ^ 2 := by
          intro h hh hht hth1
          have hstep := volume_second_diff_le_codim4 hn hE'_closed hE'_conv inter_subset_right
            hQ_dim hh (by linarith) hth1
          have hscale : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
              (volume (E' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ))).toReal =
                (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal) *
                  τ ^ (((n : ℝ) + 4) / 2) := fun τ hτ0 hτ1 => by
            have hinter : E' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ) =
                K' ∩ Metric.closedBall (0 : Euc (n + 4)) (Real.sqrt τ) := by
              rw [inter_assoc, inter_eq_right.mpr (Metric.closedBall_subset_closedBall
                (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1))]
            rw [hinter, cone_ball_scaling hK'_cone hτ0, hvol_K']
            have hexp : ((n + 4 : ℕ) : ℝ) / 2 = ((n : ℝ) + 4) / 2 := by push_cast; ring
            rw [hexp]; ring
          rw [hscale (t + h) (by linarith) hth1, hscale t (le_of_lt ht0) (le_of_lt ht1),
            hscale (t - h) (by linarith) (by linarith)] at hstep
          have hden_pos : 0 < omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal :=
            mul_pos (omega_pos _) hγ_pos
          rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          linarith
        have hderiv := rpow_second_diff_bound ht0 ht1 hbound
        have h1 : (((n : ℝ) + 4) / 2) - 1 = ((n : ℝ) + 2) / 2 := by ring
        have h2 : (((n : ℝ) + 4) / 2) - 2 = (n : ℝ) / 2 := by ring
        rw [h1, h2] at hderiv
        have hden_pos : 0 < omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal :=
          mul_pos (omega_pos _) hγ_pos
        have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
        have hmul := (le_div_iff₀ hden_pos).mp hderiv
        have htmp : (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4) =
            Real.pi ^ 2 * omega n := by linarith [omega_add_four n]
        have hcoef :
            (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) *
              (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal) =
            Real.pi ^ 2 * (omega n * (centeredGaussian (n + 4) 1 K').toReal *
              t ^ ((n : ℝ) / 2)) := by
          calc
            (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * t ^ ((n : ℝ) / 2) *
                (omega (n + 4) * (centeredGaussian (n + 4) 1 K').toReal)
              = ((((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) * omega (n + 4)) *
                ((centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) := by ring
            _ = (Real.pi ^ 2 * omega n) *
                ((centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) := by rw [htmp]
            _ = Real.pi ^ 2 * (omega n * (centeredGaussian (n + 4) 1 K').toReal *
                t ^ ((n : ℝ) / 2)) := by ring
        rw [hcoef] at hmul
        exact le_of_mul_le_mul_left hmul hpi
    have hlim : Filter.Tendsto
        (fun t : ℝ => omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2))
        (nhdsWithin 1 (Iio 1)) (nhds (omega n * (centeredGaussian (n + 4) 1 K').toReal)) := by
      have hc : ContinuousAt
          (fun t : ℝ => omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2)) 1 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1),
        omega n * (centeredGaussian (n + 4) 1 K').toReal * t ^ ((n : ℝ) / 2) ≤
          maxParallelSection n Q E' := by
      have hpos : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), (0 : ℝ) < t :=
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hpos] with t ht1 ht0
      exact hfor_t t ht0 ht1
    haveI : Filter.NeBot (nhdsWithin (1 : ℝ) (Iio 1)) := nhdsWithin_Iio_neBot le_rfl
    exact le_of_tendsto hlim hev
  by_cases hd : d ≤ n + 4
  · let ι : Euc d →ₗᵢ[ℝ] Euc (n + 4) := embedEuc hd
    let π : Euc (n + 4) →L[ℝ] Euc d := projEuc hd
    let K' : Set (Euc (n + 4)) := π ⁻¹' K
    let P' : Submodule ℝ (Euc (n + 4)) := P.map ι.toLinearMap
    have hP'_dim : Module.finrank ℝ P' = n := by
      have hinj : Function.Injective (ι.toLinearMap.comp P.subtype) :=
        ι.injective.comp Subtype.val_injective
      have hr : LinearMap.range (ι.toLinearMap.comp P.subtype) = P' := by
        ext z; simp [P', LinearMap.mem_range, Submodule.mem_map]
      rw [← hr]
      exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm.trans hP
    have hK'_closed : IsClosed K' := hK_closed.preimage π.continuous
    have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage π.toLinearMap
    have hK'_cone : ∀ c : ℝ, 0 < c → ∀ x : Euc (n + 4), x ∈ K' → c • x ∈ K' := by
      intro c hc x hx
      change π (c • x) ∈ K
      rw [map_smul]
      exact hK_cone c (le_of_lt hc) _ hx
    have hsec_Q := hcore K' hK'_closed hK'_conv hK'_cone P' hP'_dim
    rw [centeredGaussian_preimage_projEuc hd hK_closed.measurableSet] at hsec_Q
    have hsec_le : maxParallelSection n P' (K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) ≤
        maxParallelSection n P (K ∩ Metric.closedBall (0 : Euc d) 1) := by
      unfold maxParallelSection
      have hne : {v : ℝ | ∃ b : Euc (n + 4), b ∈ P'ᗮ ∧
          v = (μHE[n] ((K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) ∩
            ((fun x => b + x) '' (P' : Set (Euc (n + 4)))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨b, hbP', rfl⟩
      let b₀ : Euc d := π b
      have hb₀ : b₀ ∈ Pᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hxP
        have h1 : ι x ∈ P' := ⟨x, hxP, rfl⟩
        have h0 : inner ℝ (ι x) b = 0 := (Submodule.mem_orthogonal P' _).mp hbP' _ h1
        rwa [inner_embedEuc_projEuc hd x b] at h0
      let y : Euc (n + 4) := b - ι b₀
      let g : Euc d → Euc (n + 4) := fun w => ι w + y
      have hg : Isometry g := Isometry.of_dist_eq fun w₁ w₂ => by
        dsimp only [g]
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, ι.norm_map]
      have hsub : (K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) ∩
            ((fun x => b + x) '' (P' : Set (Euc (n + 4)))) ⊆
          g '' ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
            ((fun x => b₀ + x) '' (P : Set (Euc d)))) := by
        rintro z ⟨⟨hπz, hzb⟩, q, ⟨x, hxP, rfl⟩, rfl⟩
        refine ⟨b₀ + x, ⟨⟨?_, ?_⟩, x, hxP, rfl⟩, ?_⟩
        · have hπq : π (b + ι x) = b₀ + x := by rw [map_add, projEuc_comp_embedEuc hd x]
          change π (b + ι x) ∈ K at hπz
          rwa [hπq] at hπz
        · simp only [Metric.mem_closedBall, dist_zero_right] at hzb ⊢
          have hπq : π (b + ι x) = b₀ + x := by rw [map_add, projEuc_comp_embedEuc hd x]
          rw [← hπq]
          exact le_trans (norm_projEuc_le hd _) hzb
        · change ι (b₀ + x) + (b - ι b₀) = b + ι x
          rw [ι.map_add]; abel
      have hmu_le :
          μHE[n] ((K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) ∩
            ((fun x => b + x) '' (P' : Set (Euc (n + 4))))) ≤
          μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
            ((fun x => b₀ + x) '' (P : Set (Euc d)))) := by
        calc
          μHE[n] ((K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1) ∩
              ((fun x => b + x) '' (P' : Set (Euc (n + 4)))))
            ≤ μHE[n] (g '' ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
                ((fun x => b₀ + x) '' (P : Set (Euc d))))) := measure_mono hsub
          _ = μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
                ((fun x => b₀ + x) '' (P : Set (Euc d)))) := by
              simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
              rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
      have hfin : μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
          ((fun x => b₀ + x) '' (P : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega P hP inter_subset_right hb₀)
          ENNReal.ofReal_lt_top)
      exact le_trans (ENNReal.toReal_mono hfin hmu_le)
        (le_csSup (bddAbove_maxParallelSection_of_subset P hP inter_subset_right) ⟨b₀, hb₀, rfl⟩)
    exact le_trans hsec_Q hsec_le
  · have hm : n + 5 ≤ d := by omega
    obtain ⟨W, hWP, hWdim, hW_slice⟩ :=
      thm_3_6_gaussian_slice hn hm hK_closed hK_conv hP zero_lt_one
    have hWperp_dim : Module.finrank ℝ Wᗮ = n + 4 := by
      have h := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin, hWdim] at h; omega
    let e : Euc (n + 4) ≃ₗᵢ[ℝ] Wᗮ :=
      ((stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hWperp_dim)).repr.symm
    have hgauss_le : centeredGaussian d 1 K ≤
        centeredGaussian (n + 4) 1 {x : Euc (n + 4) | (e x : Euc d) ∈ K} := hW_slice e
    let K' : Set (Euc (n + 4)) := {x : Euc (n + 4) | (e x : Euc d) ∈ K}
    let E' : Set (Euc (n + 4)) := K' ∩ Metric.closedBall (0 : Euc (n + 4)) 1
    have hK'_closed : IsClosed K' := hK_closed.preimage (continuous_subtype_val.comp e.continuous)
    have hK'_conv : Convex ℝ K' :=
      hK_conv.linear_preimage (Wᗮ.subtype.comp e.toLinearEquiv.toLinearMap)
    have hK'_cone : ∀ c : ℝ, 0 < c → ∀ x : Euc (n + 4), x ∈ K' → c • x ∈ K' := by
      intro c hc x hx
      change (e (c • x) : Euc d) ∈ K
      rw [map_smul, Submodule.coe_smul]
      exact hK_cone c (le_of_lt hc) _ hx
    have hP_le_Wperp : P ≤ Wᗮ := le_trans (Submodule.le_orthogonal_orthogonal P)
      (Submodule.orthogonal_le hWP)
    let Q : Submodule ℝ (Euc (n + 4)) := P.comap (Wᗮ.subtype.comp e.toLinearEquiv.toLinearMap)
    have hQ_dim : Module.finrank ℝ Q = n := by
      let φ : P →ₗ[ℝ] Q :=
        { toFun := fun x => ⟨e.symm ⟨x.1, hP_le_Wperp x.2⟩, by
            change (e (e.symm ⟨x.1, hP_le_Wperp x.2⟩) : Euc d) ∈ P; simp [x.2]⟩
          map_add' := fun x y => by
            apply Subtype.ext; exact e.symm.map_add ⟨x.1, hP_le_Wperp x.2⟩ ⟨y.1, hP_le_Wperp y.2⟩
          map_smul' := fun r x => by
            apply Subtype.ext; exact e.symm.map_smul r ⟨x.1, hP_le_Wperp x.2⟩ }
      let ψ : Q →ₗ[ℝ] P :=
        { toFun := fun q => ⟨(e q.1 : Euc d), q.2⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp
          map_smul' := fun _ _ => by apply Subtype.ext; simp }
      exact (LinearEquiv.ofLinear ψ φ (by ext x; simp [φ, ψ]) (by ext q; simp [φ, ψ])).finrank_eq.trans hP
    have hsec_Q := hcore K' hK'_closed hK'_conv hK'_cone Q hQ_dim
    have hsec_mono : maxParallelSection n Q E' ≤
        maxParallelSection n P (K ∩ Metric.closedBall (0 : Euc d) 1) := by
      unfold maxParallelSection
      have hne : {v : ℝ | ∃ b : Euc (n + 4), b ∈ Qᗮ ∧
          v = (μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨b, hbQ, rfl⟩
      have hebP : (e b : Euc d) ∈ Pᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hxP
        let q : Euc (n + 4) := e.symm ⟨x, hP_le_Wperp hxP⟩
        have hqQ : q ∈ Q := by change (e q : Euc d) ∈ P; simp [q, hxP]
        have h0 : inner ℝ q b = 0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hqQ
        calc
          inner ℝ x (e b : Euc d) = inner ℝ (e q : Euc d) (e b : Euc d) := by simp [q]
          _ = inner ℝ q b := e.inner_map_map q b
          _ = 0 := h0
      let g : Euc (n + 4) → Euc d := fun x => (e x : Euc d)
      have hg : Isometry g := Isometry.of_dist_eq fun x₁ x₂ => by
        dsimp only [g]
        rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← map_sub]
        exact e.norm_map (x₁ - x₂)
      have hsub : g '' (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ⊆
          (K ∩ Metric.closedBall (0 : Euc d) 1) ∩
            ((fun x => (e b : Euc d) + x) '' (P : Set (Euc d))) := by
        rintro _ ⟨z, ⟨⟨hzK, hzB⟩, x, hxQ, rfl⟩, rfl⟩
        refine ⟨⟨hzK, ?_⟩, (e x : Euc d), hxQ, ?_⟩
        · simp only [Metric.mem_closedBall, dist_zero_right] at hzB ⊢
          change ‖(e (b + x) : Euc d)‖ ≤ 1
          have hn' : ‖(e (b + x) : Euc d)‖ = ‖b + x‖ := e.norm_map (b + x)
          rwa [hn']
        · simp [g, map_add]
      have hmu_le :
          μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ≤
          μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
            ((fun x => (e b : Euc d) + x) '' (P : Set (Euc d)))) := by
        calc
          μHE[n] (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))
            = μHE[n] (g '' (E' ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))) := by
              simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
              rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
          _ ≤ μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
                ((fun x => (e b : Euc d) + x) '' (P : Set (Euc d)))) := measure_mono hsub
      have hfin : μHE[n] ((K ∩ Metric.closedBall (0 : Euc d) 1) ∩
          ((fun x => (e b : Euc d) + x) '' (P : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega P hP inter_subset_right hebP)
          ENNReal.ofReal_lt_top)
      exact le_trans (ENNReal.toReal_mono hfin hmu_le)
        (le_csSup (bddAbove_maxParallelSection_of_subset P hP inter_subset_right)
          ⟨(e b : Euc d), hebP, rfl⟩)
    have hgauss_real : (centeredGaussian d 1 K).toReal ≤ (centeredGaussian (n + 4) 1 K').toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hgauss_le
    calc
      omega n * (centeredGaussian d 1 K).toReal
        ≤ omega n * (centeredGaussian (n + 4) 1 K').toReal :=
          mul_le_mul_of_nonneg_left hgauss_real (le_of_lt (omega_pos n))
      _ ≤ maxParallelSection n Q E' := hsec_Q
      _ ≤ maxParallelSection n P (K ∩ Metric.closedBall (0 : Euc d) 1) := hsec_mono

/-- **Countable Overlapping Origin-Centered Conical Cover (`graph_capacity.tex:25–26`)**:
For every `1 ≤ n ≤ d`, any countable family `{K_i}_{i : ℕ}` of closed convex cones with apex `0`
covering `B^d` (allowing arbitrary overlaps), and arbitrary `n`-planes `P_i`,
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
  have hunion : (⋃ i : ℕ, K i) = Set.univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hz : z = 0
    · subst hz
      have h0 : (0 : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by simp
      exact mem_iUnion.mp (hcov h0)
    · have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : (‖z‖⁻¹ • z) ∈ Metric.closedBall (0 : Euc d) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)),
          inv_mul_cancel₀ (ne_of_gt hn_pos), le_rfl]
      rcases mem_iUnion.mp (hcov hu) with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h := hK_cone i ‖z‖ (le_of_lt hn_pos) _ hi
      rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hn_pos), one_smul] at h
  have h1 : (1 : ℝ≥0∞) ≤ ∑' i : ℕ, centeredGaussian d 1 (K i) := by
    rw [← measure_univ (μ := centeredGaussian d 1), ← hunion]
    exact measure_iUnion_le K
  calc
    ENNReal.ofReal (omega n)
      = ENNReal.ofReal (omega n) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (omega n) * ∑' i : ℕ, centeredGaussian d 1 (K i) :=
        mul_le_mul_right h1 _
    _ = ∑' i : ℕ, ENNReal.ofReal (omega n) * centeredGaussian d 1 (K i) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i : ℕ, ENNReal.ofReal
          (maxParallelSection n (P i) (K i ∩ Metric.closedBall (0 : Euc d) 1)) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        have hstep := conical_section_ge_omega_mul_gaussian hn hnd (hK_closed i) (hK_conv i)
          (hK_cone i) (P i) (hP i)
        have hrew : ENNReal.ofReal (omega n) * centeredGaussian d 1 (K i) =
            ENNReal.ofReal (omega n * (centeredGaussian d 1 (K i)).toReal) := by
          rw [ENNReal.ofReal_mul (le_of_lt (omega_pos n)),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hrew]
        exact ENNReal.ofReal_le_ofReal hstep

/-- Build a linear isometry equivalence `A ≃ₗᵢ[ℝ] B` between two equal-dimensional subspaces
containing a common subspace `U`, fixing `U` pointwise (so `Ψ y - y ∈ Uᗮ` for all `y ∈ A`). -/
private lemma exists_isometryFixingSubspace {d : ℕ}
    (U A B : Submodule ℝ (Euc d)) (hUA : U ≤ A) (hUB : U ≤ B)
    (hAB : Module.finrank ℝ A = Module.finrank ℝ B) :
    ∃ Ψ : A ≃ₗᵢ[ℝ] B, ∀ y : A, (Ψ y : Euc d) - (y : Euc d) ∈ Uᗮ := by
  let VA : Submodule ℝ A := U.comap A.subtype
  let VB : Submodule ℝ B := U.comap B.subtype
  have hVA_dim : Module.finrank ℝ VA = Module.finrank ℝ U := by
    let f : U ≃ₗ[ℝ] VA :=
      { toFun := fun u => ⟨⟨u.1, hUA u.2⟩, u.2⟩
        invFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact f.symm.finrank_eq
  have hVB_dim : Module.finrank ℝ VB = Module.finrank ℝ U := by
    let f : U ≃ₗ[ℝ] VB :=
      { toFun := fun u => ⟨⟨u.1, hUB u.2⟩, u.2⟩
        invFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact f.symm.finrank_eq
  have hVperp_dim : Module.finrank ℝ VAᗮ = Module.finrank ℝ VBᗮ := by
    have hA := Submodule.finrank_add_finrank_orthogonal VA
    have hB := Submodule.finrank_add_finrank_orthogonal VB
    omega
  obtain ⟨ψ⟩ : Nonempty (VAᗮ ≃ₗᵢ[ℝ] VBᗮ) :=
    ⟨((stdOrthonormalBasis ℝ VAᗮ).reindex (finCongr hVperp_dim)).repr.trans
      (stdOrthonormalBasis ℝ VBᗮ).repr.symm⟩
  haveI : VA.HasOrthogonalProjection := inferInstance
  haveI : VAᗮ.HasOrthogonalProjection := inferInstance
  haveI : VB.HasOrthogonalProjection := inferInstance
  haveI : VBᗮ.HasOrthogonalProjection := inferInstance
  let pA := VA.orthogonalProjectionOnto
  let qA := VAᗮ.orthogonalProjectionOnto
  let pB := VB.orthogonalProjectionOnto
  let qB := VBᗮ.orthogonalProjectionOnto
  let toF : A →ₗ[ℝ] B :=
    { toFun := fun y => ⟨((pA y : A) : Euc d), hUB (pA y).2⟩ + (ψ (qA y) : B)
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun r y => by
        apply Subtype.ext
        simp only [map_smul, Submodule.coe_add, Submodule.coe_smul, RingHom.id_apply, smul_add] }
  let invF : B →ₗ[ℝ] A :=
    { toFun := fun z => ⟨((pB z : B) : Euc d), hUA (pB z).2⟩ + (ψ.symm (qB z) : A)
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun r z => by
        apply Subtype.ext
        simp only [map_smul, Submodule.coe_add, Submodule.coe_smul, RingHom.id_apply, smul_add] }
  have hsplitA : ∀ y : A, (pA y : A) + (qA y : A) = y := fun y => by
    change (VA.orthogonalProjectionOnto y : A) + (VAᗮ.orthogonalProjectionOnto y : A) = y
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal]
    simp
  have hsplitB : ∀ z : B, (pB z : B) + (qB z : B) = z := fun z => by
    change (VB.orthogonalProjectionOnto z : B) + (VBᗮ.orthogonalProjectionOnto z : B) = z
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal]
    simp
  have hnorm_eq : ∀ y : A, ‖toF y‖ = ‖y‖ := by
    intro y
    have hy_split : y = (pA y : A) + (qA y : A) := (hsplitA y).symm
    have horth_y : inner ℝ (pA y : A) (qA y : A) = 0 :=
      (Submodule.mem_orthogonal VA _).mp (qA y).2 _ (pA y).2
    have horth_y' : inner ℝ (qA y : A) (pA y : A) = 0 := by rw [real_inner_comm, horth_y]
    have hy_sq : ‖y‖ ^ 2 = ‖pA y‖ ^ 2 + ‖qA y‖ ^ 2 := by
      conv_lhs => rw [hy_split]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth_y, horth_y', add_zero, zero_add, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      rfl
    have horth_ab : inner ℝ (⟨((pA y : A) : Euc d), hUB (pA y).2⟩ : B) (ψ (qA y) : B) = 0 :=
      (Submodule.mem_orthogonal VB _).mp (ψ (qA y)).2 _ (pA y).2
    have horth_ba : inner ℝ (ψ (qA y) : B) (⟨((pA y : A) : Euc d), hUB (pA y).2⟩ : B) = 0 := by
      rw [real_inner_comm, horth_ab]
    have hto_sq : ‖toF y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖(⟨((pA y : A) : Euc d), hUB (pA y).2⟩ : B) + (ψ (qA y) : B)‖ ^ 2 = ‖y‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth_ab, horth_ba, add_zero, zero_add, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hy_sq]
      have hna : ‖(⟨((pA y : A) : Euc d), hUB (pA y).2⟩ : B)‖ = ‖pA y‖ := rfl
      have hnb : ‖(ψ (qA y) : B)‖ = ‖qA y‖ := by
        change ‖ψ (qA y)‖ = ‖qA y‖; exact ψ.norm_map _
      rw [hna, hnb]
    nlinarith [norm_nonneg (toF y), norm_nonneg y]
  have hleft : Function.LeftInverse invF toF := by
    intro y
    let vB : VB := ⟨⟨((pA y : A) : Euc d), hUB (pA y).2⟩, (pA y).2⟩
    let wB : VBᗮ := ψ (qA y)
    have hto : toF y = (vB : B) + (wB : B) := rfl
    have hpa : pB (toF y) = vB := by
      rw [hto]; change VB.orthogonalProjectionOnto ((vB : B) + (wB : B)) = vB
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self vB,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr wB.2, add_zero]
    have hqb : qB (toF y) = wB := by
      rw [hto]; change VBᗮ.orthogonalProjectionOnto ((vB : B) + (wB : B)) = wB
      rw [map_add,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal VB vB.2),
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self wB]
    apply Subtype.ext
    change ((pB (toF y) : B) : Euc d) + ((ψ.symm (qB (toF y)) : A) : Euc d) = (y : Euc d)
    have hpa_val : ((pB (toF y) : B) : Euc d) = ((pA y : A) : Euc d) :=
      congrArg (fun t : VB => ((t : B) : Euc d)) hpa
    have hqb_val : ((ψ.symm (qB (toF y)) : A) : Euc d) = ((qA y : A) : Euc d) :=
      congrArg (fun t : VAᗮ => ((t : A) : Euc d))
        ((congrArg ψ.symm hqb).trans (ψ.symm_apply_apply (qA y)))
    rw [hpa_val, hqb_val]
    exact congrArg Subtype.val (hsplitA y)
  have hright : Function.RightInverse invF toF := by
    intro z
    let vA : VA := ⟨⟨((pB z : B) : Euc d), hUA (pB z).2⟩, (pB z).2⟩
    let wA : VAᗮ := ψ.symm (qB z)
    have hinv : invF z = (vA : A) + (wA : A) := rfl
    have hpa : pA (invF z) = vA := by
      rw [hinv]; change VA.orthogonalProjectionOnto ((vA : A) + (wA : A)) = vA
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self vA,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr wA.2, add_zero]
    have hqa : qA (invF z) = wA := by
      rw [hinv]; change VAᗮ.orthogonalProjectionOnto ((vA : A) + (wA : A)) = wA
      rw [map_add,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal VA vA.2),
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self wA]
    apply Subtype.ext
    change ((pA (invF z) : A) : Euc d) + ((ψ (qA (invF z)) : B) : Euc d) = (z : Euc d)
    have hpa_val : ((pA (invF z) : A) : Euc d) = ((pB z : B) : Euc d) :=
      congrArg (fun t : VA => ((t : A) : Euc d)) hpa
    have hqa_val : ((ψ (qA (invF z)) : B) : Euc d) = ((qB z : B) : Euc d) := by
      have h1 : ψ (qA (invF z)) = qB z := (congrArg ψ hqa).trans (ψ.apply_symm_apply (qB z))
      exact congrArg (fun t : VBᗮ => ((t : B) : Euc d)) h1
    rw [hpa_val, hqa_val]
    exact congrArg Subtype.val (hsplitB z)
  let Ψ : A ≃ₗᵢ[ℝ] B :=
    { toLinearEquiv := LinearEquiv.ofLinearMap toF invF (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := hnorm_eq }
  refine ⟨Ψ, fun y => ?_⟩
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hy_split : (y : Euc d) = ((pA y : A) : Euc d) + ((qA y : A) : Euc d) :=
    congrArg Subtype.val (hsplitA y).symm
  have hΨ_split : (Ψ y : Euc d) = ((pA y : A) : Euc d) + ((ψ (qA y) : B) : Euc d) := rfl
  have hdiff : (Ψ y : Euc d) - (y : Euc d) = ((ψ (qA y) : B) : Euc d) - ((qA y : A) : Euc d) := by
    rw [hΨ_split, hy_split]; abel
  rw [hdiff, inner_sub_right]
  have h1 : inner ℝ u ((ψ (qA y) : B) : Euc d) = 0 :=
    (Submodule.mem_orthogonal VB _).mp (ψ (qA y)).2 ⟨u, hUB hu⟩ hu
  have h2 : inner ℝ u ((qA y : A) : Euc d) = 0 :=
    (Submodule.mem_orthogonal VA _).mp (qA y).2 ⟨u, hUA hu⟩ hu
  rw [h1, h2, sub_zero]

/-- **Remark 3.8(a) (`ip:rem:wall-span-tube`, `proj_lift.tex:436–440`)**:
Low-rank wall-normal span Finite Convex-Partition inequality in **ALL dimensions `n ≥ 1` and ALL
codimensions `m = d - n ≥ 0`**:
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
  by_cases hd : d ≤ n + 4
  · exact fcp_codim_le4 hn hnd hd hpart P hP
  · have hm : n + 5 ≤ d := by omega
    set ℓ : ℕ := d - n - 4 with hℓ_def
    have hℓ_pos : 1 ≤ ℓ := by omega
    -- Helper: extract an `ℓ`-dimensional subspace inside any subspace `V` of `finrank ≥ ℓ`.
    have hexists_sub : ∀ V : Submodule ℝ (Euc d), ℓ ≤ Module.finrank ℝ V →
        ∃ W : Submodule ℝ (Euc d), W ≤ V ∧ Module.finrank ℝ W = ℓ := by
      intro V hV
      let bV := stdOrthonormalBasis ℝ V
      let f : Fin ℓ → Euc d := fun j => (bV ⟨j.val, lt_of_lt_of_le j.isLt hV⟩ : Euc d)
      refine ⟨Submodule.span ℝ (Set.range f), Submodule.span_le.mpr ?_, ?_⟩
      · rintro _ ⟨j, rfl⟩; exact (bV _).2
      · have hlin : LinearIndependent ℝ f := by
          have h1 : LinearIndependent ℝ (fun j : Fin ℓ => bV ⟨j.val, lt_of_lt_of_le j.isLt hV⟩) :=
            bV.toBasis.linearIndependent.comp (fun j : Fin ℓ => (⟨j.val, lt_of_lt_of_le j.isLt hV⟩ : Fin (Module.finrank ℝ V)))
              (fun j₁ j₂ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          exact h1.map' V.subtype (Submodule.ker_subtype V)
        rw [finrank_span_eq_card hlin, Fintype.card_fin]
    -- Fix one reference `W₀ ≤ Uᗮ` of dimension `ℓ`.
    have hUperp_dim : ℓ ≤ Module.finrank ℝ Uᗮ := by
      have h := Submodule.finrank_add_finrank_orthogonal U
      rw [finrank_euclideanSpace_fin] at h; omega
    obtain ⟨W₀, hW₀_le, hW₀_dim⟩ := hexists_sub Uᗮ hUperp_dim
    have hW₀perp_dim : Module.finrank ℝ W₀ᗮ = n + 4 := by
      have h := Submodule.finrank_add_finrank_orthogonal W₀
      rw [finrank_euclideanSpace_fin, hW₀_dim] at h; omega
    have hU_le_W₀perp : U ≤ W₀ᗮ :=
      le_trans (Submodule.le_orthogonal_orthogonal U) (Submodule.orthogonal_le hW₀_le)
    let e₀ : Euc (n + 4) ≃ₗᵢ[ℝ] W₀ᗮ :=
      ((stdOrthonormalBasis ℝ W₀ᗮ).reindex (finCongr hW₀perp_dim)).repr.symm
    let eW₀ : Euc ℓ ≃ₗᵢ[ℝ] W₀ :=
      ((stdOrthonormalBasis ℝ W₀).reindex (finCongr hW₀_dim)).repr.symm
    -- Pullback partition `E i := {x ∈ Euc (n + 4) | (e₀ x : Euc d) ∈ C i}` of `B^{n+4}`.
    let E : Fin M → Set (Euc (n + 4)) := fun i => {x : Euc (n + 4) | (e₀ x : Euc d) ∈ C i}
    have hpartE : IsFiniteConvexPartition (Metric.closedBall (0 : Euc (n + 4)) 1) E := by
      refine ⟨fun i => ?_, ?_, fun i j hne => ?_⟩
      · refine ⟨(hpart.1 i).1.preimage (continuous_subtype_val.comp e₀.continuous),
          (hpart.1 i).2.1.linear_preimage (W₀ᗮ.subtype.comp e₀.toLinearEquiv.toLinearMap), ?_⟩
        intro x hx
        have h1 := (hpart.1 i).2.2 hx
        simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        rwa [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x] at h1
      · ext x
        have hmem : (e₀ x : Euc d) ∈ (⋃ i : Fin M, C i) ↔
            (e₀ x : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by rw [hpart.2.1]
        simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        rw [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x] at hmem
        exact hmem
      · -- Null pairwise overlap in `Euc (n + 4)` by Fubini on `W₀ × W₀ᗮ` and `U`-cylindricity.
        let Φ : Euc ℓ × Euc (n + 4) → Euc d := fun q => (eW₀ q.1 : Euc d) + (e₀ q.2 : Euc d)
        have hmp := measurePreserving_volume_split (d := d) (by rw [hℓ_def]; omega) W₀ eW₀ e₀
        have hΦ_norm : ∀ q : Euc ℓ × Euc (n + 4), ‖Φ q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
          intro ⟨y, x⟩
          have horth : inner ℝ (eW₀ y : Euc d) (e₀ x : Euc d) = 0 :=
            (Submodule.mem_orthogonal W₀ _).mp (e₀ x).2 _ (eW₀ y).2
          have horth' : inner ℝ (e₀ x : Euc d) (eW₀ y : Euc d) = 0 := by rw [real_inner_comm, horth]
          change ‖(eW₀ y : Euc d) + (e₀ x : Euc d)‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            horth, horth', add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          change ‖eW₀ y‖ ^ 2 + ‖e₀ x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2
          rw [eW₀.norm_map, e₀.norm_map]
        have hball_null : volume ((E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1) = 0 := by
          let S : Set (Euc ℓ × Euc (n + 4)) :=
            {q | q.2 ∈ (E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1 ∧ ‖q.1‖ ≤ Real.sqrt (1 - ‖q.2‖ ^ 2)}
          have hS_sub : S ⊆ Φ ⁻¹' (C i ∩ C j) := by
            rintro ⟨y, x⟩ ⟨⟨⟨hxi, hxj⟩, hxball⟩, hy⟩
            have hxn : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
            have hx_ball : (e₀ x : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by
              simp only [Metric.mem_closedBall, dist_zero_right]
              rw [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x]; exact le_of_lt hxn
            have hΦ_ball : (e₀ x : Euc d) + (eW₀ y : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by
              rw [add_comm]
              simp only [Metric.mem_closedBall, dist_zero_right]
              have h1 : ‖y‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 := by
                have := Real.sq_sqrt (show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith [norm_nonneg x])
                nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - ‖x‖ ^ 2)]
              have h2 : ‖Φ (y, x)‖ ^ 2 ≤ 1 := by linarith [hΦ_norm (y, x)]
              nlinarith [norm_nonneg (Φ (y, x))]
            have hyU : (eW₀ y : Euc d) ∈ Uᗮ := hW₀_le (eW₀ y).2
            have hmem : (e₀ x : Euc d) + (eW₀ y : Euc d) ∈ C i ∩ C j :=
              ⟨(hU_cyl i _ hx_ball _ hyU hΦ_ball).mp hxi,
               (hU_cyl j _ hx_ball _ hyU hΦ_ball).mp hxj⟩
            change (eW₀ y : Euc d) + (e₀ x : Euc d) ∈ C i ∩ C j
            rwa [add_comm]
          have hS_meas : MeasurableSet S := by
            have h1 : MeasurableSet ((Set.univ : Set (Euc ℓ)) ×ˢ ((E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1)) :=
              MeasurableSet.univ.prod
                ((((hpart.1 i).1.preimage (continuous_subtype_val.comp e₀.continuous)).inter
                  ((hpart.1 j).1.preimage (continuous_subtype_val.comp e₀.continuous))).measurableSet.inter
                  Metric.isOpen_ball.measurableSet)
            have h2 : MeasurableSet {q : Euc ℓ × Euc (n + 4) | ‖q.1‖ ≤ Real.sqrt (1 - ‖q.2‖ ^ 2)} :=
              measurableSet_le (continuous_norm.comp continuous_fst).measurable
                (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).measurable
            have hS_eq : S =
                ((Set.univ : Set (Euc ℓ)) ×ˢ ((E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1)) ∩
                  {q : Euc ℓ × Euc (n + 4) | ‖q.1‖ ≤ Real.sqrt (1 - ‖q.2‖ ^ 2)} := by
              ext ⟨y, x⟩; simp [S]
            rw [hS_eq]
            exact h1.inter h2
          have hvolS : (volume.prod volume) S = 0 := by
            have hpre0 : (volume.prod volume) (Φ ⁻¹' (C i ∩ C j)) = 0 := by
              rw [hmp.measure_preimage (((hpart.1 i).1.inter (hpart.1 j).1).measurableSet.nullMeasurableSet)]
              exact hpart.2.2 i j hne
            exact measure_mono_null hS_sub hpre0
          let S' : Set (Euc (n + 4) × Euc ℓ) := Prod.swap ⁻¹' S
          have hS'_meas : MeasurableSet S' := hS_meas.preimage measurable_swap
          have hvolS' : (volume.prod volume) S' = 0 := by
            have hswap := Measure.measurePreserving_swap (μ := (volume : Measure (Euc (n + 4)))) (ν := (volume : Measure (Euc ℓ)))
            rw [hswap.measure_preimage hS_meas.nullMeasurableSet]
            exact hvolS
          rw [Measure.prod_apply hS'_meas] at hvolS'
          have hae0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS'_meas)).mp hvolS'
          have hsub_ae : (E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1 ⊆
              {x : Euc (n + 4) | volume (Prod.mk x ⁻¹' S') ≠ 0} := by
            intro x hx
            have hxn : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
            have hr_pos : 0 < Real.sqrt (1 - ‖x‖ ^ 2) :=
              Real.sqrt_pos.mpr (by nlinarith [norm_nonneg x])
            have hfib : Prod.mk x ⁻¹' S' = Metric.closedBall (0 : Euc ℓ) (Real.sqrt (1 - ‖x‖ ^ 2)) := by
              ext y
              simp only [S', S, mem_preimage, Prod.swap_prod_mk, mem_setOf_eq,
                Metric.mem_closedBall, dist_zero_right]
              exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
            change volume (Prod.mk x ⁻¹' S') ≠ 0
            rw [hfib, volume_closedBall_euc ℓ (le_of_lt hr_pos)]
            exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (omega_pos ℓ) (pow_pos hr_pos ℓ))
          exact measure_mono_null hsub_ae hae0
        have hsph_null : volume (Metric.sphere (0 : Euc (n + 4)) 1) = 0 :=
          Measure.addHaar_sphere volume (0 : Euc (n + 4)) 1
        have hcov_ij : E i ∩ E j ⊆
            ((E i ∩ E j) ∩ Metric.ball (0 : Euc (n + 4)) 1) ∪ Metric.sphere (0 : Euc (n + 4)) 1 := by
          intro x hx
          have h1 : ‖x‖ ≤ 1 := by
            have := (hpart.1 i).2.2 hx.1
            simp only [Metric.mem_closedBall, dist_zero_right] at this
            rwa [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x] at this
          rcases lt_or_eq_of_le h1 with hlt | heq
          · exact Or.inl ⟨hx, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
          · exact Or.inr (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
        exact measure_mono_null hcov_ij (measure_union_null hball_null hsph_null)
    -- For each cell `i`, choose `W_i ≤ (P i ⊔ U)ᗮ` of dimension `ℓ`, build an isometry
    -- `Ψ : W₀ᗮ ≃ₗᵢ[ℝ] W_iᗮ` fixing `U` pointwise, and pull `P i` back to `Q i ≤ Euc (n + 4)`.
    have hcell_Q : ∀ i : Fin M, ∃ Q : Submodule ℝ (Euc (n + 4)),
        Module.finrank ℝ Q = n ∧ maxParallelSection n Q (E i) ≤ maxParallelSection n (P i) (C i) := by
      intro i
      have hPU_perp_dim : ℓ ≤ Module.finrank ℝ (P i ⊔ U)ᗮ := by
        have h1 := Submodule.finrank_add_finrank_orthogonal (P i ⊔ U)
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq (P i) U
        rw [finrank_euclideanSpace_fin] at h1
        rw [hP i] at h2
        omega
      obtain ⟨Wi, hWi_le, hWi_dim⟩ := hexists_sub (P i ⊔ U)ᗮ hPU_perp_dim
      have hWi_perp_dim : Module.finrank ℝ Wiᗮ = n + 4 := by
        have h := Submodule.finrank_add_finrank_orthogonal Wi
        rw [finrank_euclideanSpace_fin, hWi_dim] at h; omega
      have hPU_le_Wiperp : P i ⊔ U ≤ Wiᗮ :=
        le_trans (Submodule.le_orthogonal_orthogonal (P i ⊔ U)) (Submodule.orthogonal_le hWi_le)
      have hP_le_Wiperp : P i ≤ Wiᗮ := le_trans le_sup_left hPU_le_Wiperp
      have hU_le_Wiperp : U ≤ Wiᗮ := le_trans le_sup_right hPU_le_Wiperp
      obtain ⟨Ψ, hΨ_diff⟩ :=
        exists_isometryFixingSubspace U W₀ᗮ Wiᗮ hU_le_W₀perp hU_le_Wiperp (by omega)
      let ei : Euc (n + 4) ≃ₗᵢ[ℝ] Wiᗮ := e₀.trans Ψ
      have hEi_eq : ∀ x : Euc (n + 4), x ∈ E i ↔ (ei x : Euc d) ∈ C i := by
        intro x
        by_cases hx1 : ‖x‖ ≤ 1
        · have hy_diff : (ei x : Euc d) - (e₀ x : Euc d) ∈ Uᗮ := hΨ_diff (e₀ x)
          have hball0 : (e₀ x : Euc d) ∈ Metric.closedBall (0 : Euc d) 1 := by
            simp only [Metric.mem_closedBall, dist_zero_right]
            rw [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x]; exact hx1
          have hballi : (e₀ x : Euc d) + ((ei x : Euc d) - (e₀ x : Euc d)) ∈
              Metric.closedBall (0 : Euc d) 1 := by
            rw [add_sub_cancel]
            simp only [Metric.mem_closedBall, dist_zero_right]
            rw [show ‖(ei x : Euc d)‖ = ‖x‖ from ei.norm_map x]; exact hx1
          have hiff := hU_cyl i (e₀ x : Euc d) hball0 _ hy_diff hballi
          rwa [add_sub_cancel] at hiff
        · have hnot0 : (e₀ x : Euc d) ∉ C i := fun h => by
            have := (hpart.1 i).2.2 h
            simp only [Metric.mem_closedBall, dist_zero_right] at this
            rw [show ‖(e₀ x : Euc d)‖ = ‖x‖ from e₀.norm_map x] at this
            exact hx1 this
          have hnoti : (ei x : Euc d) ∉ C i := fun h => by
            have := (hpart.1 i).2.2 h
            simp only [Metric.mem_closedBall, dist_zero_right] at this
            rw [show ‖(ei x : Euc d)‖ = ‖x‖ from ei.norm_map x] at this
            exact hx1 this
          exact iff_of_false hnot0 hnoti
      let Q : Submodule ℝ (Euc (n + 4)) := (P i).comap (Wiᗮ.subtype.comp ei.toLinearEquiv.toLinearMap)
      have hQ_dim : Module.finrank ℝ Q = n := by
        let φ : P i →ₗ[ℝ] Q :=
          { toFun := fun x => ⟨ei.symm ⟨x.1, hP_le_Wiperp x.2⟩, by
              change (ei (ei.symm ⟨x.1, hP_le_Wiperp x.2⟩) : Euc d) ∈ P i; simp [x.2]⟩
            map_add' := fun x y => by
              apply Subtype.ext; exact ei.symm.map_add ⟨x.1, hP_le_Wiperp x.2⟩ ⟨y.1, hP_le_Wiperp y.2⟩
            map_smul' := fun r x => by
              apply Subtype.ext; exact ei.symm.map_smul r ⟨x.1, hP_le_Wiperp x.2⟩ }
        let ψQ : Q →ₗ[ℝ] P i :=
          { toFun := fun q => ⟨(ei q.1 : Euc d), q.2⟩
            map_add' := fun _ _ => by apply Subtype.ext; simp
            map_smul' := fun _ _ => by apply Subtype.ext; simp }
        exact (LinearEquiv.ofLinearMap ψQ φ (by ext x; simp [φ, ψQ]) (by ext q; simp [φ, ψQ])).finrank_eq.trans (hP i)
      refine ⟨Q, hQ_dim, ?_⟩
      unfold maxParallelSection
      have hne : {v : ℝ | ∃ b : Euc (n + 4), b ∈ Qᗮ ∧
          v = (μHE[n] (E i ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨b, hbQ, rfl⟩
      have hebP : (ei b : Euc d) ∈ (P i)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hxP
        let q : Euc (n + 4) := ei.symm ⟨x, hP_le_Wiperp hxP⟩
        have hqQ : q ∈ Q := by change (ei q : Euc d) ∈ P i; simp [q, hxP]
        have h0 : inner ℝ q b = 0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hqQ
        calc
          inner ℝ x (ei b : Euc d) = inner ℝ (ei q : Euc d) (ei b : Euc d) := by simp [q]
          _ = inner ℝ q b := ei.inner_map_map q b
          _ = 0 := h0
      let g : Euc (n + 4) → Euc d := fun x => (ei x : Euc d)
      have hg : Isometry g := Isometry.of_dist_eq fun x₁ x₂ => by
        dsimp only [g]
        rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← map_sub]
        exact ei.norm_map (x₁ - x₂)
      have hsub : g '' (E i ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ⊆
          C i ∩ ((fun x => (ei b : Euc d) + x) '' (P i : Set (Euc d))) := by
        rintro _ ⟨z, ⟨hzE, x, hxQ, rfl⟩, rfl⟩
        exact ⟨(hEi_eq (b + x)).mp hzE, (ei x : Euc d), hxQ, by simp [g, map_add]⟩
      have hmu_le :
          μHE[n] (E i ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4))))) ≤
          μHE[n] (C i ∩ ((fun x => (ei b : Euc d) + x) '' (P i : Set (Euc d)))) := by
        calc
          μHE[n] (E i ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))
            = μHE[n] (g '' (E i ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))) := by
              simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
              rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
          _ ≤ μHE[n] (C i ∩ ((fun x => (ei b : Euc d) + x) '' (P i : Set (Euc d)))) :=
              measure_mono hsub
      have hfin : μHE[n] (C i ∩ ((fun x => (ei b : Euc d) + x) '' (P i : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega (P i) (hP i) (hpart.1 i).2.2 hebP)
          ENNReal.ofReal_lt_top)
      exact le_trans (ENNReal.toReal_mono hfin hmu_le)
        (le_csSup (bddAbove_maxParallelSection_of_subset (P i) (hP i) (hpart.1 i).2.2)
          ⟨(ei b : Euc d), hebP, rfl⟩)
    choose Q hQ_dim hQ_le using hcell_Q
    calc
      omega n ≤ ∑ i : Fin M, maxParallelSection n (Q i) (E i) := fcp_codim4 hn hpartE Q hQ_dim
      _ ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := Finset.sum_le_sum fun i _ => hQ_le i

end MSS251.ConicalFCP

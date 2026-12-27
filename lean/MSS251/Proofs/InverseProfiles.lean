/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.ConvexPartitions
public import MSS251.Upstream.BrunnMinkowski
public import MSS251.Proofs.RayFourthPow
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# MSS251.Proofs.InverseProfiles

Unconditional proof of the inverse radial profile inequality in codimension `4`
(`graph_capacity.tex:29–68`, eq. `gc:eq:profiles`) and its immediate consequences:
- `volume_second_diff_le_codim4`:
  `V_C(t + h) - 2 V_C(t) + V_C(t - h) ≤ π² A_P(C) h²` for every closed convex `C ⊆ B^{n+4}`
  and every `n`-plane `P` (`n ≥ 1`).
- `fcp_codim4` and `fcp_codim_le4`:
  Finite Convex-Partition inequality `∑_i A_{P_i}(C_i) ≥ ω_n` for EVERY finite convex partition
  of `B^d` (`n ≤ d ≤ n + 4`, `n ≥ 1`) and arbitrary `n`-planes `P_i`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.RayFourthPow

namespace MSS251.InverseProfiles

/-! ### Part 1: Euclidean Ball Volume Identities and Orthogonal Volume Split -/

lemma omega_add_two (n : ℕ) :
    omega (n + 2) * (((n : ℝ) + 2) / 2) = Real.pi * omega n := by
  unfold omega
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hpow : Real.sqrt Real.pi ^ (n + 2) = Real.pi * Real.sqrt Real.pi ^ n := by
    rw [pow_add, Real.sq_sqrt hpi, mul_comm]
  have hpos : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  have hgam : Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) =
      (((n : ℝ) + 2) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) := by
    have heq : (((n + 2 : ℕ) : ℝ) / 2 + 1) = ((n : ℝ) / 2 + 1) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one (ne_of_gt hpos)]
    congr 1; ring
  rw [hpow, hgam]
  have hne1 : (((n : ℝ) + 2) / 2) ≠ 0 := by positivity
  have hne2 : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hpos)
  field_simp

lemma omega_add_four (n : ℕ) :
    omega (n + 4) * (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2) = Real.pi ^ 2 * omega n := by
  have h1 := omega_add_two (n + 2)
  have h2 := omega_add_two n
  have hcast : ((n + 2 : ℕ) : ℝ) + 2 = (n : ℝ) + 4 := by push_cast; ring
  rw [hcast] at h1
  calc
    omega (n + 4) * (((n : ℝ) + 4) / 2) * (((n : ℝ) + 2) / 2)
      = (omega (n + 4) * (((n : ℝ) + 4) / 2)) * (((n : ℝ) + 2) / 2) := rfl
    _ = (Real.pi * omega (n + 2)) * (((n : ℝ) + 2) / 2) := by rw [h1]
    _ = Real.pi * (omega (n + 2) * (((n : ℝ) + 2) / 2)) := by ring
    _ = Real.pi * (Real.pi * omega n) := by rw [h2]
    _ = Real.pi ^ 2 * omega n := by ring

lemma omega_zero : omega 0 = 1 := by
  simp [omega]

lemma omega_four : omega 4 = Real.pi ^ 2 / 2 := by
  have h := omega_add_four 0
  rw [omega_zero] at h
  linarith

lemma volume_closedBall_euc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Euc n) r) = ENNReal.ofReal (omega n * r ^ n) := by
  cases n with
  | zero =>
    have hball : Metric.closedBall (0 : Euc 0) r = Set.univ := by
      ext x; simp [Metric.mem_closedBall, Subsingleton.elim x 0, hr]
    rw [hball, omega_zero, pow_zero, mul_one, ENNReal.ofReal_one]
    have he := PiLp.volume_preserving_toLp (Fin 0)
    rw [← he.measure_preimage (MeasurableSet.univ.nullMeasurableSet)]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
      Measure.pi_pi]
    simp
  | succ m =>
    rw [EuclideanSpace.volume_closedBall (Fin (m + 1)) 0 r]
    simp only [Fintype.card_fin, omega]
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _), mul_comm]

lemma volume_toSphere_univ_four :
    ((volume : Measure (Euc 4)).toSphere Set.univ).toReal = 2 * Real.pi ^ 2 := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, omega_eq_volume_ball 4,
    omega_four]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma measurePreserving_volume_split {n m d : ℕ} (hnm : n + m = d)
    (P : Submodule ℝ (Euc d)) (eP : Euc n ≃ₗᵢ[ℝ] P) (ePperp : Euc m ≃ₗᵢ[ℝ] Pᗮ) :
    MeasurePreserving (fun p : Euc n × Euc m => (eP p.1 : Euc d) + (ePperp p.2 : Euc d))
      (volume.prod volume) (volume : Measure (Euc d)) := by
  let splitMap : Euc n × Euc m → Euc d := fun p => (eP p.1 : Euc d) + (ePperp p.2 : Euc d)
  let Ψ : WithLp 2 (Euc n × Euc m) ≃ₗᵢ[ℝ] Euc d := by
    let L : WithLp 2 (Euc n × Euc m) →ₗ[ℝ] Euc d :=
      { toFun := fun q => (eP q.fst : Euc d) + (ePperp q.snd : Euc d)
        map_add' := fun x y => by
          change (eP (x.fst + y.fst) : Euc d) + (ePperp (x.snd + y.snd) : Euc d) = _
          simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun r x => by
          change (eP (r • x.fst) : Euc d) + (ePperp (r • x.snd) : Euc d) =
            r • ((eP x.fst : Euc d) + (ePperp x.snd : Euc d))
          rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add] }
    have hnorm : ∀ q : WithLp 2 (Euc n × Euc m), ‖L q‖ = ‖q‖ := by
      intro q
      have horth : inner ℝ (eP q.fst : Euc d) (ePperp q.snd : Euc d) = 0 :=
        (Submodule.mem_orthogonal P _).mp (ePperp q.snd).2 _ (eP q.fst).2
      have horth' : inner ℝ (ePperp q.snd : Euc d) (eP q.fst : Euc d) = 0 := by
        rw [real_inner_comm, horth]
      have hsq : ‖L q‖ ^ 2 = ‖q‖ ^ 2 := by
        change ‖(eP q.fst : Euc d) + (ePperp q.snd : Euc d)‖ ^ 2 = ‖q‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          horth, horth', add_zero, zero_add,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have hn1 : ‖(eP q.fst : Euc d)‖ = ‖q.fst‖ := eP.norm_map _
        have hn2 : ‖(ePperp q.snd : Euc d)‖ = ‖q.snd‖ := ePperp.norm_map _
        rw [hn1, hn2, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (L q), norm_nonneg q]
    have hinj : Function.Injective L := by
      intro z₁ z₂ heq
      have h0 : ‖L (z₁ - z₂)‖ = 0 := by rw [map_sub, heq, sub_self, norm_zero]
      rw [hnorm] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hfin : Module.finrank ℝ (WithLp 2 (Euc n × Euc m)) = Module.finrank ℝ (Euc d) := by
      have h1 : Module.finrank ℝ (WithLp 2 (Euc n × Euc m)) =
          Module.finrank ℝ (Euc n × Euc m) := (WithLp.linearEquiv 2 ℝ (Euc n × Euc m)).finrank_eq
      rw [h1, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, hnm]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
    exact { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, norm_map' := hnorm }
  exact Ψ.measurePreserving.comp (WithLp.volume_preserving_toLp (Euc n) (Euc m))

/-! ### Part 2: Parallel Section Bound, Superlevel Convexity (Brunn–Minkowski), and Compactness -/

private lemma muHE_image_isometry {n d : ℕ} {f : Euc n → Euc d} (hf : Isometry f)
    (s : Set (Euc n)) : μHE[n] (f '' s) = μHE[n] s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  rw [hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)) s]

private lemma bddAbove_sections_local {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (eP : Euc n ≃ₗᵢ[ℝ] P)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1) :
    BddAbove {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal} := by
  refine ⟨omega n, ?_⟩
  rintro v ⟨b, hb, rfl⟩
  let g : Euc n → Euc d := fun x => b + (eP x : Euc d)
  have hg : Isometry g := Isometry.of_dist_eq fun x₁ x₂ => by
    dsimp only [g]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub, ← map_sub]
    exact eP.norm_map (x₁ - x₂)
  have hsub : C ∩ ((fun x => b + x) '' (P : Set (Euc d))) ⊆
      g '' Metric.closedBall (0 : Euc n) 1 := by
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
    · simp only [Metric.mem_closedBall, dist_zero_right, eP.symm.norm_map]
      exact hxn
    · simp [g]
  have hvol_ball : μHE[n] (Metric.closedBall (0 : Euc n) 1) = ENNReal.ofReal (omega n) := by
    have hmu : (μHE[Module.finrank ℝ (Euc n)] : Measure (Euc n)) = volume :=
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    rw [finrank_euclideanSpace_fin] at hmu
    rw [hmu, volume_closedBall_euc n zero_le_one, one_pow, mul_one]
  have hle : μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) ≤ ENNReal.ofReal (omega n) := by
    calc
      μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))
        ≤ μHE[n] (g '' Metric.closedBall (0 : Euc n) 1) := measure_mono hsub
      _ = μHE[n] (Metric.closedBall (0 : Euc n) 1) := muHE_image_isometry hg _
      _ = ENNReal.ofReal (omega n) := hvol_ball
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto

lemma maxParallelSection_ge_slice_volume {n m d : ℕ}
    (P : Submodule ℝ (Euc d)) (eP : Euc n ≃ₗᵢ[ℝ] P) (ePperp : Euc m ≃ₗᵢ[ℝ] Pᗮ)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1) (y : Euc m) (u : ℝ) :
    (volume {x : Euc n | (eP x : Euc d) + (ePperp y : Euc d) ∈ C ∧ ‖x‖ ^ 2 ≤ u}).toReal ≤
      maxParallelSection n P C := by
  let b : Euc d := (ePperp y : Euc d)
  let g : Euc n → Euc d := fun x => b + (eP x : Euc d)
  have hg : Isometry g := Isometry.of_dist_eq fun x₁ x₂ => by
    dsimp only [g]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub, ← map_sub]
    exact eP.norm_map (x₁ - x₂)
  have hsub : g '' {x : Euc n | (eP x : Euc d) + b ∈ C ∧ ‖x‖ ^ 2 ≤ u} ⊆
      C ∩ ((fun x => b + x) '' (P : Set (Euc d))) := by
    rintro _ ⟨x, ⟨hxC, _⟩, rfl⟩
    refine ⟨?_, (eP x : Euc d), (eP x).2, rfl⟩
    simpa [g, add_comm] using hxC
  have hmu : (μHE[n] : Measure (Euc n)) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc n)
    rwa [finrank_euclideanSpace_fin] at h
  have hle_m : volume {x : Euc n | (eP x : Euc d) + b ∈ C ∧ ‖x‖ ^ 2 ≤ u} ≤
      μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) := by
    rw [← hmu, ← muHE_image_isometry hg]
    exact measure_mono hsub
  have hfin : μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) ≠ ⊤ := by
    have hsub2 : C ∩ ((fun x => b + x) '' (P : Set (Euc d))) ⊆
        g '' Metric.closedBall (0 : Euc n) 1 := by
      rintro z ⟨hzC, x, hxP, rfl⟩
      have hzn : ‖b + x‖ ≤ 1 := by
        have := hC hzC; simpa [Metric.mem_closedBall, dist_zero_right] using this
      have horth : inner ℝ x b = 0 := (Submodule.mem_orthogonal P _).mp (ePperp y).2 _ hxP
      have horth' : inner ℝ b x = 0 := by rw [real_inner_comm, horth]
      have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          add_comm b x, inner_add_left, inner_add_right, inner_add_right, horth, horth',
          add_zero, zero_add]
      have hxn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg (b + x), sq_nonneg ‖b‖]
      refine ⟨eP.symm ⟨x, hxP⟩, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right, eP.symm.norm_map]; exact hxn
      · simp [g]
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub2) ?_)
    rw [muHE_image_isometry hg, hmu, volume_closedBall_euc n zero_le_one]
    exact ENNReal.ofReal_lt_top
  have hto := ENNReal.toReal_mono hfin hle_m
  exact le_trans hto (le_csSup (bddAbove_sections_local P eP hC) ⟨b, (ePperp y).2, rfl⟩)

private lemma slice_subset_unitBall {n m d : ℕ}
    (P : Submodule ℝ (Euc d)) (eP : Euc n ≃ₗᵢ[ℝ] P) (ePperp : Euc m ≃ₗᵢ[ℝ] Pᗮ)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1)
    {x : Euc n} {y : Euc m} (hmem : (eP x : Euc d) + (ePperp y : Euc d) ∈ C) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
  have horth : inner ℝ (eP x : Euc d) (ePperp y : Euc d) = 0 :=
    (Submodule.mem_orthogonal P _).mp (ePperp y).2 _ (eP x).2
  have horth' : inner ℝ (ePperp y : Euc d) (eP x : Euc d) = 0 := by rw [real_inner_comm, horth]
  have hsq : ‖(eP x : Euc d) + (ePperp y : Euc d)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hn1 : ‖(eP x : Euc d)‖ = ‖x‖ := eP.norm_map x
    have hn2 : ‖(ePperp y : Euc d)‖ = ‖y‖ := ePperp.norm_map y
    rw [hn1, hn2]
  have hzn : ‖(eP x : Euc d) + (ePperp y : Euc d)‖ ≤ 1 := by
    have := hC hmem; simpa [Metric.mem_closedBall, dist_zero_right] using this
  nlinarith [norm_nonneg ((eP x : Euc d) + (ePperp y : Euc d))]

private lemma superlevel_slice_closed_compact_convex {n' m d : ℕ}
    (P : Submodule ℝ (Euc d)) (eP : Euc (n' + 1) ≃ₗᵢ[ℝ] P) (ePperp : Euc m ≃ₗᵢ[ℝ] Pᗮ)
    {C : Set (Euc d)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_ball : C ⊆ Metric.closedBall (0 : Euc d) 1) {s : ℝ} (hs : 0 < s) :
    let f : Euc m → ℝ → ℝ := fun y u =>
      (volume {x : Euc (n' + 1) | (eP x : Euc d) + (ePperp y : Euc d) ∈ C ∧ ‖x‖ ^ 2 ≤ u}).toReal
    let E_s : Set (Euc m × ℝ) := {q : Euc m × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ s ≤ f q.1 q.2}
    IsClosed E_s ∧ IsCompact E_s ∧ Convex ℝ E_s := by
  intro f E_s
  let B : Set (Euc (n' + 1)) := Metric.closedBall (0 : Euc (n' + 1)) 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B ≠ ⊤ := by
    rw [volume_closedBall_euc (n' + 1) zero_le_one]; exact ENNReal.ofReal_ne_top
  let μB : Measure (Euc (n' + 1)) := volume.restrict B
  haveI : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin.lt_top]⟩
  let A : Euc m → ℝ → Set (Euc (n' + 1)) := fun y u =>
    {x : Euc (n' + 1) | (eP x : Euc d) + (ePperp y : Euc d) ∈ C ∧ ‖x‖ ^ 2 ≤ u}
  have hA_sub_B : ∀ y u, A y u ⊆ B := fun y u x hx => by
    have h := slice_subset_unitBall P eP ePperp hC_ball hx.1
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
  have hA_closed : ∀ y u, IsClosed (A y u) := fun y u => by
    have hcont : Continuous (fun x : Euc (n' + 1) => (eP x : Euc d) + (ePperp y : Euc d)) :=
      (continuous_subtype_val.comp eP.continuous).add continuous_const
    exact (hC_closed.preimage hcont).inter (isClosed_le (continuous_norm.pow 2) continuous_const)
  have hvol_eq_μB : ∀ y u, volume (A y u) = μB (A y u) := fun y u => by
    rw [Measure.restrict_apply (hA_closed y u).measurableSet,
      inter_eq_left.mpr (hA_sub_B y u)]
  have hclosed : IsClosed E_s := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq q hseq_mem hseq_lim
    have hseq_y : Filter.Tendsto (fun k => (seq k).1) Filter.atTop (nhds q.1) :=
      continuous_fst.continuousAt.tendsto.comp hseq_lim
    have hseq_u : Filter.Tendsto (fun k => (seq k).2) Filter.atTop (nhds q.2) :=
      continuous_snd.continuousAt.tendsto.comp hseq_lim
    refine ⟨ge_of_tendsto' hseq_u fun k => (hseq_mem k).1,
      le_of_tendsto' hseq_u fun k => (hseq_mem k).2.1, ?_⟩
    -- Fatou on complement indicator in μB
    have hcomp_le : ∀ x : Euc (n' + 1),
        ((A q.1 q.2)ᶜ).indicator (1 : Euc (n' + 1) → ℝ≥0∞) x ≤
        Filter.liminf (fun k => ((A (seq k).1 (seq k).2)ᶜ).indicator (1 : Euc (n' + 1) → ℝ≥0∞) x)
          Filter.atTop := by
      intro x
      by_cases hx : x ∈ A q.1 q.2
      · simp [hx]
      · have hopen_set : IsOpen {p : Euc m × ℝ | (eP x : Euc d) + (ePperp p.1 : Euc d) ∉ C ∨
            p.2 < ‖x‖ ^ 2} := by
          have h1 : IsOpen {p : Euc m × ℝ | (eP x : Euc d) + (ePperp p.1 : Euc d) ∉ C} :=
            hC_closed.isOpen_compl.preimage
              (continuous_const.add ((continuous_subtype_val.comp ePperp.continuous).comp continuous_fst))
          have h2 : IsOpen {p : Euc m × ℝ | p.2 < ‖x‖ ^ 2} :=
            isOpen_lt continuous_snd continuous_const
          exact h1.union h2
        have hq_mem : q ∈ {p : Euc m × ℝ | (eP x : Euc d) + (ePperp p.1 : Euc d) ∉ C ∨
            p.2 < ‖x‖ ^ 2} := by
          simp only [A, mem_setOf_eq, not_and_or, not_le] at hx
          exact hx
        have hev := hseq_lim.eventually (hopen_set.mem_nhds hq_mem)
        have hev1 : ∀ᶠ (k : ℕ) in Filter.atTop,
            ((A (seq k).1 (seq k).2)ᶜ).indicator (1 : Euc (n' + 1) → ℝ≥0∞) x = 1 :=
          hev.mono fun k hk => by
            have hxnot : x ∉ A (seq k).1 (seq k).2 := by
              rintro ⟨h1, h2⟩
              rcases hk with h1' | h2'
              · exact h1' h1
              · linarith
            exact indicator_of_mem hxnot 1
        rw [indicator_of_mem (show x ∈ (A q.1 q.2)ᶜ from hx), Pi.one_apply,
          Filter.liminf_congr hev1, Filter.liminf_const]
    have hcompl_eq : ∀ y u,
        ∫⁻ x, ((A y u)ᶜ).indicator (1 : Euc (n' + 1) → ℝ≥0∞) x ∂μB = μB univ - μB (A y u) :=
      fun y u => by
        rw [lintegral_indicator_one (hA_closed y u).measurableSet.compl,
          measure_compl (hA_closed y u).measurableSet (measure_ne_top μB _)]
    have hfat := MeasureTheory.lintegral_liminf_le (μ := μB) (u := Filter.atTop)
      (f := fun (k : ℕ) (x : Euc (n' + 1)) =>
        ((A (seq k).1 (seq k).2)ᶜ).indicator (1 : Euc (n' + 1) → ℝ≥0∞) x)
      (fun k => measurable_const.indicator (hA_closed (seq k).1 (seq k).2).measurableSet.compl)
    have h1 : μB univ - μB (A q.1 q.2) ≤
        Filter.liminf (fun k => μB univ - μB (A (seq k).1 (seq k).2)) Filter.atTop := by
      calc
        μB univ - μB (A q.1 q.2)
          = ∫⁻ x, ((A q.1 q.2)ᶜ).indicator 1 x ∂μB := (hcompl_eq q.1 q.2).symm
        _ ≤ ∫⁻ x, Filter.liminf (fun k => ((A (seq k).1 (seq k).2)ᶜ).indicator 1 x) Filter.atTop ∂μB :=
          lintegral_mono hcomp_le
        _ ≤ Filter.liminf (fun k => ∫⁻ x, ((A (seq k).1 (seq k).2)ᶜ).indicator 1 x ∂μB) Filter.atTop :=
          hfat
        _ = Filter.liminf (fun k => μB univ - μB (A (seq k).1 (seq k).2)) Filter.atTop := by
          simp_rw [hcompl_eq]
    have hs_le_seq : ∀ k, ENNReal.ofReal s ≤ μB (A (seq k).1 (seq k).2) := fun k => by
      have hfk := (hseq_mem k).2.2
      rw [← hvol_eq_μB]
      have hne : volume (A (seq k).1 (seq k).2) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (hA_sub_B _ _)) hB_fin.lt_top)
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hfk
    have h1_le : μB univ - μB (A q.1 q.2) ≤ μB univ - ENNReal.ofReal s := by
      calc
        μB univ - μB (A q.1 q.2)
          ≤ Filter.liminf (fun k => μB univ - μB (A (seq k).1 (seq k).2)) Filter.atTop := h1
        _ ≤ Filter.liminf (fun _ => μB univ - ENNReal.ofReal s) Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k =>
            tsub_le_tsub_left (hs_le_seq k) _)
        _ = μB univ - ENNReal.ofReal s := Filter.liminf_const _
    have hs_le_univ : ENNReal.ofReal s ≤ μB univ :=
      le_trans (hs_le_seq 0) (measure_mono (subset_univ _))
    have hq_le_univ : μB (A q.1 q.2) ≤ μB univ := measure_mono (subset_univ _)
    have hμB_ne : μB univ ≠ ⊤ := measure_ne_top μB univ
    have hres_enn : ENNReal.ofReal s ≤ μB (A q.1 q.2) := by
      have h' : μB (A q.1 q.2) + (μB univ - μB (A q.1 q.2)) ≤
          μB (A q.1 q.2) + (μB univ - ENNReal.ofReal s) := add_le_add_right h1_le (μB (A q.1 q.2))
      rw [add_tsub_cancel_of_le hq_le_univ] at h'
      have h'' : μB univ + ENNReal.ofReal s ≤
          μB (A q.1 q.2) + (μB univ - ENNReal.ofReal s) + ENNReal.ofReal s :=
        add_le_add_left h' (ENNReal.ofReal s)
      rw [add_assoc, tsub_add_cancel_of_le hs_le_univ] at h''
      exact ENNReal.le_of_add_le_add_right hμB_ne (by rwa [add_comm (μB univ)] at h'')
    rw [← hvol_eq_μB] at hres_enn
    have hne_q : volume (A q.1 q.2) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (hA_sub_B _ _)) hB_fin.lt_top)
    have hto := ENNReal.toReal_mono hne_q hres_enn
    rwa [ENNReal.toReal_ofReal (le_of_lt hs)] at hto
  have hcompact : IsCompact E_s := by
    have hsub : E_s ⊆ Metric.closedBall (0 : Euc m) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rintro ⟨y, u⟩ ⟨hu0, hu1, hfs⟩
      refine ⟨?_, hu0, hu1⟩
      have hne : (A y u).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hf0 : f y u = 0 := by simp [f, A, hempty]
        linarith
      obtain ⟨x, hx⟩ := hne
      have hsq := slice_subset_unitBall P eP ePperp hC_ball hx.1
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg y, sq_nonneg ‖x‖]
    exact ((isCompact_closedBall (0 : Euc m) 1).prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ E_s := by
    rintro ⟨y₁, u₁⟩ ⟨hu₁0, hu₁1, hf₁⟩ ⟨y₂, u₂⟩ ⟨hu₂0, hu₂1, hf₂⟩ a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hu₁0) (mul_nonneg hb hu₂0), ?_, ?_⟩
    · change a * u₁ + b * u₂ ≤ 1
      nlinarith
    · change s ≤ f (a • y₁ + b • y₂) (a * u₁ + b * u₂)
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hf₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hf₁
        · have hA₁_ne : (A y₁ u₁).Nonempty := by
            by_contra he; rw [not_nonempty_iff_eq_empty] at he
            have : f y₁ u₁ = 0 := by simp [f, A, he]
            linarith
          have hA₂_ne : (A y₂ u₂).Nonempty := by
            by_contra he; rw [not_nonempty_iff_eq_empty] at he
            have : f y₂ u₂ = 0 := by simp [f, A, he]
            linarith
          have hA₁_comp : IsCompact (A y₁ u₁) :=
            (isCompact_closedBall (0 : Euc (n' + 1)) 1).of_isClosed_subset (hA_closed y₁ u₁) (hA_sub_B y₁ u₁)
          have hA₂_comp : IsCompact (A y₂ u₂) :=
            (isCompact_closedBall (0 : Euc (n' + 1)) 1).of_isClosed_subset (hA_closed y₂ u₂) (hA_sub_B y₂ u₂)
          have hsum_comp : IsCompact (a • A y₁ u₁ + b • A y₂ u₂) :=
            (hA₁_comp.smul a).add (hA₂_comp.smul b)
          have hsum_sub : a • A y₁ u₁ + b • A y₂ u₂ ⊆ A (a • y₁ + b • y₂) (a * u₁ + b * u₂) := by
            rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · have hlin : (eP (a • x₁ + b • x₂) : Euc d) + (ePperp (a • y₁ + b • y₂) : Euc d) =
                  a • ((eP x₁ : Euc d) + (ePperp y₁ : Euc d)) +
                  b • ((eP x₂ : Euc d) + (ePperp y₂ : Euc d)) := by
                rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
                  Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
                  Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
                module
              rw [hlin]
              exact hC_conv hx₁.1 hx₂.1 ha hb hab
            · have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ := by
                calc
                  ‖a • x₁ + b • x₂‖ ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
                  _ = a * ‖x₁‖ + b * ‖x₂‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
              have hsq1 : ‖a • x₁ + b • x₂‖ ^ 2 ≤ (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
              have hsq2 : (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 := by
                have hdiff : a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 =
                    a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by
                  have hb' : b = 1 - a := by linarith
                  rw [hb']; ring
                have hnn : 0 ≤ a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by positivity
                linarith
              nlinarith [hx₁.2, hx₂.2]
          have hbm := brunn_minkowski_euclideanSpace (d := n')
            (hA₁_ne.smul_set) (hA₁_comp.smul a).measurableSet
            (hA₂_ne.smul_set) (hA₂_comp.smul b).measurableSet
            hsum_comp.measurableSet
          have hdim : Module.finrank ℝ (Euc (n' + 1)) = n' + 1 := finrank_euclideanSpace_fin
          have hvol_a : volume (a • A y₁ u₁) = ENNReal.ofReal (a ^ (n' + 1)) * volume (A y₁ u₁) := by
            rw [Measure.addHaar_smul volume a (A y₁ u₁), hdim, abs_of_pos (pow_pos ha_pos _)]
          have hvol_b : volume (b • A y₂ u₂) = ENNReal.ofReal (b ^ (n' + 1)) * volume (A y₂ u₂) := by
            rw [Measure.addHaar_smul volume b (A y₂ u₂), hdim, abs_of_pos (pow_pos hb_pos _)]
          have hexp_pos : (0 : ℝ) < ((n' : ℝ) + 1)⁻¹ := by positivity
          have hpow_a : (ENNReal.ofReal (a ^ (n' + 1))) ^ ((n' : ℝ) + 1)⁻¹ = ENNReal.ofReal a := by
            rw [ENNReal.ofReal_rpow_of_pos (pow_pos ha_pos _)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
            have hne : ((n' : ℝ) + 1) ≠ 0 := by positivity
            have h1 : ((n' + 1 : ℕ) : ℝ) * ((n' : ℝ) + 1)⁻¹ = 1 := by push_cast; field_simp
            rw [h1, Real.rpow_one]
          have hpow_b : (ENNReal.ofReal (b ^ (n' + 1))) ^ ((n' : ℝ) + 1)⁻¹ = ENNReal.ofReal b := by
            rw [ENNReal.ofReal_rpow_of_pos (pow_pos hb_pos _)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
            have hne : ((n' : ℝ) + 1) ≠ 0 := by positivity
            have h1 : ((n' + 1 : ℕ) : ℝ) * ((n' : ℝ) + 1)⁻¹ = 1 := by push_cast; field_simp
            rw [h1, Real.rpow_one]
          have hv1 : ENNReal.ofReal s ≤ volume (A y₁ u₁) := by
            have hne : volume (A y₁ u₁) ≠ ⊤ :=
              ne_of_lt (lt_of_le_of_lt (measure_mono (hA_sub_B _ _)) hB_fin.lt_top)
            rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hf₁
          have hv2 : ENNReal.ofReal s ≤ volume (A y₂ u₂) := by
            have hne : volume (A y₂ u₂) ≠ ⊤ :=
              ne_of_lt (lt_of_le_of_lt (measure_mono (hA_sub_B _ _)) hB_fin.lt_top)
            rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hf₂
          have hle_rpow : (ENNReal.ofReal s) ^ ((n' : ℝ) + 1)⁻¹ ≤
              (volume (A (a • y₁ + b • y₂) (a * u₁ + b * u₂))) ^ ((n' : ℝ) + 1)⁻¹ := by
            calc
              (ENNReal.ofReal s) ^ ((n' : ℝ) + 1)⁻¹
                = (ENNReal.ofReal a + ENNReal.ofReal b) * (ENNReal.ofReal s) ^ ((n' : ℝ) + 1)⁻¹ := by
                  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
              _ = ENNReal.ofReal a * (ENNReal.ofReal s) ^ ((n' : ℝ) + 1)⁻¹ +
                  ENNReal.ofReal b * (ENNReal.ofReal s) ^ ((n' : ℝ) + 1)⁻¹ := add_mul _ _ _
              _ ≤ ENNReal.ofReal a * (volume (A y₁ u₁)) ^ ((n' : ℝ) + 1)⁻¹ +
                  ENNReal.ofReal b * (volume (A y₂ u₂)) ^ ((n' : ℝ) + 1)⁻¹ := by
                  gcongr
              _ = (volume (a • A y₁ u₁)) ^ ((n' : ℝ) + 1)⁻¹ +
                  (volume (b • A y₂ u₂)) ^ ((n' : ℝ) + 1)⁻¹ := by
                  rw [hvol_a, hvol_b, ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hexp_pos),
                    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hexp_pos), hpow_a, hpow_b]
              _ ≤ (volume (a • A y₁ u₁ + b • A y₂ u₂)) ^ ((n' : ℝ) + 1)⁻¹ := hbm
              _ ≤ (volume (A (a • y₁ + b • y₂) (a * u₁ + b * u₂))) ^ ((n' : ℝ) + 1)⁻¹ := by
                  gcongr
          have hvol_ge : ENNReal.ofReal s ≤ volume (A (a • y₁ + b • y₂) (a * u₁ + b * u₂)) := by
            have hpow := ENNReal.rpow_le_rpow hle_rpow (show (0 : ℝ) ≤ (n' : ℝ) + 1 by positivity)
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              inv_mul_cancel₀ (by positivity : ((n' : ℝ) + 1) ≠ 0),
              ENNReal.rpow_one, ENNReal.rpow_one] at hpow
            exact hpow
          have hne_c : volume (A (a • y₁ + b • y₂) (a * u₁ + b * u₂)) ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (measure_mono (hA_sub_B _ _)) hB_fin.lt_top)
          have hto := ENNReal.toReal_mono hne_c hvol_ge
          rwa [ENNReal.toReal_ofReal (le_of_lt hs)] at hto
  exact ⟨hclosed, hcompact, hconv⟩

/-! ### Part 3: Polar Integration in `Euc 4` and Second-Difference Bound -/

private lemma volumeIoiPow_sandwich (k : ℕ) {S : Set (Ioi (0 : ℝ))} {r : ℝ} (hr : 0 ≤ r)
    (hlo : ∀ x : Ioi (0 : ℝ), x.1 < r → x ∈ S)
    (hhi : ∀ x : Ioi (0 : ℝ), x ∈ S → x.1 ≤ r) :
    Measure.volumeIoiPow k S = ENNReal.ofReal (r ^ (k + 1) / (k + 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hsub : S = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have h1 := hhi x hx
      linarith [x.2.out]
    rw [hsub, measure_empty, zero_pow (Nat.succ_ne_zero k), zero_div, ENNReal.ofReal_zero]
  · let r' : Ioi (0 : ℝ) := ⟨r, hr_pos⟩
    have hsub1 : Iio r' ⊆ S := fun x hx => hlo x hx
    have hsub2 : S ⊆ Iic r' := fun x hx => hhi x hx
    have hsing : Measure.volumeIoiPow k ({r'} : Set (Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton r')]
      have hmeas0 : (Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume) {r'} = 0 := by
        rw [comap_subtype_coe_apply measurableSet_Ioi volume {r'}, Set.image_singleton,
          Real.volume_singleton]
      exact setLIntegral_measure_zero _ _ hmeas0
    have hIic : Measure.volumeIoiPow k (Iic r') = Measure.volumeIoiPow k (Iio r') := by
      have hunion : Iic r' = Iio r' ∪ {r'} := (Iio_union_right (a := r')).symm
      rw [hunion]
      exact le_antisymm (le_trans (measure_union_le _ _) (by rw [hsing, add_zero]))
        (measure_mono subset_union_left)
    have h1 : Measure.volumeIoiPow k (Iio r') ≤ Measure.volumeIoiPow k S := measure_mono hsub1
    have h2 : Measure.volumeIoiPow k S ≤ Measure.volumeIoiPow k (Iio r') := by
      rw [← hIic]; exact measure_mono hsub2
    rw [le_antisymm h2 h1, Measure.volumeIoiPow_apply_Iio]

private lemma sublevel_second_diff_le_pi_sq
    {E : Set (Euc 4 × ℝ)} (hE_closed : IsClosed E) (hE_comp : IsCompact E) (hE_conv : Convex ℝ E)
    (hE_sub : E ⊆ Metric.closedBall (0 : Euc 4) 1 ×ˢ Icc (0 : ℝ) 1)
    (t : ℝ) {h : ℝ} (hh : 0 < h) :
    let S : ℝ → Set (Euc 4) := fun τ => {y : Euc 4 | ∃ u : ℝ, (y, u) ∈ E ∧ ‖y‖ ^ 2 + u ≤ τ}
    (volume (S (t + h))).toReal - 2 * (volume (S t)).toReal + (volume (S (t - h))).toReal ≤
      Real.pi ^ 2 * h ^ 2 := by
  intro S
  by_cases hE_ne : E.Nonempty
  · have hcont : Continuous (fun q : Euc 4 × ℝ => ‖q.1‖ ^ 2 + q.2) :=
      ((continuous_norm.comp continuous_fst).pow 2).add continuous_snd
    obtain ⟨⟨y₀, u₀⟩, hyu₀_mem, hyu₀_min⟩ := hE_comp.exists_isMinOn hE_ne hcont.continuousOn
    let a : ℝ := ‖y₀‖ ^ 2 + u₀
    let G : Metric.sphere (0 : Euc 4) 1 → Set (ℝ × ℝ) := fun θ =>
      {p : ℝ × ℝ | 0 ≤ p.1 ∧
        (y₀ + p.1 • (θ : Euc 4), p.2 - 2 * p.1 * inner ℝ y₀ (θ : Euc 4) + u₀) ∈ E}
    have hG_props : ∀ θ : Metric.sphere (0 : Euc 4) 1,
        IsClosed (G θ) ∧ Convex ℝ (G θ) ∧ ((0 : ℝ), (0 : ℝ)) ∈ G θ ∧
        (∀ p ∈ G θ, 0 ≤ p.1) ∧ (∀ p ∈ G θ, -(p.1 ^ 2) ≤ p.2) := by
      intro θ
      let φ : ℝ × ℝ → Euc 4 × ℝ := fun p =>
        (y₀ + p.1 • (θ : Euc 4), p.2 - 2 * p.1 * inner ℝ y₀ (θ : Euc 4) + u₀)
      have hφ_cont : Continuous φ :=
        (continuous_const.add (continuous_fst.smul continuous_const)).prodMk
          (((continuous_snd.sub ((continuous_fst.const_mul 2).mul continuous_const)).add continuous_const))
      have hG_cl : IsClosed (G θ) :=
        (isClosed_le continuous_const continuous_fst).inter (hE_closed.preimage hφ_cont)
      have hG_cv : Convex ℝ (G θ) := by
        rintro ⟨r₁, w₁⟩ ⟨hr₁, h₁⟩ ⟨r₂, w₂⟩ ⟨hr₂, h₂⟩ c₁ c₂ hc₁ hc₂ hc12
        refine ⟨add_nonneg (mul_nonneg hc₁ hr₁) (mul_nonneg hc₂ hr₂), ?_⟩
        have hlin : φ (c₁ • (r₁, w₁) + c₂ • (r₂, w₂)) = c₁ • φ (r₁, w₁) + c₂ • φ (r₂, w₂) := by
          ext
          · change (y₀ + (c₁ * r₁ + c₂ * r₂) • (θ : Euc 4)) _ =
              (c₁ • (y₀ + r₁ • (θ : Euc 4)) + c₂ • (y₀ + r₂ • (θ : Euc 4))) _
            have hv : y₀ + (c₁ * r₁ + c₂ * r₂) • (θ : Euc 4) =
                c₁ • (y₀ + r₁ • (θ : Euc 4)) + c₂ • (y₀ + r₂ • (θ : Euc 4)) := by
              rw [smul_add, smul_add, smul_smul, smul_smul]
              calc
                y₀ + (c₁ * r₁ + c₂ * r₂) • (θ : Euc 4)
                  = (c₁ + c₂) • y₀ + (c₁ * r₁ + c₂ * r₂) • (θ : Euc 4) := by rw [hc12, one_smul]
                _ = c₁ • y₀ + c₂ • y₀ + ((c₁ * r₁) • (θ : Euc 4) + (c₂ * r₂) • (θ : Euc 4)) := by
                  rw [add_smul, add_smul]
                _ = c₁ • y₀ + (c₁ * r₁) • (θ : Euc 4) + (c₂ • y₀ + (c₂ * r₂) • (θ : Euc 4)) := by abel
            rw [hv]
          · change (c₁ * w₁ + c₂ * w₂) - 2 * (c₁ * r₁ + c₂ * r₂) * inner ℝ y₀ (θ : Euc 4) + u₀ =
              c₁ * (w₁ - 2 * r₁ * inner ℝ y₀ (θ : Euc 4) + u₀) +
              c₂ * (w₂ - 2 * r₂ * inner ℝ y₀ (θ : Euc 4) + u₀)
            have : u₀ = (c₁ + c₂) * u₀ := by rw [hc12, one_mul]
            nlinarith
        change φ (c₁ • (r₁, w₁) + c₂ • (r₂, w₂)) ∈ E
        rw [hlin]
        exact hE_conv h₁ h₂ hc₁ hc₂ hc12
      have hG_0 : ((0 : ℝ), (0 : ℝ)) ∈ G θ := by
        refine ⟨le_rfl, ?_⟩
        simpa [G] using hyu₀_mem
      have hG_min : ∀ p ∈ G θ, -(p.1 ^ 2) ≤ p.2 := by
        rintro ⟨r, w⟩ ⟨_, hmem⟩
        have hmin := hyu₀_min hmem
        have hθn : ‖(θ : Euc 4)‖ = 1 := by simpa using θ.2
        have hsq : ‖y₀ + r • (θ : Euc 4)‖ ^ 2 =
            ‖y₀‖ ^ 2 + 2 * r * inner ℝ y₀ (θ : Euc 4) + r ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_comm (θ : Euc 4) y₀,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθn]
          ring
        change ‖y₀‖ ^ 2 + u₀ ≤ ‖y₀ + r • (θ : Euc 4)‖ ^ 2 + (w - 2 * r * inner ℝ y₀ (θ : Euc 4) + u₀) at hmin
        linarith
      exact ⟨hG_cl, hG_cv, hG_0, fun p hp => hp.1, hG_min⟩
    -- Polar volume identity for every τ
    have hvol_polar : ∀ τ : ℝ,
        volume (S τ) = ∫⁻ θ : Metric.sphere (0 : Euc 4) 1,
          ENNReal.ofReal ((rayRadius a (G θ) τ) ^ 4 / 4) ∂(volume : Measure (Euc 4)).toSphere := by
      intro τ
      -- First show S τ is closed (continuous image of compact closed subset of E)
      have hS_comp : IsCompact (S τ) := by
        have hsub : IsClosed {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} :=
          hE_closed.inter (isClosed_le hcont continuous_const)
        have hcomp_q : IsCompact {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} :=
          hE_comp.of_isClosed_subset hsub (fun _ h => h.1)
        have himg : Prod.fst '' {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} = S τ := by
          ext y; simp [S]
        rw [← himg]
        exact hcomp_q.image continuous_fst
      have hS_meas : MeasurableSet (S τ) := hS_comp.measurableSet
      let T : Set (Euc 4) := (fun z => y₀ + z) ⁻¹' S τ
      have hT_meas : MeasurableSet T := hS_meas.preimage (continuous_const.add continuous_id).measurable
      have hvol_T : volume (S τ) = volume T := by
        have h := MeasureTheory.measure_preimage_add (volume : Measure (Euc 4)) y₀ (S τ)
        exact h.symm
      rw [hvol_T]
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (Euc 4)))
      let H := homeomorphUnitSphereProd (Euc 4)
      let T0 : Set {z : Euc 4 // z ≠ 0} := Subtype.val ⁻¹' T
      have hT0_meas : MeasurableSet T0 := hT_meas.preimage continuous_subtype_val.measurable
      have hvol_T0 : volume T = ((volume : Measure (Euc 4)).comap Subtype.val) T0 := by
        have hmeas_img : ∀ s : Set {z : Euc 4 // z ≠ 0}, MeasurableSet s →
            MeasurableSet (Subtype.val '' s) :=
          fun s hs => (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image.mpr hs
        rw [Measure.comap_apply Subtype.val Subtype.val_injective hmeas_img volume hT0_meas]
        have heq : Subtype.val '' T0 = T \ {0} := by
          ext z; simp [T0, mem_diff, mem_singleton_iff]
        rw [heq, measure_diff_null (measure_singleton 0)]
      have hprod_eq : ((volume : Measure (Euc 4)).comap Subtype.val) T0 =
          ((volume : Measure (Euc 4)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc 4) - 1)))
            (H '' T0) := by
        have h1 := hmp.measure_preimage (H.measurableEmbedding.measurableSet_image.mpr hT0_meas).nullMeasurableSet
        have hpre : (homeomorphUnitSphereProd (Euc 4)) ⁻¹' (H '' T0) = T0 := H.preimage_image T0
        rw [hpre] at h1
        exact h1
      rw [hvol_T0, hprod_eq,
        Measure.prod_apply (H.measurableEmbedding.measurableSet_image.mpr hT0_meas),
        finrank_euclideanSpace_fin]
      refine lintegral_congr fun θ => ?_
      obtain ⟨hG_cl, hG_cv, hG_0, hG_r0, hG_min⟩ := hG_props θ
      have hρ_nn : 0 ≤ rayRadius a (G θ) τ := rayRadius_nonneg hG_cv hG_0 hG_r0 hG_min τ
      have hmem_iff : ∀ r : Ioi (0 : ℝ), r ∈ Prod.mk θ ⁻¹' (H '' T0) ↔
          ∃ w : ℝ, (r.1, w) ∈ G θ ∧ a + r.1 ^ 2 + w ≤ τ := by
        intro r
        have hinv : H.symm (θ, r) = ⟨r.1 • (θ : Euc 4), smul_ne_zero (ne_of_gt r.2.out) (by
            intro h0; have := θ.2; rw [h0] at this; simp at this)⟩ := by
          apply Subtype.ext
          simp [H, homeomorphUnitSphereProd_symm_apply_coe]
        have hiff1 : r ∈ Prod.mk θ ⁻¹' (H '' T0) ↔ H.symm (θ, r) ∈ T0 := by
          simp only [mem_preimage, mem_image]
          constructor
          · rintro ⟨x, hx, hHx⟩
            have : x = H.symm (θ, r) := by rw [← hHx, H.symm_apply_apply]
            rwa [← this]
          · intro h
            exact ⟨H.symm (θ, r), h, H.apply_symm_apply (θ, r)⟩
        rw [hiff1, hinv]
        change y₀ + r.1 • (θ : Euc 4) ∈ S τ ↔ ∃ w : ℝ, (r.1, w) ∈ G θ ∧ a + r.1 ^ 2 + w ≤ τ
        have hθn : ‖(θ : Euc 4)‖ = 1 := by simpa using θ.2
        have hsq : ‖y₀ + r.1 • (θ : Euc 4)‖ ^ 2 =
            ‖y₀‖ ^ 2 + 2 * r.1 * inner ℝ y₀ (θ : Euc 4) + r.1 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_comm (θ : Euc 4) y₀,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθn]
          ring
        constructor
        · rintro ⟨u, huE, hle⟩
          refine ⟨u + 2 * r.1 * inner ℝ y₀ (θ : Euc 4) - u₀, ⟨le_of_lt r.2.out, ?_⟩, ?_⟩
          · convert huE using 2; ring
          · dsimp only [a]; linarith
        · rintro ⟨w, ⟨_, hwE⟩, hle⟩
          exact ⟨w - 2 * r.1 * inner ℝ y₀ (θ : Euc 4) + u₀, hwE, by dsimp only [a] at hle; linarith⟩
      have hs := volumeIoiPow_sandwich 3 hρ_nn (S := Prod.mk θ ⁻¹' (H '' T0)) ?_ ?_
      · convert hs using 2; norm_num
      · intro r hr_lt
        rw [hmem_iff]
        have hρ_pos : 0 < rayRadius a (G θ) τ := lt_trans r.2.out hr_lt
        -- Find r' ∈ (r.1, rayRadius) in S_ray via exists_lt_of_lt_csSup
        obtain ⟨r', hr'_mem, hr'_gt⟩ := exists_lt_of_lt_csSup
          (⟨0, Or.inl rfl⟩ : ({0} ∪ {x : ℝ | ∃ w, (x, w) ∈ G θ ∧ a + x ^ 2 + w ≤ τ}).Nonempty) hr_lt
        rcases hr'_mem with h0 | ⟨w', hw'_mem, hw'_le⟩
        · have : r' = 0 := h0
          linarith [r.2.out]
        · have hr'_pos : 0 < r' := lt_trans r.2.out hr'_gt
          have hθ0 : 0 ≤ r.1 / r' := div_nonneg (le_of_lt r.2.out) (le_of_lt hr'_pos)
          have hθ1 : 0 ≤ 1 - r.1 / r' := sub_nonneg.mpr ((div_le_one hr'_pos).mpr (le_of_lt hr'_gt))
          have hcomb : (r.1, (r.1 / r') * w') ∈ G θ := by
            have hc := hG_cv hG_0 hw'_mem hθ1 hθ0 (by ring)
            convert hc using 1
            ext
            · change r.1 = (1 - r.1 / r') * 0 + (r.1 / r') * r'
              rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hr'_pos)]
            · simp
          have hle : a + r.1 ^ 2 + (r.1 / r') * w' ≤ τ := by
            have hmin' := hG_min (r', w') hw'_mem
            have hfac : r.1 / r' ≤ 1 := (div_le_one hr'_pos).mpr (le_of_lt hr'_gt)
            have hr_sq : r.1 ^ 2 ≤ (r.1 / r') * r' ^ 2 := by
              have : (r.1 / r') * r' ^ 2 = r.1 * r' := by field_simp
              rw [this]; nlinarith [r.2.out]
            have hcomb_le : (r.1 / r') * (r' ^ 2 + w') ≤ r' ^ 2 + w' :=
              mul_le_of_le_one_left (by linarith) hfac
            linarith
          exact ⟨(r.1 / r') * w', hcomb, hle⟩
      · intro r hr_mem
        rw [hmem_iff] at hr_mem
        exact le_csSup (rayRadius_bddAbove (a := a) hG_cv hG_0 hG_r0 hG_min τ) (Or.inr hr_mem)
    -- Measurability & boundedness of θ ↦ (rayRadius a (G θ) τ)^4 / 4
    have hvol_meas_and_bd : ∀ τ : ℝ,
        Measurable (fun θ : Metric.sphere (0 : Euc 4) 1 => (rayRadius a (G θ) τ) ^ 4 / 4) ∧
        ∀ θ : Metric.sphere (0 : Euc 4) 1, (rayRadius a (G θ) τ) ^ 4 / 4 ≤ 4 := by
      intro τ
      have hS_comp : IsCompact (S τ) := by
        have hsub : IsClosed {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} :=
          hE_closed.inter (isClosed_le hcont continuous_const)
        have hcomp_q : IsCompact {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} :=
          hE_comp.of_isClosed_subset hsub (fun _ h => h.1)
        have himg : Prod.fst '' {q : Euc 4 × ℝ | q ∈ E ∧ ‖q.1‖ ^ 2 + q.2 ≤ τ} = S τ := by
          ext y; simp [S]
        rw [← himg]
        exact hcomp_q.image continuous_fst
      let T : Set (Euc 4) := (fun z => y₀ + z) ⁻¹' S τ
      have hT_meas : MeasurableSet T :=
        hS_comp.measurableSet.preimage (continuous_const.add continuous_id).measurable
      let H := homeomorphUnitSphereProd (Euc 4)
      let T0 : Set {z : Euc 4 // z ≠ 0} := Subtype.val ⁻¹' T
      have hT0_meas : MeasurableSet T0 := hT_meas.preimage continuous_subtype_val.measurable
      have hA_meas : MeasurableSet (H '' T0) :=
        H.measurableEmbedding.measurableSet_image.mpr hT0_meas
      have hslice_meas : Measurable (fun θ : Metric.sphere (0 : Euc 4) 1 =>
          Measure.volumeIoiPow 3 (Prod.mk θ ⁻¹' (H '' T0))) := by
        have h1 : Measurable (fun θ : Metric.sphere (0 : Euc 4) 1 =>
            ∫⁻ r : Ioi (0 : ℝ),
              (H '' T0).indicator (1 : Metric.sphere (0 : Euc 4) 1 × Ioi (0 : ℝ) → ℝ≥0∞) (θ, r)
              ∂Measure.volumeIoiPow 3) :=
          (measurable_const.indicator hA_meas).lintegral_prod_right'
        have hEq : (fun θ : Metric.sphere (0 : Euc 4) 1 =>
            Measure.volumeIoiPow 3 (Prod.mk θ ⁻¹' (H '' T0))) =
            fun θ => ∫⁻ r : Ioi (0 : ℝ),
              (H '' T0).indicator (1 : Metric.sphere (0 : Euc 4) 1 × Ioi (0 : ℝ) → ℝ≥0∞) (θ, r)
              ∂Measure.volumeIoiPow 3 := by
          funext θ
          have hsec_m : MeasurableSet (Prod.mk θ ⁻¹' (H '' T0)) :=
            hA_meas.preimage (measurable_const.prodMk measurable_id)
          rw [← lintegral_indicator_one hsec_m]
          refine lintegral_congr fun r => ?_
          by_cases hr : (θ, r) ∈ H '' T0 <;> simp [hr]
        rwa [hEq]
      have hslice_eq : ∀ θ : Metric.sphere (0 : Euc 4) 1,
          Measure.volumeIoiPow 3 (Prod.mk θ ⁻¹' (H '' T0)) =
            ENNReal.ofReal ((rayRadius a (G θ) τ) ^ 4 / 4) := by
        intro θ
        obtain ⟨hG_cl, hG_cv, hG_0, hG_r0, hG_min⟩ := hG_props θ
        have hρ_nn : 0 ≤ rayRadius a (G θ) τ := rayRadius_nonneg hG_cv hG_0 hG_r0 hG_min τ
        have hmem_iff : ∀ r : Ioi (0 : ℝ), r ∈ Prod.mk θ ⁻¹' (H '' T0) ↔
            ∃ w : ℝ, (r.1, w) ∈ G θ ∧ a + r.1 ^ 2 + w ≤ τ := by
          intro r
          have hinv : H.symm (θ, r) = ⟨r.1 • (θ : Euc 4), smul_ne_zero (ne_of_gt r.2.out) (by
              intro h0; have := θ.2; rw [h0] at this; simp at this)⟩ := by
            apply Subtype.ext; simp [H, homeomorphUnitSphereProd_symm_apply_coe]
          have hiff1 : r ∈ Prod.mk θ ⁻¹' (H '' T0) ↔ H.symm (θ, r) ∈ T0 := by
            simp only [mem_preimage, mem_image]
            constructor
            · rintro ⟨x, hx, hHx⟩
              have : x = H.symm (θ, r) := by rw [← hHx, H.symm_apply_apply]
              rwa [← this]
            · intro h; exact ⟨H.symm (θ, r), h, H.apply_symm_apply (θ, r)⟩
          rw [hiff1, hinv]
          change y₀ + r.1 • (θ : Euc 4) ∈ S τ ↔ ∃ w : ℝ, (r.1, w) ∈ G θ ∧ a + r.1 ^ 2 + w ≤ τ
          have hθn : ‖(θ : Euc 4)‖ = 1 := by simpa using θ.2
          have hsq : ‖y₀ + r.1 • (θ : Euc 4)‖ ^ 2 =
              ‖y₀‖ ^ 2 + 2 * r.1 * inner ℝ y₀ (θ : Euc 4) + r.1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_comm (θ : Euc 4) y₀,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθn]
            ring
          constructor
          · rintro ⟨u, huE, hle⟩
            refine ⟨u + 2 * r.1 * inner ℝ y₀ (θ : Euc 4) - u₀, ⟨le_of_lt r.2.out, ?_⟩, ?_⟩
            · convert huE using 2; ring
            · dsimp only [a]; linarith
          · rintro ⟨w, ⟨_, hwE⟩, hle⟩
            exact ⟨w - 2 * r.1 * inner ℝ y₀ (θ : Euc 4) + u₀, hwE, by dsimp only [a] at hle; linarith⟩
        have hs := volumeIoiPow_sandwich 3 hρ_nn (S := Prod.mk θ ⁻¹' (H '' T0)) ?_ ?_
        · convert hs using 2; norm_num
        · intro r hr_lt
          rw [hmem_iff]
          obtain ⟨r', hr'_mem, hr'_gt⟩ := exists_lt_of_lt_csSup
            (⟨0, Or.inl rfl⟩ : ({0} ∪ {x : ℝ | ∃ w, (x, w) ∈ G θ ∧ a + x ^ 2 + w ≤ τ}).Nonempty) hr_lt
          rcases hr'_mem with h0 | ⟨w', hw'_mem, hw'_le⟩
          · have : r' = 0 := h0; linarith [r.2.out]
          · have hr'_pos : 0 < r' := lt_trans r.2.out hr'_gt
            have hθ0 : 0 ≤ r.1 / r' := div_nonneg (le_of_lt r.2.out) (le_of_lt hr'_pos)
            have hθ1 : 0 ≤ 1 - r.1 / r' := sub_nonneg.mpr ((div_le_one hr'_pos).mpr (le_of_lt hr'_gt))
            have hcomb : (r.1, (r.1 / r') * w') ∈ G θ := by
              have hc := hG_cv hG_0 hw'_mem hθ1 hθ0 (by ring)
              convert hc using 1
              ext
              · change r.1 = (1 - r.1 / r') * 0 + (r.1 / r') * r'
                rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hr'_pos)]
              · simp
            have hle : a + r.1 ^ 2 + (r.1 / r') * w' ≤ τ := by
              have hmin' := hG_min (r', w') hw'_mem
              have hfac : r.1 / r' ≤ 1 := (div_le_one hr'_pos).mpr (le_of_lt hr'_gt)
              have hr_sq : r.1 ^ 2 ≤ (r.1 / r') * r' ^ 2 := by
                have : (r.1 / r') * r' ^ 2 = r.1 * r' := by field_simp
                rw [this]; nlinarith [r.2.out]
              have hcomb_le : (r.1 / r') * (r' ^ 2 + w') ≤ r' ^ 2 + w' :=
                mul_le_of_le_one_left (by linarith) hfac
              linarith
            exact ⟨(r.1 / r') * w', hcomb, hle⟩
        · intro r hr_mem
          rw [hmem_iff] at hr_mem
          exact le_csSup (rayRadius_bddAbove (a := a) hG_cv hG_0 hG_r0 hG_min τ) (Or.inr hr_mem)
      refine ⟨?_, fun θ => ?_⟩
      · have heq : (fun θ : Metric.sphere (0 : Euc 4) 1 => (rayRadius a (G θ) τ) ^ 4 / 4) =
            fun θ => (Measure.volumeIoiPow 3 (Prod.mk θ ⁻¹' (H '' T0))).toReal := by
          ext θ
          rw [hslice_eq θ, ENNReal.toReal_ofReal (by positivity)]
        rw [heq]
        exact hslice_meas.ennreal_toReal
      · have hle2 : rayRadius a (G θ) τ ≤ 2 := by
          refine csSup_le ⟨0, Or.inl rfl⟩ ?_
          rintro r (rfl | ⟨w, hrG, _⟩)
          · norm_num
          · have hx_ball : y₀ + r • (θ : Euc 4) ∈ Metric.closedBall (0 : Euc 4) 1 := (hE_sub hrG.2).1
            have hy₀_ball : y₀ ∈ Metric.closedBall (0 : Euc 4) 1 := (hE_sub hyu₀_mem).1
            have hθn : ‖(θ : Euc 4)‖ = 1 := by simpa using θ.2
            have h1 : ‖y₀ + r • (θ : Euc 4)‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx_ball
            have h2 : ‖y₀‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy₀_ball
            have h3 : r • (θ : Euc 4) = (y₀ + r • (θ : Euc 4)) - y₀ := by abel
            have h4 : ‖r • (θ : Euc 4)‖ ≤ 2 := by rw [h3]; exact le_trans (norm_sub_le _ _) (by linarith)
            rw [norm_smul, Real.norm_of_nonneg hrG.1, hθn, mul_one] at h4
            exact h4
        obtain ⟨_, h2, h3, h4, h5⟩ := hG_props θ
        have hnn := rayRadius_nonneg (a := a) h2 h3 h4 h5 τ
        have hpow : (rayRadius a (G θ) τ) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hnn hle2 4
        linarith
    have hvol_real : ∀ τ : ℝ,
        (volume (S τ)).toReal = ∫ θ : Metric.sphere (0 : Euc 4) 1,
          (rayRadius a (G θ) τ) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere := by
      intro τ
      have hnn : ∀ θ, 0 ≤ (rayRadius a (G θ) τ) ^ 4 / 4 := fun _ => by positivity
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        (hvol_meas_and_bd τ).1.aestronglyMeasurable, hvol_polar τ]
    have hint_τ : ∀ τ : ℝ, Integrable (fun θ : Metric.sphere (0 : Euc 4) 1 =>
        (rayRadius a (G θ) τ) ^ 4 / 4) (volume : Measure (Euc 4)).toSphere := fun τ =>
      Integrable.of_bound (hvol_meas_and_bd τ).1.aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (hvol_meas_and_bd τ).2 θ)
    rw [hvol_real (t + h), hvol_real t, hvol_real (t - h)]
    have hcomb_int :
        (∫ θ, (rayRadius a (G θ) (t + h)) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere) -
        2 * (∫ θ, (rayRadius a (G θ) t) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere) +
        (∫ θ, (rayRadius a (G θ) (t - h)) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere) =
        ∫ θ, ((rayRadius a (G θ) (t + h)) ^ 4 - 2 * (rayRadius a (G θ) t) ^ 4 +
          (rayRadius a (G θ) (t - h)) ^ 4) / 4 ∂(volume : Measure (Euc 4)).toSphere := by
      have hint12 : Integrable (fun θ : Metric.sphere (0 : Euc 4) 1 =>
          (rayRadius a (G θ) (t + h)) ^ 4 / 4 - 2 * ((rayRadius a (G θ) t) ^ 4 / 4))
          (volume : Measure (Euc 4)).toSphere :=
        (hint_τ (t + h)).sub ((hint_τ t).const_mul 2)
      have h1 : (∫ θ, (rayRadius a (G θ) (t + h)) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere) -
          2 * (∫ θ, (rayRadius a (G θ) t) ^ 4 / 4 ∂(volume : Measure (Euc 4)).toSphere) =
          ∫ θ, ((rayRadius a (G θ) (t + h)) ^ 4 / 4 - 2 * ((rayRadius a (G θ) t) ^ 4 / 4))
            ∂(volume : Measure (Euc 4)).toSphere := by
        rw [← integral_const_mul 2, ← integral_sub (hint_τ (t + h)) ((hint_τ t).const_mul 2)]
      have h2 := integral_add hint12 (hint_τ (t - h))
      rw [h1, ← h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      dsimp only; ring
    rw [hcomb_int]
    have hpt : ∀ θ : Metric.sphere (0 : Euc 4) 1,
        ((rayRadius a (G θ) (t + h)) ^ 4 - 2 * (rayRadius a (G θ) t) ^ 4 +
          (rayRadius a (G θ) (t - h)) ^ 4) / 4 ≤ h ^ 2 / 2 := fun θ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hG_props θ
      have hbd := rayRadius_fourth_pow_second_diff_le (a := a) h1 h2 h3 h4 h5 t hh
      linarith
    have hcomb_integrable : Integrable
        (fun θ : Metric.sphere (0 : Euc 4) 1 =>
          ((rayRadius a (G θ) (t + h)) ^ 4 - 2 * (rayRadius a (G θ) t) ^ 4 +
            (rayRadius a (G θ) (t - h)) ^ 4) / 4) (volume : Measure (Euc 4)).toSphere := by
      have h0 : Integrable (fun θ : Metric.sphere (0 : Euc 4) 1 =>
          ((rayRadius a (G θ) (t + h)) ^ 4 / 4 - 2 * ((rayRadius a (G θ) t) ^ 4 / 4)) +
            (rayRadius a (G θ) (t - h)) ^ 4 / 4) (volume : Measure (Euc 4)).toSphere :=
        ((hint_τ (t + h)).sub ((hint_τ t).const_mul 2)).add (hint_τ (t - h))
      exact h0.congr (Filter.Eventually.of_forall fun θ => by ring)
    have hle_int := integral_mono hcomb_integrable (integrable_const (h ^ 2 / 2)) hpt
    calc
      ∫ θ, ((rayRadius a (G θ) (t + h)) ^ 4 - 2 * (rayRadius a (G θ) t) ^ 4 +
          (rayRadius a (G θ) (t - h)) ^ 4) / 4 ∂(volume : Measure (Euc 4)).toSphere
        ≤ ∫ _ : Metric.sphere (0 : Euc 4) 1, (h ^ 2 / 2) ∂(volume : Measure (Euc 4)).toSphere :=
          hle_int
      _ = ((volume : Measure (Euc 4)).toSphere Set.univ).toReal * (h ^ 2 / 2) := by
          rw [integral_const, Measure.real, smul_eq_mul]
      _ = Real.pi ^ 2 * h ^ 2 := by
          rw [volume_toSphere_univ_four]; ring
  · have hS_empty : ∀ τ, S τ = ∅ := fun τ => by
      ext y; simp only [S, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨u, huE, _⟩; exact hE_ne ⟨(y, u), huE⟩
    simp only [hS_empty, measure_empty, ENNReal.toReal_zero]
    norm_num; positivity

/-! ### Part 4: Layering Identity and Main Codimension-4 Second-Difference Inequality -/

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
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hPperp : Module.finrank ℝ Pᗮ = 4 := by
    have hdim := Submodule.finrank_add_finrank_orthogonal P
    rw [finrank_euclideanSpace_fin, hP] at hdim
    omega
  let eP : Euc (n' + 1) ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr.symm
  let ePperp : Euc 4 ≃ₗᵢ[ℝ] Pᗮ := ((stdOrthonormalBasis ℝ Pᗮ).reindex (finCongr hPperp)).repr.symm
  let Φ : Euc (n' + 1) × Euc 4 → Euc (n' + 1 + 4) := fun q => (eP q.1 : _) + (ePperp q.2 : _)
  have hmp := measurePreserving_volume_split (d := n' + 1 + 4) rfl P eP ePperp
  let f : Euc 4 → ℝ → ℝ := fun y u =>
    (volume {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ u}).toReal
  let A_P : ℝ := maxParallelSection (n' + 1) P C
  have hA_P_nn : 0 ≤ A_P := by
    have h0 := maxParallelSection_ge_slice_volume P eP ePperp hC_ball 0 0
    exact le_trans ENNReal.toReal_nonneg h0
  let E_s : ℝ → Set (Euc 4 × ℝ) := fun s => {q : Euc 4 × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ s ≤ f q.1 q.2}
  let S_s : ℝ → ℝ → Set (Euc 4) := fun s τ => {y : Euc 4 | ∃ u : ℝ, (y, u) ∈ E_s s ∧ ‖y‖ ^ 2 + u ≤ τ}
  -- Layering identity and integrability for τ ∈ [0, 1]
  have hlayer_and_int : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (volume (C ∩ Metric.closedBall (0 : Euc (n' + 1 + 4)) (Real.sqrt τ))).toReal =
        (∫ s in Ioo 0 A_P, (volume (S_s s τ)).toReal) ∧
      IntegrableOn (fun s => (volume (S_s s τ)).toReal) (Ioo 0 A_P) volume := by
    intro τ hτ0 hτ1
    let Cτ : Set (Euc (n' + 1 + 4)) := C ∩ Metric.closedBall (0 : Euc (n' + 1 + 4)) (Real.sqrt τ)
    have hCτ_closed : IsClosed Cτ := hC_closed.inter Metric.isClosed_closedBall
    have hΦ_cont : Continuous Φ :=
      ((continuous_subtype_val.comp eP.continuous).comp continuous_fst).add
        ((continuous_subtype_val.comp ePperp.continuous).comp continuous_snd)
    have hpre_meas : MeasurableSet (Φ ⁻¹' Cτ) := (hCτ_closed.preimage hΦ_cont).measurableSet
    have hnorm_Φ : ∀ x : Euc (n' + 1), ∀ y : Euc 4, ‖Φ (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      intro x y
      have horth : inner ℝ (eP x : Euc (n' + 1 + 4)) (ePperp y : Euc (n' + 1 + 4)) = 0 :=
        (Submodule.mem_orthogonal P _).mp (ePperp y).2 _ (eP x).2
      have horth' : inner ℝ (ePperp y : Euc (n' + 1 + 4)) (eP x : Euc (n' + 1 + 4)) = 0 := by
        rw [real_inner_comm, horth]
      change ‖(eP x : Euc (n' + 1 + 4)) + (ePperp y : Euc (n' + 1 + 4))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', add_zero, zero_add,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hn1 : ‖(eP x : Euc (n' + 1 + 4))‖ = ‖x‖ := eP.norm_map x
      have hn2 : ‖(ePperp y : Euc (n' + 1 + 4))‖ = ‖y‖ := ePperp.norm_map y
      rw [hn1, hn2]
    have hslice_eq : ∀ y : Euc 4,
        {x : Euc (n' + 1) | Φ (x, y) ∈ Cτ} =
        {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} := by
      intro y; ext x
      simp only [Cτ, mem_inter_iff, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨hxC, hnorm⟩
        refine ⟨hxC, ?_⟩
        have hsq : ‖Φ (x, y)‖ ^ 2 ≤ (Real.sqrt τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [Real.sq_sqrt hτ0, hnorm_Φ] at hsq
        linarith
      · rintro ⟨hxC, hle⟩
        refine ⟨hxC, ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg (Φ (x, y)))]
        exact Real.sqrt_le_sqrt (by rw [hnorm_Φ]; linarith)
    let g : Euc 4 → ℝ := fun y => f y (τ - ‖y‖ ^ 2)
    have hvol_fub : volume Cτ = ∫⁻ y : Euc 4, ENNReal.ofReal (g y) := by
      have h1 : volume Cτ = (volume.prod volume) (Φ ⁻¹' Cτ) :=
        (hmp.measure_preimage hCτ_closed.measurableSet.nullMeasurableSet).symm
      rw [h1, Measure.prod_apply_symm hpre_meas]
      refine lintegral_congr fun y => ?_
      change volume {x : Euc (n' + 1) | Φ (x, y) ∈ Cτ} = ENNReal.ofReal (g y)
      rw [hslice_eq y]
      have hfin : volume {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} ≠ ⊤ := by
        have hsub : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} ⊆
            Metric.closedBall (0 : Euc (n' + 1)) 1 := fun x hx => by
          have h := slice_subset_unitBall P eP ePperp hC_ball hx.1
          simp only [Metric.mem_closedBall, dist_zero_right]
          nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
        refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ?_)
        rw [volume_closedBall_euc (n' + 1) zero_le_one]; exact ENNReal.ofReal_lt_top
      exact (ENNReal.ofReal_toReal hfin).symm
    have hg_meas : Measurable g := by
      have h1 : Measurable (fun y : Euc 4 =>
          ∫⁻ x : Euc (n' + 1),
            (Φ ⁻¹' Cτ).indicator (1 : Euc (n' + 1) × Euc 4 → ℝ≥0∞) (x, y)) :=
        (measurable_const.indicator hpre_meas).lintegral_prod_left'
      have heq : g = fun y => (∫⁻ x : Euc (n' + 1),
          (Φ ⁻¹' Cτ).indicator (1 : Euc (n' + 1) × Euc 4 → ℝ≥0∞) (x, y)).toReal := by
        ext y
        simp only [g, f]
        rw [← hslice_eq y]
        have hsec_m : MeasurableSet {x : Euc (n' + 1) | Φ (x, y) ∈ Cτ} :=
          hpre_meas.preimage (measurable_id.prodMk measurable_const)
        rw [← lintegral_indicator_one hsec_m]
        congr 1
      rw [heq]
      exact h1.ennreal_toReal
    have hg_le : ∀ y, g y ≤ A_P := fun y => maxParallelSection_ge_slice_volume P eP ePperp hC_ball y _
    have hg_nn : ∀ y, 0 ≤ g y := fun _ => ENNReal.toReal_nonneg
    -- Exact set equality {y | s ≤ g y} = S_s s τ for s > 0
    have hset_eq : ∀ s : ℝ, 0 < s → {y : Euc 4 | s ≤ g y} = S_s s τ := by
      intro s hs
      ext y
      simp only [mem_setOf_eq, S_s, E_s]
      constructor
      · intro hsg
        have hne : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2}.Nonempty := by
          by_contra he; rw [not_nonempty_iff_eq_empty] at he
          have : g y = 0 := by simp [g, f, he]
          linarith
        obtain ⟨x, _, hx_le⟩ := hne
        have hu0 : 0 ≤ τ - ‖y‖ ^ 2 := le_trans (sq_nonneg ‖x‖) hx_le
        have hu1 : τ - ‖y‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
        exact ⟨τ - ‖y‖ ^ 2, ⟨hu0, hu1, hsg⟩, by linarith⟩
      · rintro ⟨u, ⟨_, _, hsu⟩, hle⟩
        refine le_trans hsu ?_
        have hsub : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ u} ⊆
            {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} :=
          fun x ⟨hx1, hx2⟩ => ⟨hx1, by linarith⟩
        have hfin : volume {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} ≠ ⊤ := by
          have hsubB : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ τ - ‖y‖ ^ 2} ⊆
              Metric.closedBall (0 : Euc (n' + 1)) 1 := fun x hx => by
            have h := slice_subset_unitBall P eP ePperp hC_ball hx.1
            simp only [Metric.mem_closedBall, dist_zero_right]
            nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
          refine ne_of_lt (lt_of_le_of_lt (measure_mono hsubB) ?_)
          rw [volume_closedBall_euc (n' + 1) zero_le_one]; exact ENNReal.ofReal_lt_top
        exact ENNReal.toReal_mono hfin (measure_mono hsub)
    let Mset : Set (ℝ × Euc 4) := {p : ℝ × Euc 4 | p.1 ≤ g p.2}
    have hM_meas : MeasurableSet Mset :=
      measurableSet_le measurable_fst (hg_meas.comp measurable_snd)
    have hlayer_enn : volume Cτ = ∫⁻ s in Ioo 0 A_P, volume (S_s s τ) := by
      rw [hvol_fub]
      have h1d : ∀ y : Euc 4, ENNReal.ofReal (g y) =
          ∫⁻ s in Ioo 0 A_P, Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y) := by
        intro y
        have hEq : (fun s : ℝ => Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y)) =
            (Iic (g y)).indicator (1 : ℝ → ℝ≥0∞) := by
          ext s; by_cases hs : s ≤ g y <;> simp [Mset, hs]
        rw [hEq, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
        have hsub1 : Ioo 0 (g y) ⊆ Iic (g y) ∩ Ioo 0 A_P := fun s ⟨hs0, hsg⟩ =>
          ⟨le_of_lt hsg, hs0, lt_of_lt_of_le hsg (hg_le y)⟩
        have hsub2 : Iic (g y) ∩ Ioo 0 A_P ⊆ Ioc 0 (g y) := fun s ⟨hsg, hs0, _⟩ => ⟨hs0, hsg⟩
        have h1 : ENNReal.ofReal (g y) ≤ volume (Iic (g y) ∩ Ioo 0 A_P) := by
          have := measure_mono (μ := (volume : Measure ℝ)) hsub1
          rwa [Real.volume_Ioo, sub_zero] at this
        have h2 : volume (Iic (g y) ∩ Ioo 0 A_P) ≤ ENNReal.ofReal (g y) := by
          have := measure_mono (μ := (volume : Measure ℝ)) hsub2
          rwa [Real.volume_Ioc, sub_zero] at this
        exact le_antisymm h1 h2
      simp_rw [h1d]
      rw [lintegral_lintegral_swap (f := fun y s => Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y))
        ((measurable_const.indicator hM_meas).comp measurable_swap).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hEq : (fun y : Euc 4 => Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y)) =
          (S_s s τ).indicator (1 : Euc 4 → ℝ≥0∞) := by
        ext y
        have : y ∈ S_s s τ ↔ s ≤ g y := by rw [← hset_eq s hs.1]; rfl
        by_cases hsy : s ≤ g y <;> simp [Mset, this, hsy]
      rw [hEq, lintegral_indicator_one (by
        rw [← hset_eq s hs.1]
        exact measurableSet_le measurable_const hg_meas)]
    have hS_meas : Measurable (fun s : ℝ => volume {y : Euc 4 | s ≤ g y}) := by
      have h1 : Measurable (fun s : ℝ => ∫⁻ y : Euc 4, Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y)) :=
        (measurable_const.indicator hM_meas).lintegral_prod_right'
      have hEq : (fun s : ℝ => volume {y : Euc 4 | s ≤ g y}) =
          fun s => ∫⁻ y : Euc 4, Mset.indicator (1 : ℝ × Euc 4 → ℝ≥0∞) (s, y) := by
        funext s
        rw [← lintegral_indicator_one (measurableSet_le measurable_const hg_meas)]
        refine lintegral_congr fun y => ?_
        by_cases hsy : s ≤ g y <;> simp [Mset, hsy]
      rwa [hEq]
    have hS_le_ball : ∀ s ∈ Ioo 0 A_P, volume (S_s s τ) ≤ ENNReal.ofReal (omega 4) := fun s hs => by
      have hsub : S_s s τ ⊆ Metric.closedBall (0 : Euc 4) 1 := by
        rintro y ⟨u, ⟨_, _, hsu⟩, _⟩
        have hne : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ u}.Nonempty := by
          by_contra he; rw [not_nonempty_iff_eq_empty] at he
          have : f y u = 0 := by simp [f, he]
          linarith [hs.1]
        obtain ⟨x, hx⟩ := hne
        have hsq := slice_subset_unitBall P eP ePperp hC_ball hx.1
        simp only [Metric.mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg y, sq_nonneg ‖x‖]
      calc volume (S_s s τ) ≤ volume (Metric.closedBall (0 : Euc 4) 1) := measure_mono hsub
      _ = ENNReal.ofReal (omega 4) := by rw [volume_closedBall_euc 4 zero_le_one, one_pow, mul_one]
    have haesm : AEStronglyMeasurable (fun s => (volume (S_s s τ)).toReal) (volume.restrict (Ioo 0 A_P)) := by
      refine hS_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hset_eq s hs.1]
    have hint : IntegrableOn (fun s => (volume (S_s s τ)).toReal) (Ioo 0 A_P) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo 0 A_P)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      refine Integrable.of_bound haesm (omega 4) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS_le_ball s hs)
      rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos 4))] at hle
    refine ⟨?_, hint⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) haesm]
    congr 1
    rw [hlayer_enn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    exact (ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (hS_le_ball s hs) ENNReal.ofReal_lt_top))).symm
  have hlayer : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (volume (C ∩ Metric.closedBall (0 : Euc (n' + 1 + 4)) (Real.sqrt τ))).toReal =
      ∫ s in Ioo 0 A_P, (volume (S_s s τ)).toReal := fun τ h0 h1 => (hlayer_and_int τ h0 h1).1
  have hint_S : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      IntegrableOn (fun s => (volume (S_s s τ)).toReal) (Ioo 0 A_P) volume :=
    fun τ h0 h1 => (hlayer_and_int τ h0 h1).2
  rw [hlayer (t + h) (by linarith) ht_hi, hlayer t (by linarith) (by linarith),
    hlayer (t - h) ht_lo (by linarith)]
  have hcomb :
      (∫ s in Ioo 0 A_P, (volume (S_s s (t + h))).toReal) -
      2 * (∫ s in Ioo 0 A_P, (volume (S_s s t)).toReal) +
      (∫ s in Ioo 0 A_P, (volume (S_s s (t - h))).toReal) =
      ∫ s in Ioo 0 A_P, ((volume (S_s s (t + h))).toReal - 2 * (volume (S_s s t)).toReal +
        (volume (S_s s (t - h))).toReal) := by
    have hint12 : IntegrableOn (fun s => (volume (S_s s (t + h))).toReal - 2 * (volume (S_s s t)).toReal)
        (Ioo 0 A_P) volume :=
      (hint_S (t + h) (by linarith) ht_hi).sub ((hint_S t (by linarith) (by linarith)).const_mul 2)
    have h1 : (∫ s in Ioo 0 A_P, (volume (S_s s (t + h))).toReal) -
        2 * (∫ s in Ioo 0 A_P, (volume (S_s s t)).toReal) =
        ∫ s in Ioo 0 A_P, ((volume (S_s s (t + h))).toReal - 2 * (volume (S_s s t)).toReal) := by
      rw [← integral_const_mul 2,
        ← integral_sub (hint_S (t + h) (by linarith) ht_hi) ((hint_S t (by linarith) (by linarith)).const_mul 2)]
    have h2 := integral_add hint12 (hint_S (t - h) ht_lo (by linarith))
    rw [h1, ← h2]
  rw [hcomb]
  have hle_int :
      ∫ s in Ioo 0 A_P, ((volume (S_s s (t + h))).toReal - 2 * (volume (S_s s t)).toReal +
        (volume (S_s s (t - h))).toReal) ≤
      ∫ _ in Ioo 0 A_P, (Real.pi ^ 2 * h ^ 2) := by
    refine setIntegral_mono_on
      (((hint_S (t + h) (by linarith) ht_hi).sub ((hint_S t (by linarith) (by linarith)).const_mul 2)).add
        (hint_S (t - h) ht_lo (by linarith)))
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo fun s hs => ?_
    obtain ⟨h1, h2, h3⟩ := superlevel_slice_closed_compact_convex P eP ePperp hC_closed hC_conv hC_ball hs.1
    have hsub : E_s s ⊆ Metric.closedBall (0 : Euc 4) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rintro ⟨y, u⟩ ⟨hu0, hu1, hfs⟩
      refine ⟨?_, hu0, hu1⟩
      have hne : {x : Euc (n' + 1) | Φ (x, y) ∈ C ∧ ‖x‖ ^ 2 ≤ u}.Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        have : f y u = 0 := by simp [f, he]
        linarith [hs.1]
      obtain ⟨x, hx⟩ := hne
      have hsq := slice_subset_unitBall P eP ePperp hC_ball hx.1
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg y, sq_nonneg ‖x‖]
    exact sublevel_second_diff_le_pi_sq h1 h2 h3 hsub t hh
  calc
    ∫ s in Ioo 0 A_P, ((volume (S_s s (t + h))).toReal - 2 * (volume (S_s s t)).toReal +
        (volume (S_s s (t - h))).toReal)
      ≤ ∫ _ in Ioo 0 A_P, (Real.pi ^ 2 * h ^ 2) := hle_int
    _ = A_P * (Real.pi ^ 2 * h ^ 2) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hA_P_nn, smul_eq_mul]
    _ = Real.pi ^ 2 * A_P * h ^ 2 := by ring

end MSS251.InverseProfiles

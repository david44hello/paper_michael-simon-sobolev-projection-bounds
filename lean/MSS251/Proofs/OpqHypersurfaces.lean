/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.OpqHypersurfaces

@[expose] public section

/-!
# MSS251.Proofs.OpqHypersurfaces

Complete, unconditional proof of **Theorem 5.8** (`fs:thm:opq-hypersurfaces`,
`fold_stability.tex:213–226`, Order #3): every compact smooth `O(p + 1) × O(q + 1)`-invariant
free-boundary minimal hypersurface `Σ^n ≅ D^{p+1} × S^q ⊂ B^{n+1} ⊂ B^D` (`p, q ≥ 1`,
`n = p + q + 1 ≥ 3`) is strictly unstable under eq. (5.5).
-/

noncomputable section

namespace MSS251
namespace OpqHypersurfacesProof

open Set Filter Topology

/-! ### 1. Initial slope `θ'(0) = q / (p + 1)` and angle trapping `θ(s) ∈ (0, π / 2)` -/

private lemma opq_theta_deriv_zero {p q : ℕ} (P : OpqMinimalProfile p q) :
    P.θ0' = (q : ℝ) / ((p : ℝ) + 1) := by
  -- From r₁(0) = 0, r₁'(0) = cos(0) = 1: r₁(s) / s → 1 as s → 0⁺
  have hr1_0 : HasDerivAt P.r₁ 1 0 := by
    have := P.hr1_deriv 0 ⟨le_rfl, P.hL.le⟩
    rwa [P.hθ_zero, Real.cos_zero] at this
  have hr1_slope : Tendsto (fun s : ℝ => P.r₁ s / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hr1_0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    simpa [P.hr1_zero, sub_zero, div_eq_inv_mul] using h
  -- From sin(θ(0)) = 0, (sin ∘ θ)'(0) = cos(0) * θ0' = θ0': sin(θ(s)) / s → θ0' as s → 0⁺
  have hsin_0 : HasDerivAt (fun s => Real.sin (P.θ s)) P.θ0' 0 := by
    have h := (Real.hasDerivAt_sin (P.θ 0)).comp 0 P.hθ_deriv_zero
    simpa [Function.comp_def, P.hθ_zero] using h
  have hsin_slope : Tendsto (fun s : ℝ => Real.sin (P.θ s) / s) (𝓝[>] (0 : ℝ)) (𝓝 P.θ0') := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hsin_0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    simpa [P.hθ_zero, Real.sin_zero, sub_zero, div_eq_inv_mul] using h
  -- Ratio: sin(θ(s)) / r₁(s) → θ0' as s → 0⁺
  have hratio : Tendsto (fun s : ℝ => Real.sin (P.θ s) / P.r₁ s) (𝓝[>] (0 : ℝ)) (𝓝 P.θ0') := by
    have hdiv : Tendsto (fun s : ℝ => (Real.sin (P.θ s) / s) / (P.r₁ s / s))
        (𝓝[>] (0 : ℝ)) (𝓝 (P.θ0' / 1)) :=
      hsin_slope.div hr1_slope one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [hs0]
  -- cos(θ(s)) / r₂(s) → 1 as s → 0⁺
  have hθ_tend : Tendsto P.θ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto P.θ (𝓝[>] (0 : ℝ)) (𝓝 (P.θ 0)) :=
      P.hθ_deriv_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [P.hθ_zero] at h
  have hr2_tend : Tendsto P.r₂ (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto P.r₂ (𝓝[>] (0 : ℝ)) (𝓝 (P.r₂ 0)) :=
      (P.hr2_deriv 0 ⟨le_rfl, P.hL.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [P.hr2_zero] at h
  have hcos_ratio : Tendsto (fun s : ℝ => Real.cos (P.θ s) / P.r₂ s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt.tendsto.comp hθ_tend).div hr2_tend one_ne_zero
    simpa [Function.comp_def, Pi.div_def, Real.cos_zero] using h
  -- RHS of ODE tends to q - p * θ0'
  have hrhs : Tendsto (fun s : ℝ => (q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
      (p : ℝ) * Real.sin (P.θ s) / P.r₁ s) (𝓝[>] (0 : ℝ)) (𝓝 ((q : ℝ) - (p : ℝ) * P.θ0')) := by
    have h1 := (tendsto_const_nhds (x := (q : ℝ))).mul hcos_ratio
    have h2 := (tendsto_const_nhds (x := (p : ℝ))).mul hratio
    have hsub := h1.sub h2
    simp only [mul_one] at hsub
    refine hsub.congr (fun s => ?_)
    ring
  -- On (0, L), deriv θ s equals the ODE RHS
  have hev : deriv P.θ =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s : ℝ => (q : ℝ) * Real.cos (P.θ s) / P.r₂ s - (p : ℝ) * Real.sin (P.θ s) / P.r₁ s) := by
    filter_upwards [Ioo_mem_nhdsGT P.hL] with s hs
    exact (P.hθ_deriv_pos s ⟨hs.1, hs.2.le⟩).deriv
  have hEq : P.θ0' = (q : ℝ) - (p : ℝ) * P.θ0' :=
    tendsto_nhds_unique (P.hθ_deriv_tendsto.congr' hev) hrhs
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp1]
  linarith

private lemma opq_theta_trapped {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (P : OpqMinimalProfile p q) :
    ∀ s : ℝ, s ∈ Set.Ioc 0 P.L → 0 < P.θ s ∧ P.θ s < Real.pi / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0'_pos : 0 < P.θ0' := by
    rw [opq_theta_deriv_zero P]; exact div_pos hq_pos (by positivity)
  -- First find s0 ∈ (0, L] such that θ(s) ∈ (0, π/2) on (0, s0]
  have hslope : Tendsto (fun s : ℝ => P.θ s / s) (𝓝[>] (0 : ℝ)) (𝓝 P.θ0') := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp P.hθ_deriv_zero).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    simpa [P.hθ_zero, sub_zero, div_eq_inv_mul] using h
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < P.θ s := by
    filter_upwards [hslope.eventually (lt_mem_nhds hθ0'_pos), self_mem_nhdsWithin] with s hs1 hs2
    have := mul_pos hs1 hs2
    rwa [div_mul_cancel₀ _ (ne_of_gt hs2)] at this
  have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), P.θ s < Real.pi / 2 := by
    have hcont0 : Tendsto P.θ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto P.θ (𝓝[>] (0 : ℝ)) (𝓝 (P.θ 0)) :=
        P.hθ_deriv_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [P.hθ_zero] at h
    exact hcont0.eventually (gt_mem_nhds (by positivity))
  have hev_both : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < P.θ s ∧ P.θ s < Real.pi / 2 :=
    hev_pos.and hev_lt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_both
  obtain ⟨δ, hδ, hδ_prop⟩ := hev_both
  set s0 := min P.L (δ / 2)
  have hs0_pos : 0 < s0 := lt_min P.hL (by linarith)
  have hs0_le : s0 ≤ P.L := min_le_left _ _
  have h_init : ∀ s : ℝ, s ∈ Set.Ioc 0 s0 → 0 < P.θ s ∧ P.θ s < Real.pi / 2 := by
    intro s hs
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, min_le_right P.L (δ / 2)]
    exact hδ_prop hdist hs.1
  -- Now prove by contradiction that no bad point exists in [s0, L]
  intro s hs
  by_cases hle : s ≤ s0
  · exact h_init s ⟨hs.1, hle⟩
  · push Not at hle
    by_contra hbad
    set S_bad : Set ℝ := Set.Icc s0 P.L ∩ (P.θ ⁻¹' (Set.Iic 0 ∪ Set.Ici (Real.pi / 2)))
    have hS_ne : S_bad.Nonempty := by
      refine ⟨s, ⟨hle.le, hs.2⟩, ?_⟩
      by_contra h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at h
      exact hbad h
    have hS_closed : IsClosed S_bad := by
      have h2 : ContinuousOn P.θ (Set.Icc s0 P.L) :=
        P.hθ_cont.mono (fun t ht => ⟨le_trans hs0_pos.le ht.1, ht.2⟩)
      exact h2.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
    have hS_bdd : BddBelow S_bad := ⟨s0, fun t ht => ht.1.1⟩
    set sStar := sInf S_bad
    have hsStar_mem : sStar ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have hsStar_gt : s0 < sStar := by
      rcases eq_or_lt_of_le hsStar_mem.1.1 with hEq | hLt
      · exfalso
        have hok := h_init s0 ⟨hs0_pos, le_rfl⟩
        have hmem0 : s0 ∈ S_bad := hEq ▸ hsStar_mem
        rcases hmem0.2 with h1 | h2
        · exact not_le_of_gt hok.1 h1
        · exact not_le_of_gt hok.2 h2
      · exact hLt
    have h_before : ∀ t : ℝ, t ∈ Set.Ico s0 sStar → 0 < P.θ t ∧ P.θ t < Real.pi / 2 := by
      intro t ht
      by_contra hnot
      have ht_bad : t ∈ S_bad := ⟨⟨ht.1, le_trans ht.2.le hsStar_mem.1.2⟩, by
        by_contra h
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at h
        exact hnot h⟩
      have := csInf_le hS_bdd ht_bad
      linarith [ht.2]
    -- By continuity from the left, θ(sStar) ∈ [0, π/2], so either θ(sStar) = 0 or θ(sStar) = π/2
    have hθ_at : P.θ sStar = 0 ∨ P.θ sStar = Real.pi / 2 := by
      have hcont_at : ContinuousWithinAt P.θ (Set.Ico s0 sStar) sStar :=
        (P.hθ_cont sStar ⟨le_trans hs0_pos.le hsStar_mem.1.1, hsStar_mem.1.2⟩).mono
          (fun t ht => ⟨le_trans hs0_pos.le ht.1, le_trans ht.2.le hsStar_mem.1.2⟩)
      have hge0 : 0 ≤ P.θ sStar := by
        have hcl : sStar ∈ closure (Set.Ico s0 sStar) := by
          rw [closure_Ico (ne_of_lt hsStar_gt)]; exact ⟨hsStar_gt.le, le_rfl⟩
        have hlt_tend : Tendsto P.θ (𝓝[Set.Ico s0 sStar] sStar) (𝓝 (P.θ sStar)) := hcont_at.tendsto
        have : NeBot (𝓝[Set.Ico s0 sStar] sStar) := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact ge_of_tendsto hlt_tend (Filter.eventually_of_mem self_mem_nhdsWithin
          (fun t ht => (h_before t ht).1.le))
      have hlepi : P.θ sStar ≤ Real.pi / 2 := by
        have hcl : sStar ∈ closure (Set.Ico s0 sStar) := by
          rw [closure_Ico (ne_of_lt hsStar_gt)]; exact ⟨hsStar_gt.le, le_rfl⟩
        have hlt_tend : Tendsto P.θ (𝓝[Set.Ico s0 sStar] sStar) (𝓝 (P.θ sStar)) := hcont_at.tendsto
        have : NeBot (𝓝[Set.Ico s0 sStar] sStar) := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact le_of_tendsto hlt_tend (Filter.eventually_of_mem self_mem_nhdsWithin
          (fun t ht => (h_before t ht).2.le))
      rcases hsStar_mem.2 with h1 | h2
      · exact Or.inl (le_antisymm h1 hge0)
      · exact Or.inr (le_antisymm hlepi h2)
    have hd := P.hθ_deriv_pos sStar ⟨lt_trans hs0_pos hsStar_gt, hsStar_mem.1.2⟩
    rcases hθ_at with h0 | hpi
    · -- θ(sStar) = 0 ⟹ θ'(sStar) = q / r₂(sStar) > 0, impossible since θ > 0 to the left!
      have hd_pos : 0 < (q : ℝ) * Real.cos (P.θ sStar) / P.r₂ sStar -
          (p : ℝ) * Real.sin (P.θ sStar) / P.r₁ sStar := by
        rw [h0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div, sub_zero]
        exact div_pos hq_pos (P.hr2_pos sStar ⟨(lt_trans hs0_pos hsStar_gt).le, hsStar_mem.1.2⟩)
      have hslope_l : Tendsto (fun t : ℝ => (P.θ t - P.θ sStar) / (t - sStar))
          (𝓝[<] sStar) (𝓝 ((q : ℝ) * Real.cos (P.θ sStar) / P.r₂ sStar -
            (p : ℝ) * Real.sin (P.θ sStar) / P.r₁ sStar)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono sStar (fun x (hx : x ∈ Set.Iio sStar) => ne_of_lt hx))
        have hfun : (fun t : ℝ => (P.θ t - P.θ sStar) / (t - sStar)) = slope P.θ sStar := by
          ext t; simp [slope_def_field]
        rw [hfun]; exact h
      have hev := (hslope_l.eventually (lt_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT hsStar_gt)
      obtain ⟨t, ht1, ht2⟩ := hev.exists
      have ht_pos := (h_before t ⟨ht2.1.le, ht2.2⟩).1
      rw [h0, sub_zero] at ht1
      have hneg := div_neg_of_pos_of_neg ht_pos (sub_neg.mpr ht2.2)
      linarith
    · -- θ(sStar) = π/2 ⟹ θ'(sStar) = -p / r₁(sStar) < 0, impossible since θ < π/2 to the left!
      have hd_neg : (q : ℝ) * Real.cos (P.θ sStar) / P.r₂ sStar -
          (p : ℝ) * Real.sin (P.θ sStar) / P.r₁ sStar < 0 := by
        rw [hpi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, mul_one, zero_sub]
        exact neg_lt_zero.mpr (div_pos hp_pos (P.hr1_pos sStar ⟨lt_trans hs0_pos hsStar_gt, hsStar_mem.1.2⟩))
      have hslope_l : Tendsto (fun t : ℝ => (P.θ t - P.θ sStar) / (t - sStar))
          (𝓝[<] sStar) (𝓝 ((q : ℝ) * Real.cos (P.θ sStar) / P.r₂ sStar -
            (p : ℝ) * Real.sin (P.θ sStar) / P.r₁ sStar)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono sStar (fun x (hx : x ∈ Set.Iio sStar) => ne_of_lt hx))
        have hfun : (fun t : ℝ => (P.θ t - P.θ sStar) / (t - sStar)) = slope P.θ sStar := by
          ext t; simp [slope_def_field]
        rw [hfun]; exact h
      have hev := (hslope_l.eventually (gt_mem_nhds hd_neg)).and (Ioo_mem_nhdsLT hsStar_gt)
      obtain ⟨t, ht1, ht2⟩ := hev.exists
      have ht_lt := (h_before t ⟨ht2.1.le, ht2.2⟩).2
      rw [hpi] at ht1
      have hpos := div_pos_of_neg_of_neg (sub_neg.mpr ht_lt) (sub_neg.mpr ht2.2)
      linarith

/-! ### 2. Minkowski identity `|S| = n |Σ|` and Laplacian projection bound `n x_k ∈ (p, p + 1)` -/

private lemma opq_minkowski_and_projection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (P : OpqMinimalProfile p q) :
    0 < P.profileVol ∧
    P.profileBdy = ((p + q + 1 : ℕ) : ℝ) * P.profileVol ∧
    0 < P.boundaryX ∧ P.boundaryX < 1 ∧
    (p : ℝ) < ((p + q + 1 : ℕ) : ℝ) * P.boundaryX ∧
    ((p + q + 1 : ℕ) : ℝ) * P.boundaryX < (p : ℝ) + 1 := by
  have htrap := opq_theta_trapped hp hq P
  have hr1L : 0 < P.r₁ P.L := P.hr1_pos P.L ⟨P.hL, le_rfl⟩
  have hr2L : 0 < P.r₂ P.L := P.hr2_pos P.L ⟨P.hL.le, le_rfl⟩
  have hθL := htrap P.L ⟨P.hL, le_rfl⟩
  have hcosL : 0 < Real.cos (P.θ P.L) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθL.1, Real.pi_pos], hθL.2⟩
  have hsinL : 0 < Real.sin (P.θ P.L) := Real.sin_pos_of_pos_of_lt_pi hθL.1 (by linarith [hθL.2, Real.pi_pos])
  set R := Real.sqrt ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2 := Real.sq_sqrt (by positivity)
  -- From r₁(L) sin θ(L) = r₂(L) cos θ(L) and all positive: r₁(L) = R cos θ(L), r₂(L) = R sin θ(L)
  have hr1L_eq : P.r₁ P.L = R * Real.cos (P.θ P.L) := by
    have hsq : (P.r₁ P.L) ^ 2 = (R * Real.cos (P.θ P.L)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
      calc
        (P.r₁ P.L) ^ 2 = (P.r₁ P.L) ^ 2 * (Real.sin (P.θ P.L) ^ 2 + Real.cos (P.θ P.L) ^ 2) := by
          rw [hsc, mul_one]
        _ = (P.r₁ P.L * Real.sin (P.θ P.L)) ^ 2 + (P.r₁ P.L) ^ 2 * Real.cos (P.θ P.L) ^ 2 := by ring
        _ = (P.r₂ P.L * Real.cos (P.θ P.L)) ^ 2 + (P.r₁ P.L) ^ 2 * Real.cos (P.θ P.L) ^ 2 := by
          rw [P.hfb_orth]
        _ = ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) * Real.cos (P.θ P.L) ^ 2 := by ring
        _ = (R * Real.cos (P.θ P.L)) ^ 2 := by rw [mul_pow, hR_sq]
    nlinarith [mul_pos hR_pos hcosL]
  have hr2L_eq : P.r₂ P.L = R * Real.sin (P.θ P.L) := by
    have hsq : (P.r₂ P.L) ^ 2 = (R * Real.sin (P.θ P.L)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
      calc
        (P.r₂ P.L) ^ 2 = (P.r₂ P.L) ^ 2 * (Real.sin (P.θ P.L) ^ 2 + Real.cos (P.θ P.L) ^ 2) := by
          rw [hsc, mul_one]
        _ = (P.r₂ P.L) ^ 2 * Real.sin (P.θ P.L) ^ 2 + (P.r₂ P.L * Real.cos (P.θ P.L)) ^ 2 := by ring
        _ = (P.r₂ P.L) ^ 2 * Real.sin (P.θ P.L) ^ 2 + (P.r₁ P.L * Real.sin (P.θ P.L)) ^ 2 := by
          rw [← P.hfb_orth]
        _ = ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) * Real.sin (P.θ P.L) ^ 2 := by ring
        _ = (R * Real.sin (P.θ P.L)) ^ 2 := by rw [mul_pow, hR_sq]
    nlinarith [mul_pos hR_pos hsinL]
  have hx_eq : P.boundaryX = (Real.cos (P.θ P.L)) ^ 2 := by
    unfold OpqMinimalProfile.boundaryX
    rw [← hR_sq, hr1L_eq, mul_pow]
    field_simp [hR_pos.ne']
  have hx_pos : 0 < P.boundaryX := by rw [hx_eq]; exact pow_pos hcosL 2
  have hx_lt1 : P.boundaryX < 1 := by
    rw [hx_eq]
    have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
    nlinarith [pow_pos hsinL 2]
  -- Define g₁(s) = r₁(s)^(p+1) r₂(s)^q cos θ(s) and g₂(s) = r₁(s)^p r₂(s)^(q+1) sin θ(s)
  set g₁ : ℝ → ℝ := fun s => (P.r₁ s) ^ (p + 1) * (P.r₂ s) ^ q * Real.cos (P.θ s)
  set g₂ : ℝ → ℝ := fun s => (P.r₁ s) ^ p * (P.r₂ s) ^ (q + 1) * Real.sin (P.θ s)
  set w : ℝ → ℝ := fun s => (P.r₁ s) ^ p * (P.r₂ s) ^ q
  have hw_cont : ContinuousOn w (Set.Icc 0 P.L) :=
    (P.hr1_cont.pow p).mul (P.hr2_cont.pow q)
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 P.L) :=
    ((P.hr1_cont.pow (p + 1)).mul (P.hr2_cont.pow q)).mul (Real.continuous_cos.comp_continuousOn P.hθ_cont)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 P.L) :=
    ((P.hr1_cont.pow p).mul (P.hr2_cont.pow (q + 1))).mul (Real.continuous_sin.comp_continuousOn P.hθ_cont)
  have hg₁_deriv : ∀ s ∈ Set.Ioo 0 P.L,
      HasDerivAt g₁ (w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2)) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 P.L := ⟨hs.1.le, hs.2.le⟩
    have hs_Ioc : s ∈ Set.Ioc 0 P.L := ⟨hs.1, hs.2.le⟩
    have hr1p : 0 < P.r₁ s := P.hr1_pos s hs_Ioc
    have hr2p : 0 < P.r₂ s := P.hr2_pos s hs_Icc
    have hd1 : HasDerivAt (fun t => (P.r₁ t) ^ (p + 1))
        (((p + 1 : ℕ) : ℝ) * (P.r₁ s) ^ p * Real.cos (P.θ s)) s := by
      have h := (hasDerivAt_pow (p + 1) (P.r₁ s)).comp s (P.hr1_deriv s hs_Icc)
      simpa [Function.comp_def] using h
    have hd2 : HasDerivAt (fun t => (P.r₂ t) ^ q)
        ((q : ℝ) * (P.r₂ s) ^ (q - 1) * Real.sin (P.θ s)) s := by
      have h := (hasDerivAt_pow q (P.r₂ s)).comp s (P.hr2_deriv s hs_Icc)
      simpa [Function.comp_def] using h
    have hd3 : HasDerivAt (fun t => Real.cos (P.θ t))
        (-Real.sin (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
          (p : ℝ) * Real.sin (P.θ s) / P.r₁ s)) s := by
      have h := (Real.hasDerivAt_cos (P.θ s)).comp s (P.hθ_deriv_pos s hs_Ioc)
      simpa [Function.comp_def] using h
    have hmul : HasDerivAt g₁
        ((((p + 1 : ℕ) : ℝ) * (P.r₁ s) ^ p * Real.cos (P.θ s) * (P.r₂ s) ^ q +
          (P.r₁ s) ^ (p + 1) * ((q : ℝ) * (P.r₂ s) ^ (q - 1) * Real.sin (P.θ s))) * Real.cos (P.θ s) +
          (P.r₁ s) ^ (p + 1) * (P.r₂ s) ^ q *
            (-Real.sin (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
              (p : ℝ) * Real.sin (P.θ s) / P.r₁ s))) s := by
      simpa [g₁, Pi.mul_def] using (hd1.mul hd2).mul hd3
    have heq_d : (((p + 1 : ℕ) : ℝ) * (P.r₁ s) ^ p * Real.cos (P.θ s) * (P.r₂ s) ^ q +
        (P.r₁ s) ^ (p + 1) * ((q : ℝ) * (P.r₂ s) ^ (q - 1) * Real.sin (P.θ s))) * Real.cos (P.θ s) +
        (P.r₁ s) ^ (p + 1) * (P.r₂ s) ^ q *
          (-Real.sin (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
            (p : ℝ) * Real.sin (P.θ s) / P.r₁ s)) =
        w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2) := by
      have hq_pow : (P.r₂ s) ^ q = (P.r₂ s) ^ (q - 1) * P.r₂ s := by
        rw [← pow_succ, Nat.sub_add_cancel hq]
      have hsin2 : Real.sin (P.θ s) ^ 2 = 1 - Real.cos (P.θ s) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (P.θ s)]
      dsimp [w]
      rw [pow_succ, hq_pow]
      push_cast
      field_simp [hr1p.ne', hr2p.ne']
      ring_nf
      rw [hsin2]
      ring
    rwa [heq_d] at hmul
  have hg₂_deriv : ∀ s ∈ Set.Ioo 0 P.L,
      HasDerivAt g₂ (w s * ((q : ℝ) + (Real.sin (P.θ s)) ^ 2)) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 P.L := ⟨hs.1.le, hs.2.le⟩
    have hs_Ioc : s ∈ Set.Ioc 0 P.L := ⟨hs.1, hs.2.le⟩
    have hr1p : 0 < P.r₁ s := P.hr1_pos s hs_Ioc
    have hr2p : 0 < P.r₂ s := P.hr2_pos s hs_Icc
    have hd1 : HasDerivAt (fun t => (P.r₁ t) ^ p)
        ((p : ℝ) * (P.r₁ s) ^ (p - 1) * Real.cos (P.θ s)) s := by
      have h := (hasDerivAt_pow p (P.r₁ s)).comp s (P.hr1_deriv s hs_Icc)
      simpa [Function.comp_def] using h
    have hd2 : HasDerivAt (fun t => (P.r₂ t) ^ (q + 1))
        (((q + 1 : ℕ) : ℝ) * (P.r₂ s) ^ q * Real.sin (P.θ s)) s := by
      have h := (hasDerivAt_pow (q + 1) (P.r₂ s)).comp s (P.hr2_deriv s hs_Icc)
      simpa [Function.comp_def] using h
    have hd3 : HasDerivAt (fun t => Real.sin (P.θ t))
        (Real.cos (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
          (p : ℝ) * Real.sin (P.θ s) / P.r₁ s)) s := by
      have h := (Real.hasDerivAt_sin (P.θ s)).comp s (P.hθ_deriv_pos s hs_Ioc)
      simpa [Function.comp_def] using h
    have hmul : HasDerivAt g₂
        (((p : ℝ) * (P.r₁ s) ^ (p - 1) * Real.cos (P.θ s) * (P.r₂ s) ^ (q + 1) +
          (P.r₁ s) ^ p * (((q + 1 : ℕ) : ℝ) * (P.r₂ s) ^ q * Real.sin (P.θ s))) * Real.sin (P.θ s) +
          (P.r₁ s) ^ p * (P.r₂ s) ^ (q + 1) *
            (Real.cos (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
              (p : ℝ) * Real.sin (P.θ s) / P.r₁ s))) s := by
      simpa [g₂, Pi.mul_def] using (hd1.mul hd2).mul hd3
    have heq_d : ((p : ℝ) * (P.r₁ s) ^ (p - 1) * Real.cos (P.θ s) * (P.r₂ s) ^ (q + 1) +
        (P.r₁ s) ^ p * (((q + 1 : ℕ) : ℝ) * (P.r₂ s) ^ q * Real.sin (P.θ s))) * Real.sin (P.θ s) +
        (P.r₁ s) ^ p * (P.r₂ s) ^ (q + 1) *
          (Real.cos (P.θ s) * ((q : ℝ) * Real.cos (P.θ s) / P.r₂ s -
            (p : ℝ) * Real.sin (P.θ s) / P.r₁ s)) =
        w s * ((q : ℝ) + (Real.sin (P.θ s)) ^ 2) := by
      have hp_pow : (P.r₁ s) ^ p = (P.r₁ s) ^ (p - 1) * P.r₁ s := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      have hcos2 : Real.cos (P.θ s) ^ 2 = 1 - Real.sin (P.θ s) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (P.θ s)]
      dsimp [w]
      rw [pow_succ (P.r₂ s), hp_pow]
      push_cast
      field_simp [hr1p.ne', hr2p.ne']
      ring_nf
      rw [hcos2]
      ring
    rwa [heq_d] at hmul
  -- Integrate g₁' and g₂' on [0, L] using integral_eq_sub_of_hasDerivAt_of_le
  have hint_g1 : IntervalIntegrable (fun s => w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2))
      MeasureTheory.volume 0 P.L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le P.hL.le]
    exact hw_cont.mul (continuousOn_const.add ((Real.continuous_cos.comp_continuousOn P.hθ_cont).pow 2))
  have hint_g2 : IntervalIntegrable (fun s => w s * ((q : ℝ) + (Real.sin (P.θ s)) ^ 2))
      MeasureTheory.volume 0 P.L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le P.hL.le]
    exact hw_cont.mul (continuousOn_const.add ((Real.continuous_sin.comp_continuousOn P.hθ_cont).pow 2))
  have hI1 : ∫ s in (0 : ℝ)..P.L, w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2) = g₁ P.L - g₁ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.hL.le hg₁_cont
      (fun s hs => hg₁_deriv s hs) hint_g1
  have hI2 : ∫ s in (0 : ℝ)..P.L, w s * ((q : ℝ) + (Real.sin (P.θ s)) ^ 2) = g₂ P.L - g₂ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.hL.le hg₂_cont
      (fun s hs => hg₂_deriv s hs) hint_g2
  have hg1_0 : g₁ 0 = 0 := by simp [g₁, P.hr1_zero]
  have hg2_0 : g₂ 0 = 0 := by simp [g₂, P.hr1_zero, zero_pow (by omega : p ≠ 0)]
  have hg1_L : g₁ P.L = P.profileBdy * P.boundaryX := by
    have hR_def : Real.sqrt ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) = R := rfl
    dsimp [g₁, OpqMinimalProfile.profileBdy]
    rw [hR_def, pow_succ, hx_eq, hr1L_eq]
    ring
  have hg2_L : g₂ P.L = P.profileBdy * (1 - P.boundaryX) := by
    have hR_def : Real.sqrt ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) = R := rfl
    dsimp [g₂, OpqMinimalProfile.profileBdy]
    rw [hR_def, pow_succ, hx_eq, hr2L_eq]
    have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
    have h1 : 1 - (Real.cos (P.θ P.L)) ^ 2 = (Real.sin (P.θ P.L)) ^ 2 := by linarith
    rw [h1]; ring
  -- Sum hI1 + hI2 gives Minkowski identity: (p + q + 1) * profileVol = profileBdy!
  have hmink : P.profileBdy = ((p + q + 1 : ℕ) : ℝ) * P.profileVol := by
    have hsum := congrArg₂ (· + ·) hI1 hI2
    rw [← intervalIntegral.integral_add hint_g1 hint_g2, hg1_0, hg2_0, sub_zero, sub_zero, hg1_L, hg2_L] at hsum
    have hsimp : (fun s => w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2) +
        w s * ((q : ℝ) + (Real.sin (P.θ s)) ^ 2)) =
        (fun s => ((p + q + 1 : ℕ) : ℝ) * w s) := by
      ext s
      have hsc := Real.sin_sq_add_cos_sq (P.θ s)
      push_cast
      calc
        w s * ((p : ℝ) + Real.cos (P.θ s) ^ 2) + w s * ((q : ℝ) + Real.sin (P.θ s) ^ 2)
          = w s * ((p : ℝ) + (q : ℝ) + (Real.sin (P.θ s) ^ 2 + Real.cos (P.θ s) ^ 2)) := by ring
        _ = ((p : ℝ) + (q : ℝ) + 1) * w s := by rw [hsc]; ring
    rw [hsimp, intervalIntegral.integral_const_mul] at hsum
    unfold OpqMinimalProfile.profileVol
    dsimp [w] at hsum
    linarith
  have hbdy_pos : 0 < P.profileBdy := by
    unfold OpqMinimalProfile.profileBdy
    exact mul_pos (mul_pos (pow_pos hr1L p) (pow_pos hr2L q)) hR_pos
  have hvol_pos : 0 < P.profileVol := by
    have hn_pos : (0 : ℝ) < ((p + q + 1 : ℕ) : ℝ) := by positivity
    nlinarith [hmink]
  -- Strict projection bounds: p * profileVol < ∫ w(s) * (p + cos² θ) < (p + 1) * profileVol
  have hint_w : IntervalIntegrable w MeasureTheory.volume 0 P.L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le P.hL.le]; exact hw_cont
  have hint_cos : IntervalIntegrable (fun s => w s * (Real.cos (P.θ s)) ^ 2)
      MeasureTheory.volume 0 P.L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le P.hL.le]
    exact hw_cont.mul ((Real.continuous_cos.comp_continuousOn P.hθ_cont).pow 2)
  have hcos_pos : 0 < ∫ s in (0 : ℝ)..P.L, w s * (Real.cos (P.θ s)) ^ 2 := by
    refine intervalIntegral.integral_pos P.hL
      (hw_cont.mul ((Real.continuous_cos.comp_continuousOn P.hθ_cont).pow 2)) ?_ ?_
    · intro s hs
      have hw_nn : 0 ≤ w s :=
        mul_nonneg (pow_nonneg (P.hr1_pos s hs).le p)
          (pow_nonneg (P.hr2_pos s ⟨hs.1.le, hs.2⟩).le q)
      exact mul_nonneg hw_nn (sq_nonneg _)
    · refine ⟨P.L, ⟨P.hL.le, le_rfl⟩, ?_⟩
      exact mul_pos (mul_pos (pow_pos hr1L p) (pow_pos hr2L q)) (pow_pos hcosL 2)
  have hsin_pos : 0 < ∫ s in (0 : ℝ)..P.L, w s * (Real.sin (P.θ s)) ^ 2 := by
    refine intervalIntegral.integral_pos P.hL
      (hw_cont.mul ((Real.continuous_sin.comp_continuousOn P.hθ_cont).pow 2)) ?_ ?_
    · intro s hs
      have hw_nn : 0 ≤ w s :=
        mul_nonneg (pow_nonneg (P.hr1_pos s hs).le p)
          (pow_nonneg (P.hr2_pos s ⟨hs.1.le, hs.2⟩).le q)
      exact mul_nonneg hw_nn (sq_nonneg _)
    · refine ⟨P.L, ⟨P.hL.le, le_rfl⟩, ?_⟩
      exact mul_pos (mul_pos (pow_pos hr1L p) (pow_pos hr2L q)) (pow_pos hsinL 2)
  have hI1_split : P.profileBdy * P.boundaryX =
      (p : ℝ) * P.profileVol + ∫ s in (0 : ℝ)..P.L, w s * (Real.cos (P.θ s)) ^ 2 := by
    have h1 : P.profileBdy * P.boundaryX = ∫ s in (0 : ℝ)..P.L, w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2) := by
      rw [hI1, hg1_0, sub_zero, hg1_L]
    rw [h1]
    have hfun : (fun s => w s * ((p : ℝ) + (Real.cos (P.θ s)) ^ 2)) =
        (fun s => (p : ℝ) * w s + w s * (Real.cos (P.θ s)) ^ 2) := by ext s; ring
    rw [hfun, intervalIntegral.integral_add (hint_w.const_mul (p : ℝ)) hint_cos,
        intervalIntegral.integral_const_mul]
    rfl
  have hcos_lt_vol : ∫ s in (0 : ℝ)..P.L, w s * (Real.cos (P.θ s)) ^ 2 < P.profileVol := by
    have hsum : (∫ s in (0 : ℝ)..P.L, w s * (Real.cos (P.θ s)) ^ 2) +
        (∫ s in (0 : ℝ)..P.L, w s * (Real.sin (P.θ s)) ^ 2) = P.profileVol := by
      have hint_sin : IntervalIntegrable (fun s => w s * (Real.sin (P.θ s)) ^ 2)
          MeasureTheory.volume 0 P.L := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le P.hL.le]
        exact hw_cont.mul ((Real.continuous_sin.comp_continuousOn P.hθ_cont).pow 2)
      rw [← intervalIntegral.integral_add hint_cos hint_sin]
      have hfun : (fun s => w s * (Real.cos (P.θ s)) ^ 2 + w s * (Real.sin (P.θ s)) ^ 2) = w := by
        ext s
        calc
          w s * Real.cos (P.θ s) ^ 2 + w s * Real.sin (P.θ s) ^ 2
            = w s * (Real.sin (P.θ s) ^ 2 + Real.cos (P.θ s) ^ 2) := by ring
          _ = w s := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hfun]; rfl
    linarith
  have hgt_p : (p : ℝ) < ((p + q + 1 : ℕ) : ℝ) * P.boundaryX := by
    have hmul_lt : (p : ℝ) * P.profileVol < ((p + q + 1 : ℕ) : ℝ) * P.boundaryX * P.profileVol := by
      have hEq : ((p + q + 1 : ℕ) : ℝ) * P.boundaryX * P.profileVol = P.profileBdy * P.boundaryX := by
        rw [hmink]; ring
      rw [hEq, hI1_split]; linarith
    exact lt_of_mul_lt_mul_right hmul_lt hvol_pos.le
  have hlt_p1 : ((p + q + 1 : ℕ) : ℝ) * P.boundaryX < (p : ℝ) + 1 := by
    have hmul_lt : ((p + q + 1 : ℕ) : ℝ) * P.boundaryX * P.profileVol < ((p : ℝ) + 1) * P.profileVol := by
      have hEq : ((p + q + 1 : ℕ) : ℝ) * P.boundaryX * P.profileVol = P.profileBdy * P.boundaryX := by
        rw [hmink]; ring
      rw [hEq, hI1_split]; linarith
    exact lt_of_mul_lt_mul_right hmul_lt hvol_pos.le
  exact ⟨hvol_pos, hmink, hx_pos, hx_lt1, hgt_p, hlt_p1⟩

/-! ### 3. Ruling out the Clifford ray `x_k ≠ p / (p + q)` by ODE uniqueness -/

private def opqODEField (p q : ℕ) : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun _ x => (Real.cos x.2.2, Real.sin x.2.2,
    (q : ℝ) * Real.cos x.2.2 / x.2.1 - (p : ℝ) * Real.sin x.2.2 / x.1)

private lemma opqODEField_lipschitzOn {p q : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzOnWith K (opqODEField p q 0)
      {x : ℝ × ℝ × ℝ | δ ≤ x.1 ∧ δ ≤ x.2.1} := by
  set C : ℝ := max 1 (((q : ℝ) + (p : ℝ)) * (1 / δ + 1 / δ ^ 2))
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  let K : NNReal := ⟨C, hC⟩
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx1 : δ ≤ x.1 := hx.1
  have hx2 : δ ≤ x.2.1 := hx.2
  have hy1 : δ ≤ y.1 := hy.1
  have hy2 : δ ≤ y.2.1 := hy.2
  have hx1p : 0 < x.1 := lt_of_lt_of_le hδ hx1
  have hx2p : 0 < x.2.1 := lt_of_lt_of_le hδ hx2
  have hy1p : 0 < y.1 := lt_of_lt_of_le hδ hy1
  have hy2p : 0 < y.2.1 := lt_of_lt_of_le hδ hy2
  set d := dist x y
  have hd_nn : 0 ≤ d := dist_nonneg
  have hd1 : |x.1 - y.1| ≤ d := by
    dsimp [d]; rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hd2 : |x.2.1 - y.2.1| ≤ d := by
    dsimp [d]; rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hd3 : |x.2.2 - y.2.2| ≤ d := by
    dsimp [d]; rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hcos_d : |Real.cos x.2.2 - Real.cos y.2.2| ≤ d :=
    le_trans (Real.abs_cos_sub_cos_le x.2.2 y.2.2) hd3
  have hsin_d : |Real.sin x.2.2 - Real.sin y.2.2| ≤ d :=
    le_trans (Real.abs_sin_sub_sin_le x.2.2 y.2.2) hd3
  -- Bound the third coordinate
  have hq_term : |Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1| ≤ (1 / δ + 1 / δ ^ 2) * d := by
    have hsplit : Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1 =
        (Real.cos x.2.2 - Real.cos y.2.2) / x.2.1 +
        Real.cos y.2.2 * (y.2.1 - x.2.1) / (x.2.1 * y.2.1) := by
      field_simp [hx2p.ne', hy2p.ne']; ring
    rw [hsplit]
    have h1 : |(Real.cos x.2.2 - Real.cos y.2.2) / x.2.1| ≤ (1 / δ) * d := by
      rw [abs_div, abs_of_pos hx2p, div_eq_inv_mul, one_div]
      exact mul_le_mul (inv_anti₀ hδ hx2) hcos_d (abs_nonneg _) (inv_nonneg.mpr hδ.le)
    have h2 : |Real.cos y.2.2 * (y.2.1 - x.2.1) / (x.2.1 * y.2.1)| ≤ (1 / δ ^ 2) * d := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hx2p hy2p), div_eq_inv_mul, one_div]
      have hnum : |Real.cos y.2.2| * |y.2.1 - x.2.1| ≤ d := by
        calc
          |Real.cos y.2.2| * |y.2.1 - x.2.1| ≤ 1 * |y.2.1 - x.2.1| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |x.2.1 - y.2.1| := by rw [one_mul, abs_sub_comm]
          _ ≤ d := hd2
      have hden : (x.2.1 * y.2.1)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hδ 2) (by nlinarith)
      exact mul_le_mul hden hnum (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (sq_nonneg δ))
    linarith [abs_add_le ((Real.cos x.2.2 - Real.cos y.2.2) / x.2.1)
      (Real.cos y.2.2 * (y.2.1 - x.2.1) / (x.2.1 * y.2.1))]
  have hp_term : |Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1| ≤ (1 / δ + 1 / δ ^ 2) * d := by
    have hsplit : Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1 =
        (Real.sin x.2.2 - Real.sin y.2.2) / x.1 +
        Real.sin y.2.2 * (y.1 - x.1) / (x.1 * y.1) := by
      field_simp [hx1p.ne', hy1p.ne']; ring
    rw [hsplit]
    have h1 : |(Real.sin x.2.2 - Real.sin y.2.2) / x.1| ≤ (1 / δ) * d := by
      rw [abs_div, abs_of_pos hx1p, div_eq_inv_mul, one_div]
      exact mul_le_mul (inv_anti₀ hδ hx1) hsin_d (abs_nonneg _) (inv_nonneg.mpr hδ.le)
    have h2 : |Real.sin y.2.2 * (y.1 - x.1) / (x.1 * y.1)| ≤ (1 / δ ^ 2) * d := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hx1p hy1p), div_eq_inv_mul, one_div]
      have hnum : |Real.sin y.2.2| * |y.1 - x.1| ≤ d := by
        calc
          |Real.sin y.2.2| * |y.1 - x.1| ≤ 1 * |y.1 - x.1| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |x.1 - y.1| := by rw [one_mul, abs_sub_comm]
          _ ≤ d := hd1
      have hden : (x.1 * y.1)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hδ 2) (by nlinarith)
      exact mul_le_mul hden hnum (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (sq_nonneg δ))
    linarith [abs_add_le ((Real.sin x.2.2 - Real.sin y.2.2) / x.1)
      (Real.sin y.2.2 * (y.1 - x.1) / (x.1 * y.1))]
  have h3 : |((q : ℝ) * Real.cos x.2.2 / x.2.1 - (p : ℝ) * Real.sin x.2.2 / x.1) -
      ((q : ℝ) * Real.cos y.2.2 / y.2.1 - (p : ℝ) * Real.sin y.2.2 / y.1)| ≤ C * d := by
    have hrew : ((q : ℝ) * Real.cos x.2.2 / x.2.1 - (p : ℝ) * Real.sin x.2.2 / x.1) -
        ((q : ℝ) * Real.cos y.2.2 / y.2.1 - (p : ℝ) * Real.sin y.2.2 / y.1) =
        (q : ℝ) * (Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1) -
        (p : ℝ) * (Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1) := by ring
    rw [hrew]
    have hle1 : |(q : ℝ) * (Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1) -
        (p : ℝ) * (Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1)| ≤
        (q : ℝ) * |Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1| +
        (p : ℝ) * |Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1| := by
      calc
        |(q : ℝ) * (Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1) -
            (p : ℝ) * (Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1)|
          ≤ |(q : ℝ) * (Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1)| +
            |(p : ℝ) * (Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1)| := abs_sub _ _
        _ = (q : ℝ) * |Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1| +
            (p : ℝ) * |Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1| := by
          simp only [abs_mul, Nat.abs_cast]
    have hle2 : (q : ℝ) * |Real.cos x.2.2 / x.2.1 - Real.cos y.2.2 / y.2.1| +
        (p : ℝ) * |Real.sin x.2.2 / x.1 - Real.sin y.2.2 / y.1| ≤
        ((q : ℝ) + (p : ℝ)) * (1 / δ + 1 / δ ^ 2) * d := by
      have := mul_le_mul_of_nonneg_left hq_term (Nat.cast_nonneg q)
      have := mul_le_mul_of_nonneg_left hp_term (Nat.cast_nonneg p)
      linarith
    have hC2 : ((q : ℝ) + (p : ℝ)) * (1 / δ + 1 / δ ^ 2) ≤ C := le_max_right _ _
    calc
      _ ≤ ((q : ℝ) + (p : ℝ)) * (1 / δ + 1 / δ ^ 2) * d := le_trans hle1 hle2
      _ ≤ C * d := mul_le_mul_of_nonneg_right hC2 hd_nn
  change max (dist (Real.cos x.2.2) (Real.cos y.2.2))
      (max (dist (Real.sin x.2.2) (Real.sin y.2.2))
        (dist ((q : ℝ) * Real.cos x.2.2 / x.2.1 - (p : ℝ) * Real.sin x.2.2 / x.1)
              ((q : ℝ) * Real.cos y.2.2 / y.2.1 - (p : ℝ) * Real.sin y.2.2 / y.1))) ≤ C * d
  have h1C : 1 ≤ C := le_max_left _ _
  simp only [Real.dist_eq]
  exact max_le (le_trans hcos_d (by nlinarith))
    (max_le (le_trans hsin_d (by nlinarith)) h3)

private lemma opq_ne_clifford {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (P : OpqMinimalProfile p q) :
    P.boundaryX ≠ (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
  intro hEq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  have htrap := opq_theta_trapped hp hq P
  have hθL := htrap P.L ⟨P.hL, le_rfl⟩
  have hr1L : 0 < P.r₁ P.L := P.hr1_pos P.L ⟨P.hL, le_rfl⟩
  have hr2L : 0 < P.r₂ P.L := P.hr2_pos P.L ⟨P.hL.le, le_rfl⟩
  have hcosL : 0 < Real.cos (P.θ P.L) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθL.1, Real.pi_pos], hθL.2⟩
  have hsinL : 0 < Real.sin (P.θ P.L) := Real.sin_pos_of_pos_of_lt_pi hθL.1 (by linarith [hθL.2, Real.pi_pos])
  set R := Real.sqrt ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2 := Real.sq_sqrt (by positivity)
  have hr1L_eq : P.r₁ P.L = R * Real.cos (P.θ P.L) := by
    have hsq : (P.r₁ P.L) ^ 2 = (R * Real.cos (P.θ P.L)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
      calc
        (P.r₁ P.L) ^ 2 = (P.r₁ P.L) ^ 2 * (Real.sin (P.θ P.L) ^ 2 + Real.cos (P.θ P.L) ^ 2) := by
          rw [hsc, mul_one]
        _ = (P.r₁ P.L * Real.sin (P.θ P.L)) ^ 2 + (P.r₁ P.L) ^ 2 * Real.cos (P.θ P.L) ^ 2 := by ring
        _ = (P.r₂ P.L * Real.cos (P.θ P.L)) ^ 2 + (P.r₁ P.L) ^ 2 * Real.cos (P.θ P.L) ^ 2 := by
          rw [P.hfb_orth]
        _ = ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) * Real.cos (P.θ P.L) ^ 2 := by ring
        _ = (R * Real.cos (P.θ P.L)) ^ 2 := by rw [mul_pow, hR_sq]
    nlinarith [mul_pos hR_pos hcosL]
  have hr2L_eq : P.r₂ P.L = R * Real.sin (P.θ P.L) := by
    have hsq : (P.r₂ P.L) ^ 2 = (R * Real.sin (P.θ P.L)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
      calc
        (P.r₂ P.L) ^ 2 = (P.r₂ P.L) ^ 2 * (Real.sin (P.θ P.L) ^ 2 + Real.cos (P.θ P.L) ^ 2) := by
          rw [hsc, mul_one]
        _ = (P.r₂ P.L) ^ 2 * Real.sin (P.θ P.L) ^ 2 + (P.r₂ P.L * Real.cos (P.θ P.L)) ^ 2 := by ring
        _ = (P.r₂ P.L) ^ 2 * Real.sin (P.θ P.L) ^ 2 + (P.r₁ P.L * Real.sin (P.θ P.L)) ^ 2 := by
          rw [← P.hfb_orth]
        _ = ((P.r₁ P.L) ^ 2 + (P.r₂ P.L) ^ 2) * Real.sin (P.θ P.L) ^ 2 := by ring
        _ = (R * Real.sin (P.θ P.L)) ^ 2 := by rw [mul_pow, hR_sq]
    nlinarith [mul_pos hR_pos hsinL]
  -- From boundaryX = p / (p + q), deduce cos²(θ L) = p/(p+q), sin²(θ L) = q/(p+q)
  have hcos_sq : (Real.cos (P.θ P.L)) ^ 2 = (p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    have hx : P.boundaryX = (Real.cos (P.θ P.L)) ^ 2 := by
      unfold OpqMinimalProfile.boundaryX; rw [← hR_sq, hr1L_eq, mul_pow]; field_simp [hR_pos.ne']
    linarith
  have hsin_sq : (Real.sin (P.θ P.L)) ^ 2 = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    have hsc := Real.sin_sq_add_cos_sq (P.θ P.L)
    rw [hcos_sq] at hsc
    field_simp [hpq_pos.ne'] at hsc ⊢
    linarith
  -- Hence q * cos(θ L) / sin(θ L) = p * sin(θ L) / cos(θ L), so Clifford ray solves the ODE!
  have hcliff_bal : (q : ℝ) * (Real.cos (P.θ P.L)) ^ 2 = (p : ℝ) * (Real.sin (P.θ P.L)) ^ 2 := by
    rw [hcos_sq, hsin_sq]; ring
  set θs := P.θ P.L
  set u : ℝ → ℝ × ℝ × ℝ := fun s => (P.r₁ s, P.r₂ s, P.θ s)
  set v : ℝ → ℝ × ℝ × ℝ := fun s => ((R + s - P.L) * Real.cos θs, (R + s - P.L) * Real.sin θs, θs)
  have huL_eq_vL : u P.L = v P.L := by
    dsimp [u, v, θs]
    rw [add_sub_cancel_right, hr1L_eq, hr2L_eq]
  -- On every [a, L] with max 0 (L - R) < a ≤ L, u = v by ODE_solution_unique_of_mem_Icc_left!
  set a0 := max (0 : ℝ) (P.L - R)
  have ha0_lt : a0 < P.L := max_lt P.hL (by linarith)
  have hEq_open : ∀ a : ℝ, a0 < a → a ≤ P.L → ∀ s ∈ Set.Icc a P.L, u s = v s := by
    intro a ha haL
    have ha_pos : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
    have ha_gt_LR : P.L - R < a := lt_of_le_of_lt (le_max_right _ _) ha
    -- Lower bound δ > 0 for r₁, r₂ of both u and v on compact [a, L]
    have hmin1 : ∃ m1 : ℝ, 0 < m1 ∧ ∀ s ∈ Set.Icc a P.L, m1 ≤ P.r₁ s := by
      obtain ⟨s1, hs1, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr haL)
        (P.hr1_cont.mono (fun t ht => ⟨le_trans ha_pos.le ht.1, ht.2⟩))
      exact ⟨P.r₁ s1, P.hr1_pos s1 ⟨lt_of_lt_of_le ha_pos hs1.1, hs1.2⟩, fun t ht => hmin ht⟩
    have hmin2 : ∃ m2 : ℝ, 0 < m2 ∧ ∀ s ∈ Set.Icc a P.L, m2 ≤ P.r₂ s := by
      obtain ⟨s2, hs2, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr haL)
        (P.hr2_cont.mono (fun t ht => ⟨le_trans ha_pos.le ht.1, ht.2⟩))
      exact ⟨P.r₂ s2, P.hr2_pos s2 ⟨le_trans ha_pos.le hs2.1, hs2.2⟩, fun t ht => hmin ht⟩
    obtain ⟨m1, hm1, hm1_le⟩ := hmin1
    obtain ⟨m2, hm2, hm2_le⟩ := hmin2
    set δ := min (min m1 m2) (min ((R + a - P.L) * Real.cos θs) ((R + a - P.L) * Real.sin θs))
    have hδ : 0 < δ := lt_min (lt_min hm1 hm2)
      (lt_min (mul_pos (by linarith) hcosL) (mul_pos (by linarith) hsinL))
    obtain ⟨K, hK⟩ := opqODEField_lipschitzOn (p := p) (q := q) hδ
    refine ODE_solution_unique_of_mem_Icc_left (K := K) (v := opqODEField p q)
      (s := fun _ => {x : ℝ × ℝ × ℝ | δ ≤ x.1 ∧ δ ≤ x.2.1}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ huL_eq_vL
    · intro t _; exact hK
    · exact (P.hr1_cont.mono (fun t ht => ⟨le_trans ha_pos.le ht.1, ht.2⟩)).prodMk
        ((P.hr2_cont.mono (fun t ht => ⟨le_trans ha_pos.le ht.1, ht.2⟩)).prodMk
          (P.hθ_cont.mono (fun t ht => ⟨le_trans ha_pos.le ht.1, ht.2⟩)))
    · intro t ht
      have ht_Icc : t ∈ Set.Icc 0 P.L := ⟨le_trans ha_pos.le ht.1.le, ht.2⟩
      have ht_Ioc : t ∈ Set.Ioc 0 P.L := ⟨lt_trans ha_pos ht.1, ht.2⟩
      exact ((P.hr1_deriv t ht_Icc).prodMk
        ((P.hr2_deriv t ht_Icc).prodMk (P.hθ_deriv_pos t ht_Ioc))).hasDerivWithinAt
    · intro t ht
      have htIcc : t ∈ Set.Icc a P.L := ⟨ht.1.le, ht.2⟩
      exact ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hm1_le t htIcc),
        le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (hm2_le t htIcc)⟩
    · exact (((continuous_const.add continuous_id).sub continuous_const).mul continuous_const).continuousOn.prodMk
        ((((continuous_const.add continuous_id).sub continuous_const).mul continuous_const).continuousOn.prodMk
          continuousOn_const)
    · intro t ht
      have hrad_pos : 0 < R + t - P.L := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ => (R + s - P.L) * Real.cos θs) (Real.cos θs) t := by
        simpa using (((hasDerivAt_id t).const_add R).sub_const P.L).mul_const (Real.cos θs)
      have hd2 : HasDerivAt (fun s : ℝ => (R + s - P.L) * Real.sin θs) (Real.sin θs) t := by
        simpa using (((hasDerivAt_id t).const_add R).sub_const P.L).mul_const (Real.sin θs)
      have hd3 : HasDerivAt (fun _ : ℝ => θs)
          ((q : ℝ) * Real.cos θs / ((R + t - P.L) * Real.sin θs) -
            (p : ℝ) * Real.sin θs / ((R + t - P.L) * Real.cos θs)) t := by
        have hzero : (q : ℝ) * Real.cos θs / ((R + t - P.L) * Real.sin θs) -
            (p : ℝ) * Real.sin θs / ((R + t - P.L) * Real.cos θs) = 0 := by
          field_simp [hrad_pos.ne', hcosL.ne', hsinL.ne']
          linarith [hcliff_bal]
        rw [hzero]
        exact hasDerivAt_const t θs
      exact (hd1.prodMk (hd2.prodMk hd3)).hasDerivWithinAt
    · intro t ht
      exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hcosL.le),
        le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hsinL.le)⟩
  -- Take limit s → a0⁺ by continuity of u and v on [0, L]!
  have ha0_mem : a0 ∈ Set.Icc 0 P.L := ⟨le_max_left _ _, ha0_lt.le⟩
  have hu_tend : Tendsto u (𝓝[>] a0) (𝓝 (u a0)) := by
    have hcu : ContinuousOn u (Set.Icc 0 P.L) :=
      P.hr1_cont.prodMk (P.hr2_cont.prodMk P.hθ_cont)
    refine (hcu a0 ha0_mem).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT ha0_lt)
      (fun x hx => ⟨le_trans (le_max_left _ _) hx.1.le, hx.2.le⟩)
  have hv_tend : Tendsto v (𝓝[>] a0) (𝓝 (v a0)) := by
    have hcv : Continuous v :=
      (((continuous_const.add continuous_id).sub continuous_const).mul continuous_const).prodMk
        ((((continuous_const.add continuous_id).sub continuous_const).mul continuous_const).prodMk
          continuous_const)
    exact hcv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : u =ᶠ[𝓝[>] a0] v := by
    filter_upwards [Ioo_mem_nhdsGT ha0_lt] with s hs
    exact hEq_open s hs.1 hs.2.le s ⟨le_rfl, hs.2.le⟩
  have hu_a0 : u a0 = v a0 := tendsto_nhds_unique (hu_tend.congr' hev_eq) hv_tend
  -- All three cases (L < R, L = R, L > R) yield an immediate contradiction!
  rcases lt_trichotomy P.L R with hLR | hLR | hLR
  · -- L < R: a0 = 0, so r₁(0) = (R - L) cos θs > 0, contradicting r₁(0) = 0!
    have ha0_0 : a0 = 0 := max_eq_left (by linarith)
    have h1 := congrArg Prod.fst hu_a0
    dsimp [u, v] at h1
    rw [ha0_0, P.hr1_zero] at h1
    have hpos : 0 < (R + 0 - P.L) * Real.cos θs := mul_pos (by linarith) hcosL
    linarith
  · -- L = R: a0 = 0, so r₂(0) = 0, contradicting r₂(0) = 1!
    have ha0_0 : a0 = 0 := max_eq_left (by linarith)
    have h2 := congrArg (fun x => x.2.1) hu_a0
    dsimp [u, v] at h2
    rw [ha0_0, P.hr2_zero, hLR] at h2
    simp at h2
  · -- L > R: a0 = L - R ∈ (0, L), so r₂(a0) = 0, contradicting r₂(a0) > 0!
    have ha0_LR : a0 = P.L - R := max_eq_right (by linarith)
    have h2 := congrArg (fun x => x.2.1) hu_a0
    dsimp [u, v] at h2
    rw [ha0_LR] at h2
    have hr2_a0 : 0 < P.r₂ a0 := P.hr2_pos a0 ha0_mem
    rw [ha0_LR] at hr2_a0
    have hzero : R + (P.L - R) - P.L = 0 := by ring
    rw [hzero, zero_mul] at h2
    linarith

/-! ### 4. Boundary curvature and first-spherical-harmonic instability -/

private lemma opqBdyIISq_eq {p q : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    opqBdyIISq p q x = ((p : ℝ) - ((p : ℝ) + (q : ℝ)) * x) ^ 2 / (x * (1 - x)) := by
  unfold opqBdyIISq
  have h1x : 0 < 1 - x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1x : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
  have hinner : (p : ℝ) * (Real.sqrt (1 - x) / Real.sqrt x) -
      (q : ℝ) * (Real.sqrt x / Real.sqrt (1 - x)) =
      ((p : ℝ) - ((p : ℝ) + (q : ℝ)) * x) / (Real.sqrt x * Real.sqrt (1 - x)) := by
    field_simp [hsx.ne', hs1x.ne']
    rw [Real.sq_sqrt hx0.le, Real.sq_sqrt h1x.le]
    ring
  rw [hinner, div_pow, mul_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt h1x.le]

/-! ### 5. Main Theorem 5.8 Assembly -/

/-- Proof of **Theorem 5.8** (`fs:thm:opq-hypersurfaces`, `fold_stability.tex:213–226`, Order #3). -/
theorem thm_5_8_opq_hypersurfaces_proof (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (P : OpqMinimalProfile p q) :
    let n : ℕ := p + q + 1
    let x := P.boundaryX
    let t := (p : ℝ) - ((p : ℝ) + (q : ℝ)) * x
    P.θ0' = (q : ℝ) / ((p : ℝ) + 1) ∧
    (∀ s : ℝ, s ∈ Set.Ioc 0 P.L → 0 < P.θ s ∧ P.θ s < Real.pi / 2) ∧
    0 < P.profileVol ∧
    P.profileBdy = (n : ℝ) * P.profileVol ∧
    0 < x ∧ x < 1 ∧
    (p : ℝ) < (n : ℝ) * x ∧ (n : ℝ) * x < (p : ℝ) + 1 ∧
    x ≠ (p : ℝ) / ((p : ℝ) + (q : ℝ)) ∧
    opqBdyIISq p q x = t ^ 2 / (x * (1 - x)) ∧
    (opqEigenRayleigh p q x ((p : ℝ) / x) < 0 ∨
      opqEigenRayleigh p q x ((q : ℝ) / (1 - x)) < 0) := by
  dsimp only
  have ⟨hvol_pos, hmink, hx0, hx1, hgt_p, hlt_p1⟩ := opq_minkowski_and_projection hp hq P
  have hne := opq_ne_clifford hp hq P
  have hII := opqBdyIISq_eq (p := p) (q := q) hx0 hx1
  refine ⟨opq_theta_deriv_zero P, opq_theta_trapped hp hq P,
    hvol_pos, hmink, hx0, hx1, hgt_p, hlt_p1, hne, hII, ?_⟩
  set x := P.boundaryX
  set t := (p : ℝ) - ((p : ℝ) + (q : ℝ)) * x
  have h1x : 0 < 1 - x := by linarith
  have hden : 0 < x * (1 - x) := mul_pos hx0 h1x
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  have ht_ne : t ≠ 0 := by
    intro ht0
    apply hne
    dsimp [t] at ht0
    field_simp [hpq_pos.ne']
    linarith
  have hn_cast : ((p + q + 1 : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) + 1 := by push_cast; ring
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · -- t < 0 (i.e. x > p / (p + q)): first spherical harmonic on S^p(√x) gives I(v) / ∫ v² < 0!
    left
    unfold opqEigenRayleigh
    rw [hII]
    have hfac : (p : ℝ) / x + (t ^ 2 / (x * (1 - x)) - ((p : ℝ) + (q : ℝ))) =
        t * ((p : ℝ) + 1 - ((p + q + 1 : ℕ) : ℝ) * x) / (x * (1 - x)) := by
      rw [hn_cast]; dsimp [t]
      field_simp [hx0.ne', h1x.ne']
      ring
    rw [hfac]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht_neg (by linarith)) hden
  · -- t > 0 (i.e. x < p / (p + q)): first spherical harmonic on S^q(√(1 - x)) gives I(v) / ∫ v² < 0!
    right
    unfold opqEigenRayleigh
    rw [hII]
    have hfac : (q : ℝ) / (1 - x) + (t ^ 2 / (x * (1 - x)) - ((p : ℝ) + (q : ℝ))) =
        t * ((p : ℝ) - ((p + q + 1 : ℕ) : ℝ) * x) / (x * (1 - x)) := by
      rw [hn_cast]; dsimp [t]
      field_simp [hx0.ne', h1x.ne']
      ring
    rw [hfac]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_pos (by linarith)) hden

end OpqHypersurfacesProof
end MSS251

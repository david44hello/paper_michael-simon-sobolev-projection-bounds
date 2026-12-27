/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.SpectralBounds

@[expose] public section

/-!
# MSS251.Proofs.SpectralBounds

Complete proofs of:
- **Proposition 5.9** (`fs:prop:bhatia-davis`, `fold_stability.tex:228–242`)
- **Proposition 4.4** (`sr:prop:spectrum`, `scalar_rigidity.tex:386–430`, Abstract Sentence 9)
-/

noncomputable section

namespace MSS251
namespace SpectralBoundsProof

open MeasureTheory
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Proposition 5.9 (`fs:prop:bhatia-davis`) -/

/-- Exact discrete Bhatia–Davis variance identity:
`∑ w_i (μ_i - k)^2 = (M - k)(k - m) - ∑ w_i (M - μ_i)(μ_i - m)`. -/
private lemma bhatia_davis_identity {α : Type*} (s : Finset α) (w μ : α → ℝ) (k m M : ℝ)
    (hsum : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * μ i = k) :
    ∑ i ∈ s, w i * (μ i - k) ^ 2 =
      (M - k) * (k - m) - ∑ i ∈ s, w i * ((M - μ i) * (μ i - m)) := by
  have h1 : ∑ i ∈ s, w i * (μ i - k) ^ 2 + ∑ i ∈ s, w i * ((M - μ i) * (μ i - m)) =
      ∑ i ∈ s, w i * ((M + m - 2 * k) * μ i + (k ^ 2 - M * m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i ∈ s, w i * ((M + m - 2 * k) * μ i + (k ^ 2 - M * m)) =
      (M + m - 2 * k) * (∑ i ∈ s, w i * μ i) + (k ^ 2 - M * m) * (∑ i ∈ s, w i) := by
    have hsplit : ∀ i ∈ s, w i * ((M + m - 2 * k) * μ i + (k ^ 2 - M * m)) =
        (M + m - 2 * k) * (w i * μ i) + (k ^ 2 - M * m) * w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hmean, hsum, mul_one] at h2
  linarith

theorem prop_5_9_bhatia_davis_proof {α : Type*} {n : ℕ} (D : ConstCurvSpectralData α n) :
    let μ_min := D.supp.inf' D.hsupp D.eig
    ((∀ i ∈ D.supp, D.eig i < (n : ℝ)) → constCurvRayleigh n D.c μ_min < 0) ∧
    ((∀ i ∈ D.supp, D.eig i ≤ (n : ℝ)) →
      (∀ i ∈ D.supp, 0 ≤ constCurvRayleigh n D.c (D.eig i)) →
      (∀ i ∈ D.supp, D.eig i = μ_min ∨ D.eig i = (n : ℝ)) ∧
        D.c ^ 2 = ((n : ℝ) - 1) - μ_min) := by
  dsimp only
  set k : ℝ := (n : ℝ) - 1
  set μ_min := D.supp.inf' D.hsupp D.eig
  set μ_max := D.supp.sup' D.hsupp D.eig
  have hmin_le : ∀ i ∈ D.supp, μ_min ≤ D.eig i := fun i hi => Finset.inf'_le D.eig hi
  have hle_max : ∀ i ∈ D.supp, D.eig i ≤ μ_max := fun i hi => Finset.le_sup' D.eig hi
  have hmin_lt_k : μ_min < k := by
    by_contra hge
    push Not at hge
    have hall_ge : ∀ i ∈ D.supp, k ≤ D.eig i := fun i hi => le_trans hge (hmin_le i hi)
    have hall_eq : ∀ i ∈ D.supp, D.eig i = k := by
      have hdiff : ∑ i ∈ D.supp, D.weight i * (D.eig i - k) = 0 := by
        have hrew : ∀ i ∈ D.supp, D.weight i * (D.eig i - k) =
            D.weight i * D.eig i - k * D.weight i := fun i _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
            D.hmean, D.hweight_sum, mul_one, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
        mul_nonneg (D.hweight_pos i hi).le (sub_nonneg.mpr (hall_ge i hi)))).mp hdiff
      intro i hi
      have := mul_eq_zero.mp (hzero i hi)
      rcases this with hw | hd
      · exact absurd hw (D.hweight_pos i hi).ne'
      · linarith
    have hc0 : D.c ^ 2 = 0 := by
      rw [← D.hvar]
      exact Finset.sum_eq_zero fun i hi => by rw [hall_eq i hi, sub_self]; ring
    nlinarith [D.hc]
  have hnonneg_rem : ∀ M : ℝ, (∀ i ∈ D.supp, D.eig i ≤ M) →
      0 ≤ ∑ i ∈ D.supp, D.weight i * ((M - D.eig i) * (D.eig i - μ_min)) := fun M hM =>
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (D.hweight_pos i hi).le
        (mul_nonneg (sub_nonneg.mpr (hM i hi)) (sub_nonneg.mpr (hmin_le i hi)))
  constructor
  · -- Part 1: ∀ i ∈ supp, μ_i < n ⟹ μ_min + c² - k < 0
    intro hlt
    obtain ⟨i_max, hi_max, hmax_eq⟩ := Finset.exists_mem_eq_sup' D.hsupp D.eig
    have hmax_lt_n : μ_max < (n : ℝ) := by
      rw [show μ_max = D.eig i_max from hmax_eq]
      exact hlt i_max hi_max
    have hbd := bhatia_davis_identity D.supp D.weight D.eig k μ_min μ_max D.hweight_sum D.hmean
    rw [D.hvar] at hbd
    have hrem := hnonneg_rem μ_max hle_max
    have h1 : D.c ^ 2 ≤ (μ_max - k) * (k - μ_min) := by linarith
    have h2 : (μ_max - k) * (k - μ_min) < 1 * (k - μ_min) := by
      apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hmin_lt_k)
      dsimp [k]; linarith
    unfold constCurvRayleigh
    dsimp [k] at h1 h2
    linarith
  · -- Part 2: ∀ i ∈ supp, μ_i ≤ n and stability ⟹ 2-type on {μ_min, n} with c² = k - μ_min
    intro hle hstab
    obtain ⟨i_min, hi_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' D.hsupp D.eig
    have hstab_min : 0 ≤ μ_min + D.c ^ 2 - k := by
      have := hstab i_min hi_min
      unfold constCurvRayleigh at this
      rwa [← hmin_eq] at this
    have hbd := bhatia_davis_identity D.supp D.weight D.eig k μ_min (n : ℝ) D.hweight_sum D.hmean
    rw [D.hvar] at hbd
    have hnk : (n : ℝ) - k = 1 := by dsimp [k]; ring
    rw [hnk, one_mul] at hbd
    have hrem := hnonneg_rem (n : ℝ) hle
    have hc_eq : D.c ^ 2 = k - μ_min := by linarith
    have hrem_zero : ∑ i ∈ D.supp, D.weight i * (((n : ℝ) - D.eig i) * (D.eig i - μ_min)) = 0 := by
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      mul_nonneg (D.hweight_pos i hi).le
        (mul_nonneg (sub_nonneg.mpr (hle i hi)) (sub_nonneg.mpr (hmin_le i hi))))).mp hrem_zero
    refine ⟨fun i hi => ?_, hc_eq⟩
    have hz := hterm_zero i hi
    rcases mul_eq_zero.mp hz with hw | hprod
    · exact absurd hw (D.hweight_pos i hi).ne'
    · rcases mul_eq_zero.mp hprod with h1 | h2
      · right; linarith
      · left; linarith

/-! ### 2. Proposition 4.4 (`sr:prop:spectrum`, Abstract Sentence 9) -/

theorem prop_4_4_spectrum_proof {S : Type*} [MeasurableSpace S] {D n : ℕ}
    (M : VariableCurvSpectralData S D n) :
    let k : ℝ := (n : ℝ) - 1
    let m : ℝ := ∫ x, ‖M.B x‖ ^ 2 ∂M.μS
    let dB : ℝ := ∫ l, l ∂M.ρB
    let varC : ℝ := ∫ x, (‖M.B x‖ ^ 2 - m) ^ 2 ∂M.μS
    let varB : ℝ := ∫ l, (l - dB) ^ 2 ∂M.ρB
    (∫ l, ((n : ℝ) - l) * (l - k + m) ^ 2 ∂M.ρX +
        ‖∫ x, (‖M.B x‖ ^ 2) • (M.X x - M.B x) ∂M.μS‖ ^ 2 / m ≤ varC) ∧
    ((n : ℝ) - dB ≤ varB) ∧
    (∀ b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρX, l ≤ b) →
      ((n : ℝ) - b) * m * (1 + m) ≤ varC) ∧
    (∀ a b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρB, a ≤ l ∧ l ≤ b) →
      (n : ℝ) - dB < varB →
      1 < Real.sqrt ((n : ℝ) - a) - Real.sqrt ((n : ℝ) - b)) := by
  have := M.hprobS
  have := M.hprobX
  have := M.hprobB
  dsimp only
  set k : ℝ := (n : ℝ) - 1
  set m : ℝ := ∫ x, ‖M.B x‖ ^ 2 ∂M.μS
  set dB : ℝ := ∫ l, l ∂M.ρB
  set varC : ℝ := ∫ x, (‖M.B x‖ ^ 2 - m) ^ 2 ∂M.μS
  set varB : ℝ := ∫ l, (l - dB) ^ 2 ∂M.ρB
  set v : Euc D := ∫ x, (‖M.B x‖ ^ 2) • (M.X x - M.B x) ∂M.μS
  have hm_pos : 0 < m := M.hm_pos
  -- Step 1: Simplify the shifted stability form hstable_shift at any d : Euc D
  have hshift_eval : ∀ d : Euc D,
      0 ≤ ∫ x, (inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) ∂M.μS +
        m * ‖d‖ ^ 2 - 2 * inner ℝ d v := by
    intro d
    have hstab := M.hstable_shift d
    have hmean_d : ∫ x, (M.X x - M.B x - d) ∂M.μS = -d := by
      have h1 : Integrable (fun x => M.X x - M.B x) M.μS := M.hint_X.sub M.hint_B
      rw [integral_sub h1 (integrable_const d), integral_sub M.hint_X M.hint_B,
          M.hX_mean, M.hB_mean, integral_const]
      simp [MeasureTheory.probReal_univ]
    -- Pointwise algebraic simplification of the integrand in hstable_shift d
    have hpt : ∀ x : S,
        inner ℝ (M.X x - M.B x - d) ((((n : ℝ) - 1) • M.X x + M.B x - M.AB x) -
            ((n : ℝ) - 1) • (M.X x - M.B x - d)) +
          ‖M.B x‖ ^ 2 * ‖M.X x - M.B x - d‖ ^ 2 =
        (inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) +
          (‖M.B x‖ ^ 2 * ‖d‖ ^ 2 - 2 * inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) +
          (-((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x) +
            ((n : ℝ) - 1) * inner ℝ (M.X x - M.B x) d - ((n : ℝ) - 1) * ‖d‖ ^ 2) := by
      intro x
      have hX2 : inner ℝ (M.X x) (M.X x) = 1 := by
        rw [real_inner_self_eq_norm_sq, M.hX_norm x]; norm_num
      have hB2 : inner ℝ (M.B x) (M.B x) = ‖M.B x‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hd2 : inner ℝ d d = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hXB : inner ℝ (M.X x) (M.B x) = 0 := M.hXB_orth x
      have hBX : inner ℝ (M.B x) (M.X x) = 0 := by rw [real_inner_comm, hXB]
      have hXAB : inner ℝ (M.X x) (M.AB x) = ‖M.B x‖ ^ 2 := M.hXAB_eq x
      have hnorm : ‖M.X x - M.B x - d‖ ^ 2 =
          1 + ‖M.B x‖ ^ 2 + ‖d‖ ^ 2 - 2 * inner ℝ d (M.X x - M.B x) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, hX2, hB2, hd2, hXB, hBX]
        have h1 : inner ℝ (M.X x) d = inner ℝ d (M.X x) := real_inner_comm _ _
        have h2 : inner ℝ (M.B x) d = inner ℝ d (M.B x) := real_inner_comm _ _
        rw [h1, h2]; ring
      rw [hnorm]
      simp only [inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_right, hX2, hB2, hd2, hXB, hBX, hXAB]
      have h1 : inner ℝ (M.X x) d = inner ℝ d (M.X x) := real_inner_comm _ _
      have h2 : inner ℝ (M.B x) d = inner ℝ d (M.B x) := real_inner_comm _ _
      rw [h1, h2]; ring
    have hint_core : Integrable (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) +
        (‖M.B x‖ ^ 2) ^ 2) M.μS := by
      have h1 : (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) =
          (fun x => inner ℝ (M.B x) (M.AB x) - (n : ℝ) * ‖M.B x‖ ^ 2 + (‖M.B x‖ ^ 2) ^ 2) := by
        ext x; simp [inner_sub_right, real_inner_smul_right]
      rw [h1]
      exact (M.hint_BAB.sub (M.hint_c.const_mul (n : ℝ))).add M.hint_c2
    have hint_mid : Integrable (fun x => ‖M.B x‖ ^ 2 * ‖d‖ ^ 2 -
        2 * inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) M.μS := by
      have h1 : Integrable (fun x => inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) M.μS :=
        (innerSL ℝ d).integrable_comp M.hint_cXB
      exact (M.hint_c.mul_const _).sub (h1.const_mul 2)
    have hint_tail : Integrable (fun x => -((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x) +
        ((n : ℝ) - 1) * inner ℝ (M.X x - M.B x) d - ((n : ℝ) - 1) * ‖d‖ ^ 2) M.μS := by
      have h1 : Integrable (fun x => inner ℝ d (M.B x)) M.μS := (innerSL ℝ d).integrable_comp M.hint_B
      have h2 : Integrable (fun x => inner ℝ d (M.AB x)) M.μS := (innerSL ℝ d).integrable_comp M.hint_AB
      have h3 : Integrable (fun x => inner ℝ (M.X x - M.B x) d) M.μS := by
        have : (fun x => inner ℝ (M.X x - M.B x) d) = (fun x => inner ℝ d (M.X x - M.B x)) := by
          ext x; exact real_inner_comm _ _
        rw [this]; exact (innerSL ℝ d).integrable_comp (M.hint_X.sub M.hint_B)
      exact ((((h1.const_mul (n : ℝ)).neg).add h2).add (h3.const_mul ((n : ℝ) - 1))).sub (integrable_const _)
    have htail_val : ∫ x, (-((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x) +
        ((n : ℝ) - 1) * inner ℝ (M.X x - M.B x) d - ((n : ℝ) - 1) * ‖d‖ ^ 2) ∂M.μS =
        -(((n : ℝ) - 1) * ‖d‖ ^ 2) := by
      have h1 : Integrable (fun x => inner ℝ d (M.B x)) M.μS := (innerSL ℝ d).integrable_comp M.hint_B
      have h2 : Integrable (fun x => inner ℝ d (M.AB x)) M.μS := (innerSL ℝ d).integrable_comp M.hint_AB
      have h3 : Integrable (fun x => inner ℝ (M.X x - M.B x) d) M.μS := by
        have : (fun x => inner ℝ (M.X x - M.B x) d) = (fun x => inner ℝ d (M.X x - M.B x)) := by
          ext x; exact real_inner_comm _ _
        rw [this]; exact (innerSL ℝ d).integrable_comp (M.hint_X.sub M.hint_B)
      have ha1 : Integrable (fun x => -((n : ℝ) * inner ℝ d (M.B x))) M.μS := (h1.const_mul (n : ℝ)).neg
      have ha2 : Integrable (fun x => -((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x)) M.μS :=
        ha1.add h2
      have ha3 : Integrable (fun x => -((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x) +
          ((n : ℝ) - 1) * inner ℝ (M.X x - M.B x) d) M.μS :=
        ha2.add (h3.const_mul ((n : ℝ) - 1))
      rw [integral_sub ha3 (integrable_const _), integral_add ha2 (h3.const_mul ((n : ℝ) - 1)),
          integral_add ha1 h2, integral_neg, integral_const_mul, integral_const_mul, integral_const]
      have hi1 : ∫ x, inner ℝ d (M.B x) ∂M.μS = 0 := by
        have := (innerSL ℝ d).integral_comp_comm M.hint_B
        simpa [M.hB_mean] using this
      have hi2 : ∫ x, inner ℝ d (M.AB x) ∂M.μS = 0 := by
        have := (innerSL ℝ d).integral_comp_comm M.hint_AB
        simpa [M.hAB_mean] using this
      have hi3 : ∫ x, inner ℝ (M.X x - M.B x) d ∂M.μS = 0 := by
        have hcomm : (fun x => inner ℝ (M.X x - M.B x) d) = (fun x => inner ℝ d (M.X x - M.B x)) := by
          ext x; exact real_inner_comm _ _
        rw [hcomm]
        have hmb : ∫ x, (M.X x - M.B x) ∂M.μS = 0 := by
          rw [integral_sub M.hint_X M.hint_B, M.hX_mean, M.hB_mean, sub_zero]
        have hlin := (innerSL ℝ d).integral_comp_comm (M.hint_X.sub M.hint_B)
        change ∫ x, inner ℝ d (M.X x - M.B x) ∂M.μS = inner ℝ d (∫ x, (M.X x - M.B x) ∂M.μS) at hlin
        rw [hlin, hmb, inner_zero_right]
      rw [hi1, hi2, hi3]
      simp [MeasureTheory.probReal_univ]
    have hmid_val : ∫ x, (‖M.B x‖ ^ 2 * ‖d‖ ^ 2 -
        2 * inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) ∂M.μS =
        m * ‖d‖ ^ 2 - 2 * inner ℝ d v := by
      have h1 : Integrable (fun x => inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) M.μS :=
        (innerSL ℝ d).integrable_comp M.hint_cXB
      rw [integral_sub (M.hint_c.mul_const _) (h1.const_mul 2), integral_mul_const, integral_const_mul]
      have hcomm : ∫ x, inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x)) ∂M.μS = inner ℝ d v :=
        (innerSL ℝ d).integral_comp_comm M.hint_cXB
      rw [hcomm]
    have hrew : (fun x => inner ℝ (M.X x - M.B x - d) ((((n : ℝ) - 1) • M.X x + M.B x - M.AB x) -
          ((n : ℝ) - 1) • (M.X x - M.B x - d)) + ‖M.B x‖ ^ 2 * ‖M.X x - M.B x - d‖ ^ 2) =
        (fun x => (inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) +
          (‖M.B x‖ ^ 2 * ‖d‖ ^ 2 - 2 * inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x))) +
          (-((n : ℝ) * inner ℝ d (M.B x)) + inner ℝ d (M.AB x) +
            ((n : ℝ) - 1) * inner ℝ (M.X x - M.B x) d - ((n : ℝ) - 1) * ‖d‖ ^ 2)) :=
      funext hpt
    have hint_cm : Integrable (fun x => (inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) +
        (‖M.B x‖ ^ 2 * ‖d‖ ^ 2 - 2 * inner ℝ d ((‖M.B x‖ ^ 2) • (M.X x - M.B x)))) M.μS :=
      hint_core.add hint_mid
    rw [hrew, integral_add hint_cm hint_tail, integral_add hint_core hint_mid,
        hmid_val, htail_val, hmean_d, norm_neg] at hstab
    linarith
  -- Step 2: Optimize at d = (1/m) • v to get E_S[B · (A - n)B + c²] ≥ ‖v‖² / m
  have hopt : ‖v‖ ^ 2 / m ≤
      ∫ x, (inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) + (‖M.B x‖ ^ 2) ^ 2) ∂M.μS := by
    have h := hshift_eval (m⁻¹ • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos),
        real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have hsimp : m * (m⁻¹ * ‖v‖) ^ 2 - 2 * (m⁻¹ * ‖v‖ ^ 2) = -(‖v‖ ^ 2 / m) := by
      field_simp [hm_pos.ne']; ring
    linarith
  -- Step 3: Relate ∫(B·(A-n)B + c²) to varC - ∫ (n - λ)(λ - k + m)² dρX!
  have hvarC_eq : varC = (∫ x, (‖M.B x‖ ^ 2) ^ 2 ∂M.μS) - m ^ 2 := by
    have hfun : (fun x => (‖M.B x‖ ^ 2 - m) ^ 2) =
        (fun x => (‖M.B x‖ ^ 2) ^ 2 - (2 * m) * ‖M.B x‖ ^ 2 + m ^ 2) := by ext x; ring
    have hs1 : Integrable (fun x => (‖M.B x‖ ^ 2) ^ 2 - (2 * m) * ‖M.B x‖ ^ 2) M.μS :=
      M.hint_c2.sub (M.hint_c.const_mul _)
    dsimp [varC]
    rw [hfun, integral_add hs1 (integrable_const _),
        integral_sub M.hint_c2 (M.hint_c.const_mul _), integral_const_mul, integral_const]
    simp only [MeasureTheory.probReal_univ, one_smul]
    dsimp [m]; ring
  have hρX_shift : ∫ l, ((n : ℝ) - l) * (l - k + m) ^ 2 ∂M.ρX =
      -(∫ l, (l - k) ^ 2 * (l - (n : ℝ)) ∂M.ρX) - m ^ 2 := by
    have h1 : Integrable (fun l : ℝ => l - k) M.ρX := M.hint_ρX1.sub (integrable_const k)
    have h2 : Integrable (fun l : ℝ => (l - k) ^ 2) M.ρX := by
      have : (fun l : ℝ => (l - k) ^ 2) = (fun l => l ^ 2 - (2 * k) * l + k ^ 2) := by ext l; ring
      rw [this]; exact (M.hint_ρX2.sub (M.hint_ρX1.const_mul _)).add (integrable_const _)
    have h3 : Integrable (fun l : ℝ => (l - k) ^ 2 * (l - (n : ℝ))) M.ρX := by
      have : (fun l : ℝ => (l - k) ^ 2 * (l - (n : ℝ))) =
          (fun l => l ^ 3 - (2 * k + (n : ℝ)) * l ^ 2 + (k ^ 2 + 2 * k * (n : ℝ)) * l - k ^ 2 * (n : ℝ)) := by
        ext l; ring
      rw [this]
      exact ((M.hint_ρX3.sub (M.hint_ρX2.const_mul _)).add (M.hint_ρX1.const_mul _)).sub (integrable_const _)
    have hmean0 : ∫ l, (l - k) ∂M.ρX = 0 := by
      rw [integral_sub M.hint_ρX1 (integrable_const k), M.hρX_mean, integral_const]
      simp [k, MeasureTheory.probReal_univ]
    have hsplit : (fun l : ℝ => ((n : ℝ) - l) * (l - k + m) ^ 2) =
        (fun l => -((l - k) ^ 2 * (l - (n : ℝ))) +
          ((2 * m - m ^ 2) * (l - k) - (2 * m) * (l - k) ^ 2 + m ^ 2)) := by
      ext l; dsimp [k]; ring
    have ha1 : Integrable (fun l : ℝ => -((l - k) ^ 2 * (l - (n : ℝ)))) M.ρX := h3.neg
    have ha2 : Integrable (fun l : ℝ => (2 * m - m ^ 2) * (l - k) - (2 * m) * (l - k) ^ 2) M.ρX :=
      (h1.const_mul _).sub (h2.const_mul _)
    have ha3 : Integrable (fun l : ℝ => (2 * m - m ^ 2) * (l - k) - (2 * m) * (l - k) ^ 2 + m ^ 2) M.ρX :=
      ha2.add (integrable_const _)
    rw [hsplit, integral_add ha1 ha3, integral_neg, integral_add ha2 (integrable_const _),
        integral_sub (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, hmean0, M.hρX_var]
    simp only [MeasureTheory.probReal_univ, one_smul]
    dsimp [m]; ring
  have hpart1 : ∫ l, ((n : ℝ) - l) * (l - k + m) ^ 2 ∂M.ρX + ‖v‖ ^ 2 / m ≤ varC := by
    have hint_BABn : Integrable (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x)) M.μS := by
      have : (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x)) =
          (fun x => inner ℝ (M.B x) (M.AB x) - (n : ℝ) * ‖M.B x‖ ^ 2) := by
        ext x; simp [inner_sub_right, real_inner_smul_right]
      rw [this]; exact M.hint_BAB.sub (M.hint_c.const_mul (n : ℝ))
    rw [integral_add hint_BABn M.hint_c2, M.hρX_BAB] at hopt
    linarith [hvarC_eq, hρX_shift]
  -- Step 4: Part (2): Var(Λ_B) ≥ n - dB via Cauchy–Schwarz c² ≤ |(A - dB) B|²
  have hpart2 : (n : ℝ) - dB ≤ varB := by
    have hcs : ∀ x : S, (‖M.B x‖ ^ 2) ^ 2 ≤ ‖M.AB x - dB • M.B x‖ ^ 2 := by
      intro x
      have hinner : inner ℝ (M.X x) (M.AB x - dB • M.B x) = ‖M.B x‖ ^ 2 := by
        rw [inner_sub_right, real_inner_smul_right, M.hXAB_eq x, M.hXB_orth x]; ring
      have hle := abs_real_inner_le_norm (M.X x) (M.AB x - dB • M.B x)
      rw [hinner, M.hX_norm x, one_mul, abs_of_nonneg (sq_nonneg _)] at hle
      nlinarith [norm_nonneg (M.AB x - dB • M.B x), sq_nonneg ‖M.B x‖]
    have hint_diff2 : Integrable (fun x => ‖M.AB x - dB • M.B x‖ ^ 2) M.μS := by
      have : (fun x => ‖M.AB x - dB • M.B x‖ ^ 2) =
          (fun x => ‖M.AB x‖ ^ 2 - (2 * dB) * inner ℝ (M.B x) (M.AB x) + dB ^ 2 * ‖M.B x‖ ^ 2) := by
        ext x
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [real_inner_comm (M.AB x) (M.B x)]
        ring
      rw [this]
      exact (M.hint_AB2.sub (M.hint_BAB.const_mul _)).add (M.hint_c.const_mul _)
    have hint_le : ∫ x, (‖M.B x‖ ^ 2) ^ 2 ∂M.μS ≤ m * varB := by
      rw [M.hρB_var]
      exact integral_mono M.hint_c2 hint_diff2 hcs
    have h0 := hshift_eval 0
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, inner_zero_left, add_zero, sub_zero] at h0
    have hint_BABn : Integrable (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x)) M.μS := by
      have : (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x)) =
          (fun x => inner ℝ (M.B x) (M.AB x) - (n : ℝ) * ‖M.B x‖ ^ 2) := by
        ext x; simp [inner_sub_right, real_inner_smul_right]
      rw [this]; exact M.hint_BAB.sub (M.hint_c.const_mul (n : ℝ))
    have hBAB_eval : ∫ x, inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x) ∂M.μS = m * (dB - (n : ℝ)) := by
      have hrew : (fun x => inner ℝ (M.B x) (M.AB x - (n : ℝ) • M.B x)) =
          (fun x => inner ℝ (M.B x) (M.AB x) - (n : ℝ) * ‖M.B x‖ ^ 2) := by
        ext x; simp [inner_sub_right, real_inner_smul_right]
      rw [hrew, integral_sub M.hint_BAB (M.hint_c.const_mul (n : ℝ)), integral_const_mul, ← M.hρB_mean]
      dsimp [m, dB]; ring
    rw [integral_add hint_BABn M.hint_c2, hBAB_eval] at h0
    nlinarith [hm_pos]
  -- Step 5: Part (3): Λ_X ≤ b < n ⟹ Var_S(c) ≥ (n - b) m (1 + m)
  have hpart3 : ∀ b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρX, l ≤ b) →
      ((n : ℝ) - b) * m * (1 + m) ≤ varC := by
    intro b _hb hae
    have h1 : Integrable (fun l : ℝ => l - k) M.ρX := M.hint_ρX1.sub (integrable_const k)
    have h2 : Integrable (fun l : ℝ => (l - k) ^ 2) M.ρX := by
      have : (fun l : ℝ => (l - k) ^ 2) = (fun l => l ^ 2 - (2 * k) * l + k ^ 2) := by ext l; ring
      rw [this]; exact (M.hint_ρX2.sub (M.hint_ρX1.const_mul _)).add (integrable_const _)
    have hsq_int : Integrable (fun l : ℝ => (l - k + m) ^ 2) M.ρX := by
      have : (fun l : ℝ => (l - k + m) ^ 2) = (fun l => (l - k) ^ 2 + (2 * m) * (l - k) + m ^ 2) := by
        ext l; ring
      rw [this]; exact (h2.add (h1.const_mul _)).add (integrable_const _)
    have hprod_int : Integrable (fun l : ℝ => ((n : ℝ) - l) * (l - k + m) ^ 2) M.ρX := by
      have : (fun l : ℝ => ((n : ℝ) - l) * (l - k + m) ^ 2) =
          (fun l => -(l ^ 3) + ((n : ℝ) + 2 * (k - m)) * l ^ 2 -
            (2 * (n : ℝ) * (k - m) + (k - m) ^ 2) * l + (n : ℝ) * (k - m) ^ 2) := by
        ext l; ring
      rw [this]
      exact (((M.hint_ρX3.neg.add (M.hint_ρX2.const_mul _)).sub (M.hint_ρX1.const_mul _)).add (integrable_const _))
    have hsq_val : ∫ l, (l - k + m) ^ 2 ∂M.ρX = m * (1 + m) := by
      have hmean0 : ∫ l, (l - k) ∂M.ρX = 0 := by
        rw [integral_sub M.hint_ρX1 (integrable_const k), M.hρX_mean, integral_const]
        simp [k, MeasureTheory.probReal_univ]
      have hrew : (fun l : ℝ => (l - k + m) ^ 2) = (fun l => (l - k) ^ 2 + (2 * m) * (l - k) + m ^ 2) := by
        ext l; ring
      have ha1 : Integrable (fun l : ℝ => (l - k) ^ 2 + (2 * m) * (l - k)) M.ρX := h2.add (h1.const_mul _)
      rw [hrew, integral_add ha1 (integrable_const _),
          integral_add h2 (h1.const_mul _), integral_const_mul, integral_const, hmean0, M.hρX_var]
      simp only [MeasureTheory.probReal_univ, one_smul]
      dsimp [m]; ring
    have hmono : ((n : ℝ) - b) * (∫ l, (l - k + m) ^ 2 ∂M.ρX) ≤
        ∫ l, ((n : ℝ) - l) * (l - k + m) ^ 2 ∂M.ρX := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hsq_int.const_mul _) hprod_int ?_
      filter_upwards [hae] with l hl
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hnonneg : 0 ≤ ‖v‖ ^ 2 / m := div_nonneg (sq_nonneg _) hm_pos.le
    rw [hsq_val] at hmono
    linarith
  -- Step 6: Part (4): a ≤ Λ_B ≤ b < n and strict variance bound ⟹ √(n - a) - √(n - b) > 1
  have hpart4 : ∀ a b : ℝ, b < (n : ℝ) → (∀ᵐ l ∂M.ρB, a ≤ l ∧ l ≤ b) →
      (n : ℝ) - dB < varB →
      1 < Real.sqrt ((n : ℝ) - a) - Real.sqrt ((n : ℝ) - b) := by
    intro a b hb hae hstrict
    -- Mean dB ∈ [a, b] and Bhatia–Davis: varB ≤ (b - dB)(dB - a)
    have ha_le_dB : a ≤ dB := by
      have := integral_mono_ae (integrable_const a) M.hint_ρB1 (hae.mono fun l hl => hl.1)
      simpa [integral_const, MeasureTheory.probReal_univ] using this
    have hdB_le_b : dB ≤ b := by
      have := integral_mono_ae M.hint_ρB1 (integrable_const b) (hae.mono fun l hl => hl.2)
      simpa [integral_const, MeasureTheory.probReal_univ] using this
    have hbd_B : varB ≤ (b - dB) * (dB - a) := by
      have hnonneg_int : Integrable (fun l : ℝ => (l - a) * (b - l)) M.ρB := by
        have : (fun l : ℝ => (l - a) * (b - l)) =
            (fun l => -(l ^ 2) + (a + b) * l - a * b) := by ext l; ring
        rw [this]
        exact (M.hint_ρB2.neg.add (M.hint_ρB1.const_mul _)).sub (integrable_const _)
      have h0le : 0 ≤ ∫ l, (l - a) * (b - l) ∂M.ρB :=
        integral_nonneg_of_ae (hae.mono fun l hl => mul_nonneg (by linarith [hl.1]) (by linarith [hl.2]))
      have hid : (∫ l, (l - dB) ^ 2 ∂M.ρB) + (∫ l, (l - a) * (b - l) ∂M.ρB) = (b - dB) * (dB - a) := by
        have hvar_int : Integrable (fun l : ℝ => (l - dB) ^ 2) M.ρB := by
          have : (fun l : ℝ => (l - dB) ^ 2) = (fun l => l ^ 2 - (2 * dB) * l + dB ^ 2) := by ext l; ring
          rw [this]; exact (M.hint_ρB2.sub (M.hint_ρB1.const_mul _)).add (integrable_const _)
        rw [← integral_add hvar_int hnonneg_int]
        have hlin : (fun l : ℝ => (l - dB) ^ 2 + (l - a) * (b - l)) =
            (fun l => (a + b - 2 * dB) * l + (dB ^ 2 - a * b)) := by ext l; ring
        rw [hlin, integral_add (M.hint_ρB1.const_mul _) (integrable_const _),
            integral_const_mul, integral_const]
        simp only [MeasureTheory.probReal_univ, one_smul]
        dsimp [dB]; ring
      dsimp [varB]; linarith
    have hndB_pos : 0 < (n : ℝ) - dB := by linarith
    have hnb_pos : 0 < (n : ℝ) - b := by linarith
    have hna_pos : 0 < (n : ℝ) - a := by linarith
    -- AM-GM: (b - dB)(dB - a) / (n - dB) ≤ (√(n - a) - √(n - b))²
    set u := Real.sqrt ((n : ℝ) - a)
    set w := Real.sqrt ((n : ℝ) - b)
    set t := (n : ℝ) - dB
    have hu2 : u ^ 2 = (n : ℝ) - a := Real.sq_sqrt hna_pos.le
    have hw2 : w ^ 2 = (n : ℝ) - b := Real.sq_sqrt hnb_pos.le
    have hamgm : (b - dB) * (dB - a) ≤ t * (u - w) ^ 2 := by
      have h1 : (b - dB) * (dB - a) = (t - w ^ 2) * (u ^ 2 - t) := by
        rw [hu2, hw2]; dsimp [t]; ring
      rw [h1]
      have hsq : 0 ≤ (t - u * w) ^ 2 := sq_nonneg _
      nlinarith
    have hsq_gt : 1 < (u - w) ^ 2 := by
      have : t < t * (u - w) ^ 2 := lt_of_lt_of_le (lt_of_lt_of_le hstrict hbd_B) hamgm
      nlinarith
    have hu_ge_w : 0 ≤ u - w := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    nlinarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end SpectralBoundsProof
end MSS251

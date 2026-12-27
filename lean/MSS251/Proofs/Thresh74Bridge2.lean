/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Thresh74Gauss
import MSS251.Proofs.EllipsoidCore
import MSS251.Proofs.PolarGauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# MSS251.Proofs.Thresh74Bridge2

Pure 1D Gaussian-integral lemmas for `MSS251.Proofs.Thresh74` (`scalar_stability.tex:295–520`):
1. `gaussian_basic_props` (`ss:eq:gaussian`)
2. `step3_two_point_comparison` (two-value comparison `F / F_*` nondecreasing, `w_-`, `w_+`, `j`)
3. `step4_cauchy_schwarz_ratio` (Cauchy-Schwarz `q y ≤ c_q (19/18 + 4.01 √(y/n))` for `n ≥ 74`)
4. `step4_diff_quotient_lb` (Jensen slope lower bound on `(n W_j - n W_i) / (T_j - T_i)` for `n ≥ 74`)
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory Topology
open MeasureTheory Set Filter MSS251.EllipsoidCore

namespace MSS251.Thresh74

section Helpers

private lemma hasDerivAt_one_add_rpow_prim {a : ℝ} (ha : a < -1) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ (a + 1) / (a + 1)) ((1 + x) ^ a) x := by
  have h1x : 0 < 1 + x := by linarith [hx.out]
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (a + 1))
      (1 * (a + 1) * (1 + x) ^ (a + 1 - 1)) x :=
    hd1.rpow_const (Or.inl h1x.ne')
  convert hd2.div_const (a + 1) using 1
  have hsub : a + 1 - 1 = a := by ring
  rw [hsub, one_mul, mul_div_cancel_left₀ _ ha1]

private lemma tendsto_one_add_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => (1 + t) ^ (-p)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  exact (tendsto_rpow_neg_atTop hp).comp h1

private lemma integrableOn_one_add_rpow {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ a) (Ioi (0 : ℝ)) := by
  have hpos : 0 < -(a + 1) := by linarith
  have ht : Tendsto (fun t : ℝ => (1 + t) ^ (a + 1) / (a + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (-( -(a + 1)))) atTop (𝓝 0) :=
      tendsto_one_add_rpow_neg hpos
    simpa [neg_neg, zero_div] using h1.div_const (a + 1)
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => hasDerivAt_one_add_rpow_prim ha hx)
    (fun x hx => Real.rpow_nonneg (by linarith [hx.out]) a)
    ht

private lemma integral_Ioi_one_add_rpow {a : ℝ} (ha : a < -1) :
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ a = -1 / (a + 1) := by
  have hpos : 0 < -(a + 1) := by linarith
  have ht : Tendsto (fun t : ℝ => (1 + t) ^ (a + 1) / (a + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (-(-(a + 1)))) atTop (𝓝 0) :=
      tendsto_one_add_rpow_neg hpos
    simpa [neg_neg, zero_div] using h1.div_const (a + 1)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => hasDerivAt_one_add_rpow_prim ha hx)
    (fun x hx => Real.rpow_nonneg (by linarith [hx.out]) a)
    ht
  simp only [add_zero, Real.one_rpow, zero_sub] at h
  rw [h, neg_div]

private lemma F_gauss_eq_exp {n : ℕ} {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i)
    {x : ℝ} (hx : 0 ≤ x) :
    F_gauss Q x = Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + x * Q i)) := by
  unfold F_gauss
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

private lemma F_gauss_pos {n : ℕ} {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i)
    {x : ℝ} (hx : 0 ≤ x) : 0 < F_gauss Q x := by
  rw [F_gauss_eq_exp hQ_pos hx]
  exact Real.exp_pos _

private lemma F_gauss_zero {n : ℕ} (Q : Fin n → ℝ) : F_gauss Q 0 = 1 := by
  simp [F_gauss]

private lemma F_gauss_ge_one_add_rpow {n : ℕ} {Q : Fin n → ℝ}
    (hQ_pos : ∀ i, 0 < Q i) (hQ_sum : ∑ i : Fin n, Q i = (n : ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (-(n : ℝ) / 2) ≤ F_gauss Q x := by
  have h1x : 0 < 1 + x := by linarith
  rw [F_gauss_eq_exp hQ_pos hx, Real.rpow_def_of_pos h1x]
  apply Real.exp_le_exp.mpr
  have hlog_sum : ∑ i : Fin n, Real.log (1 + x * Q i) ≤ (n : ℝ) * Real.log (1 + x) := by
    have h1 : ∀ i : Fin n,
        Real.log (1 + x * Q i) - Real.log (1 + x) ≤ x * (Q i - 1) / (1 + x) := by
      intro i
      have hi : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
      rw [← Real.log_div hi.ne' h1x.ne']
      calc Real.log ((1 + x * Q i) / (1 + x))
          ≤ (1 + x * Q i) / (1 + x) - 1 := Real.log_le_sub_one_of_pos (div_pos hi h1x)
        _ = x * (Q i - 1) / (1 + x) := by field_simp [h1x.ne']; ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum] at hsum
    have h0 : ∑ i : Fin n, Q i - (n : ℝ) * 1 = 0 := by rw [hQ_sum]; ring
    rw [h0, mul_zero, zero_div] at hsum
    linarith
  nlinarith

private lemma F_gauss_le_dom {n : ℕ} (hn : 1 ≤ n) {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → F_gauss Q x ≤ C * (1 + x) ^ (-(n : ℝ) / 2) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ Q hne
  set qmin : ℝ := min 1 (Q i0)
  have hqmin_pos : 0 < qmin := lt_min zero_lt_one (hQ_pos i0)
  have hqmin_le1 : qmin ≤ 1 := min_le_left _ _
  have hqmin_leQ : ∀ i : Fin n, qmin ≤ Q i := fun i =>
    le_trans (min_le_right _ _) (hi0 i (Finset.mem_univ i))
  refine ⟨qmin ^ (-(n : ℝ) / 2), Real.rpow_pos_of_pos hqmin_pos _, fun x hx => ?_⟩
  have h1x : 0 < 1 + x := by linarith
  have hmul : qmin * (1 + x) ≤ 1 + x * Q i0 := by nlinarith [hqmin_le1, hqmin_leQ i0]
  have hprod : F_gauss Q x ≤ (qmin * (1 + x)) ^ (-(n : ℝ) / 2) := by
    rw [F_gauss_eq_exp hQ_pos hx, Real.rpow_def_of_pos (mul_pos hqmin_pos h1x)]
    apply Real.exp_le_exp.mpr
    have hlog_le : (n : ℝ) * Real.log (qmin * (1 + x)) ≤ ∑ i : Fin n, Real.log (1 + x * Q i) := by
      have hi : ∀ i : Fin n, Real.log (qmin * (1 + x)) ≤ Real.log (1 + x * Q i) := fun i =>
        Real.log_le_log (mul_pos hqmin_pos h1x) (by nlinarith [hqmin_le1, hqmin_leQ i])
      calc (n : ℝ) * Real.log (qmin * (1 + x))
          = ∑ _i : Fin n, Real.log (qmin * (1 + x)) := by simp
        _ ≤ ∑ i : Fin n, Real.log (1 + x * Q i) := Finset.sum_le_sum fun i _ => hi i
    nlinarith
  rw [Real.mul_rpow hqmin_pos.le h1x.le] at hprod
  exact hprod

private lemma hasDerivAt_F_gauss {n : ℕ} {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivAt (F_gauss Q)
      (-(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x) x := by
  have hx0 : 0 ≤ x := hx.out
  have hU : ∀ᶠ t : ℝ in 𝓝 x, ∀ i : Fin n, 0 < 1 + t * Q i := by
    have hopen : IsOpen {t : ℝ | ∀ i : Fin n, 0 < 1 + t * Q i} := by
      have : {t : ℝ | ∀ i : Fin n, 0 < 1 + t * Q i} =
          ⋂ i : Fin n, {t : ℝ | 0 < 1 + t * Q i} := by ext t; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    exact hopen.mem_nhds fun i => by nlinarith [hQ_pos i]
  have heq : F_gauss Q =ᶠ[𝓝 x]
      fun t => Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + t * Q i)) := by
    filter_upwards [hU] with t ht
    unfold F_gauss
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (ht i), mul_comm]
  have hsum : HasDerivAt (fun t => ∑ i : Fin n, Real.log (1 + t * Q i))
      (∑ i : Fin n, Q i / (1 + x * Q i)) x := by
    have hi : ∀ i : Fin n,
        HasDerivAt (fun t => Real.log (1 + t * Q i)) (Q i / (1 + x * Q i)) x := by
      intro i
      have hlin : HasDerivAt (fun t : ℝ => 1 + t * Q i) (Q i) x := by
        simpa using ((hasDerivAt_id x).mul_const (Q i)).const_add 1
      have hpos : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
      simpa [div_eq_mul_inv, mul_comm] using hlin.log hpos.ne'
    exact HasDerivAt.fun_sum fun i _ => hi i
  have hexp := (hsum.const_mul (-(1 / 2 : ℝ))).exp
  rw [← F_gauss_eq_exp hQ_pos hx0] at hexp
  have hexp' : HasDerivAt
      (fun t => Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + t * Q i)))
      (-(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x) x := by
    convert hexp using 1; ring
  exact hexp'.congr_of_eventuallyEq heq

private lemma continuousOn_F_gauss {n : ℕ} {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    ContinuousOn (F_gauss Q) (Ici (0 : ℝ)) := fun _ hx =>
  (hasDerivAt_F_gauss hQ_pos hx).continuousAt.continuousWithinAt

private lemma integrableOn_F_gauss {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, hdom⟩ := F_gauss_le_dom (by omega) hQ_pos
  have ha : -(n : ℝ) / 2 < -1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ((integrableOn_one_add_rpow ha).const_mul C).mono' ?_ ?_
  · exact ((continuousOn_F_gauss hQ_pos).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (F_gauss_pos hQ_pos hx.out.le).le]
    exact hdom x hx.out.le

private lemma tendsto_F_gauss_atTop {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    Tendsto (F_gauss Q) atTop (𝓝 0) := by
  obtain ⟨C, _, hdom⟩ := F_gauss_le_dom (by omega) hQ_pos
  have hpos : 0 < (n : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hhi : Tendsto (fun x : ℝ => C * (1 + x) ^ (-(n : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 := tendsto_one_add_rpow_neg hpos
    simpa [neg_div, mul_zero] using h1.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact (F_gauss_pos hQ_pos hx).le
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact hdom x hx

private lemma tendsto_mul_F_gauss_atTop {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ}
    (hQ_pos : ∀ i, 0 < Q i) :
    Tendsto (fun x : ℝ => x * F_gauss Q x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hdom⟩ := F_gauss_le_dom (by omega) hQ_pos
  have hpos : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hhi : Tendsto (fun x : ℝ => C * (1 + x) ^ (-((n : ℝ) / 2 - 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_one_add_rpow_neg hpos).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (F_gauss_pos hQ_pos hx).le
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    have hx0 : 0 ≤ x := hx
    have h1x : 0 < 1 + x := by linarith
    have h1 : x * F_gauss Q x ≤ (1 + x) * (C * (1 + x) ^ (-(n : ℝ) / 2)) :=
      mul_le_mul (by linarith) (hdom x hx) (F_gauss_pos hQ_pos hx).le (by linarith)
    calc x * F_gauss Q x
        ≤ (1 + x) * (C * (1 + x) ^ (-(n : ℝ) / 2)) := h1
      _ = C * ((1 + x) ^ (1 : ℝ) * (1 + x) ^ (-(n : ℝ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = C * (1 + x) ^ (-((n : ℝ) / 2 - 1)) := by
          rw [← Real.rpow_add h1x]; congr 2; ring

private lemma integrableOn_frac_F_gauss {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ}
    (hQ_pos : ∀ i, 0 < Q i) (i : Fin n) :
    IntegrableOn (fun x : ℝ => (x * Q i / (1 + x * Q i)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
  refine (integrableOn_F_gauss hn hQ_pos).mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => (x * Q i / (1 + x * Q i)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ ((continuousOn_F_gauss hQ_pos).mono Ioi_subset_Ici_self)
      refine ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn ?_
      intro x hx
      exact (by nlinarith [hx.out, hQ_pos i] : 0 < 1 + x * Q i).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx.out
    have hden : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
    have hfrac_nn : 0 ≤ x * Q i / (1 + x * Q i) := div_nonneg (by nlinarith [hQ_pos i]) hden.le
    have hfrac_le : x * Q i / (1 + x * Q i) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hF_nn : 0 ≤ F_gauss Q x := (F_gauss_pos hQ_pos hx0.le).le
    rw [Real.norm_of_nonneg (mul_nonneg hfrac_nn hF_nn)]
    nlinarith

private lemma chebyshev_Ioi_nonneg {f g μ : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioi (0 : ℝ)))
    (hg_mono : MonotoneOn g (Ioi (0 : ℝ)))
    (hμ_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ μ x)
    (hμ_int : IntegrableOn μ (Ioi (0 : ℝ)))
    (hfμ_int : IntegrableOn (fun x => f x * μ x) (Ioi (0 : ℝ)))
    (hgμ_int : IntegrableOn (fun x => g x * μ x) (Ioi (0 : ℝ)))
    (hfgμ_int : IntegrableOn (fun x => f x * g x * μ x) (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0 : ℝ), f x * μ x) * (∫ x in Ioi (0 : ℝ), g x * μ x) ≤
      (∫ x in Ioi (0 : ℝ), μ x) * (∫ x in Ioi (0 : ℝ), f x * g x * μ x) := by
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have h0 : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ ∫ y, (f x - f y) * (g x - g y) * (μ x * μ y) ∂ν := by
    intro x hx
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hprod : 0 ≤ (f x - f y) * (g x - g y) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hf_mono hx hy hxy)) (sub_nonpos.mpr (hg_mono hx hy hxy))
      · exact mul_nonneg
          (sub_nonneg.mpr (hf_mono hy hx hyx)) (sub_nonneg.mpr (hg_mono hy hx hyx))
    exact mul_nonneg hprod (mul_nonneg (hμ_nn x hx) (hμ_nn y hy))
  have h1 : ∀ x ∈ Ioi (0 : ℝ),
      (∫ y, (f x - f y) * (g x - g y) * (μ x * μ y) ∂ν) =
        (f x * g x * μ x) * (∫ y, μ y ∂ν)
        - (f x * μ x) * (∫ y, g y * μ y ∂ν)
        - (g x * μ x) * (∫ y, f y * μ y ∂ν)
        + μ x * (∫ y, f y * g y * μ y ∂ν) := by
    intro x _
    have hexp : (fun y => (f x - f y) * (g x - g y) * (μ x * μ y)) =
        fun y =>
          ((f x * g x * μ x) * μ y - (f x * μ x) * (g y * μ y))
          - (g x * μ x) * (f y * μ y) + μ x * (f y * g y * μ y) := by
      ext y; ring
    rw [hexp]
    have i1 : Integrable (fun y => (f x * g x * μ x) * μ y) ν := hμ_int.const_mul _
    have i2 : Integrable (fun y => (f x * μ x) * (g y * μ y)) ν := hgμ_int.const_mul _
    have i3 : Integrable (fun y => (g x * μ x) * (f y * μ y)) ν := hfμ_int.const_mul _
    have i4 : Integrable (fun y => μ x * (f y * g y * μ y)) ν := hfgμ_int.const_mul _
    have i12 : Integrable (fun y => (f x * g x * μ x) * μ y - (f x * μ x) * (g y * μ y)) ν :=
      i1.sub i2
    have i123 : Integrable (fun y =>
        ((f x * g x * μ x) * μ y - (f x * μ x) * (g y * μ y)) -
          (g x * μ x) * (f y * μ y)) ν := i12.sub i3
    rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have houter_nn :
      0 ≤ ∫ x, ((f x * g x * μ x) * (∫ y, μ y ∂ν)
        - (f x * μ x) * (∫ y, g y * μ y ∂ν)
        - (g x * μ x) * (∫ y, f y * μ y ∂ν)
        + μ x * (∫ y, f y * g y * μ y ∂ν)) ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← h1 x hx]
    exact h0 x hx
  have j1 : Integrable (fun x => (f x * g x * μ x) * (∫ y, μ y ∂ν)) ν := hfgμ_int.mul_const _
  have j2 : Integrable (fun x => (f x * μ x) * (∫ y, g y * μ y ∂ν)) ν := hfμ_int.mul_const _
  have j3 : Integrable (fun x => (g x * μ x) * (∫ y, f y * μ y ∂ν)) ν := hgμ_int.mul_const _
  have j4 : Integrable (fun x => μ x * (∫ y, f y * g y * μ y ∂ν)) ν := hμ_int.mul_const _
  have j12 : Integrable (fun x =>
      (f x * g x * μ x) * (∫ y, μ y ∂ν) - (f x * μ x) * (∫ y, g y * μ y ∂ν)) ν := j1.sub j2
  have j123 : Integrable (fun x =>
      ((f x * g x * μ x) * (∫ y, μ y ∂ν) - (f x * μ x) * (∫ y, g y * μ y ∂ν)) -
        (g x * μ x) * (∫ y, f y * μ y ∂ν)) ν := j12.sub j3
  rw [integral_add j123 j4, integral_sub j12 j3, integral_sub j1 j2,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const] at houter_nn
  linarith

private lemma aux_g1_alg {ν : ℝ} (hν : 0 < ν) :
    -1 / (-ν) - -1 / (-(ν + 1)) = 1 / (ν * (ν + 1)) := by
  have h1 : ν ≠ 0 := hν.ne'
  have h2 : ν + 1 ≠ 0 := by linarith
  have h3 : -ν ≠ 0 := by linarith
  have h4 : -(ν + 1) ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4]
  ring

private lemma aux_g2_alg {ν : ℝ} (hν : 0 < ν) :
    -1 / (-ν) - 2 * (-1 / (-(ν + 1))) + -1 / (-(ν + 2)) =
      2 / (ν * (ν + 1) * (ν + 2)) := by
  have h1 : ν ≠ 0 := hν.ne'
  have h2 : ν + 1 ≠ 0 := by linarith
  have h3 : ν + 2 ≠ 0 := by linarith
  have h4 : -ν ≠ 0 := by linarith
  have h5 : -(ν + 1) ≠ 0 := by linarith
  have h6 : -(ν + 2) ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

private lemma aux_v2_alg {ν : ℝ} (hν : 1 < ν) :
    -1 / (-ν + 1) - 2 * (-1 / (-ν)) + -1 / (-(ν + 1)) =
      2 / ((ν - 1) * ν * (ν + 1)) := by
  have h0 : ν - 1 ≠ 0 := by linarith
  have h1 : ν ≠ 0 := by linarith
  have h2 : ν + 1 ≠ 0 := by linarith
  have h3 : -ν + 1 ≠ 0 := by linarith
  have h4 : -ν ≠ 0 := by linarith
  have h5 : -(ν + 1) ≠ 0 := by linarith
  field_simp [h0, h1, h2, h3, h4, h5]
  ring

private lemma hint_g1_aux {ν : ℝ} (hν : 0 < ν) :
    ∫ x in Ioi (0 : ℝ), ((1 + x) ^ (-(ν + 1)) - (1 + x) ^ (-(ν + 2))) = 1 / (ν * (ν + 1)) := by
  have ha1 : -(ν + 1) < -1 := by linarith
  have ha2 : -(ν + 2) < -1 := by linarith
  rw [integral_sub (integrableOn_one_add_rpow ha1) (integrableOn_one_add_rpow ha2),
    integral_Ioi_one_add_rpow ha1, integral_Ioi_one_add_rpow ha2,
    show -(ν + 1) + 1 = -ν by ring, show -(ν + 2) + 1 = -(ν + 1) by ring]
  exact aux_g1_alg hν

private lemma hint_g2_aux {ν : ℝ} (hν : 0 < ν) :
    ∫ x in Ioi (0 : ℝ),
      ((1 + x) ^ (-(ν + 1)) - 2 * (1 + x) ^ (-(ν + 2)) + (1 + x) ^ (-(ν + 3))) =
      2 / (ν * (ν + 1) * (ν + 2)) := by
  have ha1 : -(ν + 1) < -1 := by linarith
  have ha2 : -(ν + 2) < -1 := by linarith
  have ha3 : -(ν + 3) < -1 := by linarith
  have hi1 := integrableOn_one_add_rpow ha1
  have hi2 := integrableOn_one_add_rpow ha2
  have hi3 := integrableOn_one_add_rpow ha3
  have hsub : IntegrableOn (fun x : ℝ => (1 + x) ^ (-(ν + 1)) - 2 * (1 + x) ^ (-(ν + 2))) (Ioi (0 : ℝ)) :=
    hi1.sub (hi2.const_mul 2)
  rw [integral_add hsub hi3,
    integral_sub hi1 (hi2.const_mul 2), integral_const_mul,
    integral_Ioi_one_add_rpow ha1, integral_Ioi_one_add_rpow ha2, integral_Ioi_one_add_rpow ha3,
    show -(ν + 1) + 1 = -ν by ring, show -(ν + 2) + 1 = -(ν + 1) by ring,
    show -(ν + 3) + 1 = -(ν + 2) by ring]
  exact aux_g2_alg hν

private lemma hint_v2_aux {ν : ℝ} (hν : 1 < ν) :
    ∫ x in Ioi (0 : ℝ),
      ((1 + x) ^ (-ν) - 2 * (1 + x) ^ (-(ν + 1)) + (1 + x) ^ (-(ν + 2))) =
      2 / ((ν - 1) * ν * (ν + 1)) := by
  have ha0 : -ν < -1 := by linarith
  have ha1 : -(ν + 1) < -1 := by linarith
  have ha2 : -(ν + 2) < -1 := by linarith
  have hi0 := integrableOn_one_add_rpow ha0
  have hi1 := integrableOn_one_add_rpow ha1
  have hi2 := integrableOn_one_add_rpow ha2
  have hsub : IntegrableOn (fun x : ℝ => (1 + x) ^ (-ν) - 2 * (1 + x) ^ (-(ν + 1))) (Ioi (0 : ℝ)) :=
    hi0.sub (hi1.const_mul 2)
  rw [integral_add hsub hi2,
    integral_sub hi0 (hi1.const_mul 2), integral_const_mul,
    integral_Ioi_one_add_rpow ha0, integral_Ioi_one_add_rpow ha1, integral_Ioi_one_add_rpow ha2,
    show -(ν + 1) + 1 = -ν by ring, show -(ν + 2) + 1 = -(ν + 1) by ring]
  exact aux_v2_alg hν

private lemma aux_wt2_pt {q t x f : ℝ} (hq1 : q < 1) (ht : 0 < t) (hx : 0 < x) :
    (1 / (1 - q)) * (x * (1 - q) / (1 + x * (1 - q)) * f) -
      (1 / (1 + t)) * (x * (1 + t) / (1 + x * (1 + t)) * f) =
      (q + t) * (x ^ 2 / ((1 + x * (1 - q)) * (1 + x * (1 + t))) * f) := by
  have hs0 : (1 - q) ≠ 0 := by linarith
  have h1t : (1 + t) ≠ 0 := by linarith
  have h1s : 1 + x * (1 - q) ≠ 0 := by nlinarith
  have h1tx : 1 + x * (1 + t) ≠ 0 := by nlinarith
  field_simp [hs0, h1t, h1s, h1tx]
  ring

private lemma y_fn_pos_and_anti {n : ℕ} (hn : 1 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i)
    (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    (hT_nonconst : 0 < ∑ i : Fin n, (T i - 1) ^ 2)
    {lam q : ℝ} (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ q) (hq1 : q < 1) :
    0 < y_fn T q ∧
    y_fn T q ≤ y_fn T lam ∧
    ((∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))) / (n : ℝ)) =
      y_fn T lam / ((1 - lam) * (1 + lam * y_fn T lam)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_D : ∑ i : Fin n, (T i - 1) = 0 := by
    simp [Finset.sum_sub_distrib, hT_sum]
  -- Helper properties for any r ∈ [0, 1)
  have hprops : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∀ i : Fin n, 0 < 1 + r * (T i - 1)) ∧
      (0 < ∑ i : Fin n, T i / (1 + r * (T i - 1))) ∧
      (∑ i : Fin n, T i * (T i - 1) / (1 + r * (T i - 1)) =
        (1 - r) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1))) ∧
      (∑ i : Fin n, T i / (1 + r * (T i - 1)) =
        (n : ℝ) - r * (1 - r) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1))) ∧
      (0 < ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1))) := by
    intro r hr0 hr1
    have hden : ∀ i : Fin n, 0 < 1 + r * (T i - 1) := fun i => by
      have : 1 + r * (T i - 1) = (1 - r) + r * T i := by ring
      rw [this]; nlinarith [hT_nonneg i]
    have hnum_eq :
        ∑ i : Fin n, T i * (T i - 1) / (1 + r * (T i - 1)) =
          (1 - r) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1)) := by
      have hterm : ∀ i : Fin n,
          T i * (T i - 1) / (1 + r * (T i - 1)) - (T i - 1) =
            (1 - r) * ((T i - 1) ^ 2 / (1 + r * (T i - 1))) := by
        intro i
        have hd := (hden i).ne'
        apply mul_right_cancel₀ hd
        rw [sub_mul, div_mul_cancel₀ _ hd, mul_div_assoc', div_mul_cancel₀ _ hd]
        ring
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_sub_distrib, hsum_D, sub_zero, ← Finset.mul_sum] at hsum
      exact hsum
    have hden_eq :
        ∑ i : Fin n, T i / (1 + r * (T i - 1)) =
          (n : ℝ) - r * (1 - r) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1)) := by
      have hterm : ∀ i : Fin n,
          T i / (1 + r * (T i - 1)) - 1 - (1 - r) * (T i - 1) =
            -(r * (1 - r)) * ((T i - 1) ^ 2 / (1 + r * (T i - 1))) := by
        intro i
        have hd := (hden i).ne'
        apply mul_right_cancel₀ hd
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ hd, mul_div_assoc', div_mul_cancel₀ _ hd]
        ring
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_D, mul_zero, sub_zero] at hsum
      linarith
    have hV_pos : 0 < ∑ i : Fin n, (T i - 1) ^ 2 / (1 + r * (T i - 1)) := by
      obtain ⟨i0, _, hi0⟩ : ∃ i0 ∈ (Finset.univ : Finset (Fin n)), 0 < (T i0 - 1) ^ 2 := by
        by_contra hall
        push_neg at hall
        have hle : ∑ i : Fin n, (T i - 1) ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun i hi => hall i hi
        linarith
      refine Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (hden i).le)
        ⟨i0, Finset.mem_univ i0, div_pos hi0 (hden i0)⟩
    have hden_pos : 0 < ∑ i : Fin n, T i / (1 + r * (T i - 1)) := by
      obtain ⟨i0, _, hi0⟩ : ∃ i0 ∈ (Finset.univ : Finset (Fin n)), 0 < T i0 := by
        by_contra hall
        push_neg at hall
        have hle : ∑ i : Fin n, T i ≤ 0 := Finset.sum_nonpos fun i hi => hall i hi
        linarith
      refine Finset.sum_pos' (fun i _ => div_nonneg (hT_nonneg i) (hden i).le)
        ⟨i0, Finset.mem_univ i0, div_pos hi0 (hden i0)⟩
    exact ⟨hden, hden_pos, hnum_eq, hden_eq, hV_pos⟩
  obtain ⟨hden_q, hSden_q_pos, hnum_q, _, hVq_pos⟩ := hprops q (by linarith) hq1
  obtain ⟨hden_l, hSden_l_pos, hnum_l, hden_l_eq, hVl_pos⟩ := hprops lam hlam0 (by linarith)
  have hyq_pos : 0 < y_fn T q := by
    unfold y_fn
    rw [hnum_q]
    exact div_pos (mul_pos (by linarith) hVq_pos) hSden_q_pos
  -- Double-sum monotonicity: S_num(lam) * S_den(q) ≥ S_num(q) * S_den(lam)
  have hy_anti : y_fn T q ≤ y_fn T lam := by
    unfold y_fn
    rw [div_le_div_iff₀ hSden_q_pos hSden_l_pos]
    set a : Fin n → ℝ := fun i => 1 + lam * (T i - 1)
    set b : Fin n → ℝ := fun i => 1 + q * (T i - 1)
    have hdiff :
        2 * ((∑ i : Fin n, T i * (T i - 1) / a i) * (∑ j : Fin n, T j / b j) -
            (∑ i : Fin n, T i * (T i - 1) / b i) * (∑ j : Fin n, T j / a j)) =
          (q - lam) * ∑ i : Fin n, ∑ j : Fin n,
            T i * T j * (T i - T j) ^ 2 / (a i * a j * b i * b j) := by
      have h1 :
          (∑ i : Fin n, T i * (T i - 1) / a i) * (∑ j : Fin n, T j / b j) -
            (∑ i : Fin n, T i * (T i - 1) / b i) * (∑ j : Fin n, T j / a j) =
          ∑ i : Fin n, ∑ j : Fin n,
            T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hai := (hden_l i).ne'
        have hbi := (hden_q i).ne'
        have haj := (hden_l j).ne'
        have hbj := (hden_q j).ne'
        field_simp [hai, hbi, haj, hbj]
      have hswap :
          ∑ i : Fin n, ∑ j : Fin n,
            T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j)) =
          ∑ i : Fin n, ∑ j : Fin n,
            -(T i * T j * (T j - 1) * (1 / (a i * b j) - 1 / (b i * a j))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 :
          2 * ∑ i : Fin n, ∑ j : Fin n,
              T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j)) =
            ∑ i : Fin n, ∑ j : Fin n,
              T i * T j * (T i - T j) * (1 / (a i * b j) - 1 / (b i * a j)) := by
        calc 2 * ∑ i : Fin n, ∑ j : Fin n,
                T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j))
            = (∑ i : Fin n, ∑ j : Fin n,
                T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j))) +
              (∑ i : Fin n, ∑ j : Fin n,
                T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j))) := two_mul _
          _ = (∑ i : Fin n, ∑ j : Fin n,
                T i * T j * (T i - 1) * (1 / (a i * b j) - 1 / (b i * a j))) +
              (∑ i : Fin n, ∑ j : Fin n,
                -(T i * T j * (T j - 1) * (1 / (a i * b j) - 1 / (b i * a j)))) := by rw [hswap]
          _ = ∑ i : Fin n, ∑ j : Fin n,
                T i * T j * (T i - T j) * (1 / (a i * b j) - 1 / (b i * a j)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hai := (hden_l i).ne'
      have hbi := (hden_q i).ne'
      have haj := (hden_l j).ne'
      have hbj := (hden_q j).ne'
      have hba : b i * a j - a i * b j = (q - lam) * (T i - T j) := by
        simp only [a, b]; ring
      have hfrac : 1 / (a i * b j) - 1 / (b i * a j) =
          (q - lam) * (T i - T j) / (a i * a j * b i * b j) := by
        rw [← hba]
        have hd3 : a i * a j * b i * b j ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hai haj) hbi) hbj
        apply mul_right_cancel₀ hd3
        rw [div_mul_cancel₀ _ hd3, sub_mul]
        have hL1 : 1 / (a i * b j) * (a i * a j * b i * b j) = b i * a j := by
          calc 1 / (a i * b j) * (a i * a j * b i * b j)
              = ((a i * b j)⁻¹ * (a i * b j)) * (b i * a j) := by rw [one_div]; ring
            _ = b i * a j := by rw [inv_mul_cancel₀ (mul_ne_zero hai hbj), one_mul]
        have hL2 : 1 / (b i * a j) * (a i * a j * b i * b j) = a i * b j := by
          calc 1 / (b i * a j) * (a i * a j * b i * b j)
              = ((b i * a j)⁻¹ * (b i * a j)) * (a i * b j) := by rw [one_div]; ring
            _ = a i * b j := by rw [inv_mul_cancel₀ (mul_ne_zero hbi haj), one_mul]
        rw [hL1, hL2]
      rw [hfrac]; ring
    have hnn : 0 ≤ (q - lam) * ∑ i : Fin n, ∑ j : Fin n,
        T i * T j * (T i - T j) ^ 2 / (a i * a j * b i * b j) := by
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      have hden_pos : 0 < a i * a j * b i * b j :=
        mul_pos (mul_pos (mul_pos (hden_l i) (hden_l j)) (hden_q i)) (hden_q j)
      exact div_nonneg (mul_nonneg (mul_nonneg (hT_nonneg i) (hT_nonneg j)) (sq_nonneg _))
        hden_pos.le
    linarith
  -- V(lam) formula
  have hV_eq :
      ((∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))) / (n : ℝ)) =
        y_fn T lam / ((1 - lam) * (1 + lam * y_fn T lam)) := by
    set V : ℝ := (∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))) / (n : ℝ)
    have hyl_pos : 0 < y_fn T lam := lt_of_lt_of_le hyq_pos hy_anti
    have h1 : y_fn T lam = (1 - lam) * V / (1 - lam * (1 - lam) * V) := by
      unfold y_fn
      rw [hnum_l, hden_l_eq]
      have hsumV : ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) = (n : ℝ) * V := by
        simp only [V]; exact (mul_div_cancel₀ _ hn_pos.ne').symm
      rw [hsumV]
      have hden_ne : (n : ℝ) - lam * (1 - lam) * ((n : ℝ) * V) ≠ 0 := by
        rw [← hsumV, ← hden_l_eq]; exact hSden_l_pos.ne'
      have hden2_ne : 1 - lam * (1 - lam) * V ≠ 0 := by
        intro h0
        apply hden_ne
        calc (n : ℝ) - lam * (1 - lam) * ((n : ℝ) * V)
            = (n : ℝ) * (1 - lam * (1 - lam) * V) := by ring
          _ = 0 := by rw [h0, mul_zero]
      field_simp [hden_ne, hden2_ne]
    have hden_pos : 0 < (1 - lam) * (1 + lam * y_fn T lam) :=
      mul_pos (by linarith) (by nlinarith)
    have hden2_ne : 1 - lam * (1 - lam) * V ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      linarith
    rw [eq_div_iff hden_pos.ne']
    have h1' : y_fn T lam * (1 - lam * (1 - lam) * V) = (1 - lam) * V :=
      (eq_div_iff hden2_ne).mp h1
    nlinarith only [h1']
  exact ⟨hyq_pos, hy_anti, hV_eq⟩

end Helpers

theorem gaussian_basic_props
    {n : ℕ} (hn : 3 ≤ n)
    {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) (hQ_sum : ∑ i : Fin n, Q i = (n : ℝ)) :
    0 < I_gauss Q ∧
    1 ≤ h_gauss Q ∧
    (∀ i, 0 ≤ W_gauss Q i) ∧
    (∑ i : Fin n, W_gauss Q i = 1) ∧
    (∑ i : Fin n, W_gauss Q i * Q i = (n : ℝ) / 2 - (I_gauss Q)⁻¹) ∧
    (∀ i j, Q i ≤ Q j →
      W_gauss Q i ≤ W_gauss Q j ∧ W_gauss Q j / Q j ≤ W_gauss Q i / Q i) := by
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : -(n : ℝ) / 2 < -1 := by linarith
  have hF_int : IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := integrableOn_F_gauss hn hQ_pos
  have hI_ge : (1 : ℝ) / ((n : ℝ) / 2 - 1) ≤ I_gauss Q := by
    have hlow := integral_Ioi_one_add_rpow ha
    have hmono : ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-(n : ℝ) / 2) ≤ ∫ x in Ioi (0 : ℝ), F_gauss Q x := by
      refine setIntegral_mono_on (integrableOn_one_add_rpow ha) hF_int measurableSet_Ioi ?_
      intro x hx
      exact F_gauss_ge_one_add_rpow hQ_pos hQ_sum hx.out.le
    have hcalc : -1 / (-(n : ℝ) / 2 + 1) = 1 / ((n : ℝ) / 2 - 1) := by
      have hne1 : -(n : ℝ) / 2 + 1 ≠ 0 := by linarith
      have hne2 : (n : ℝ) / 2 - 1 ≠ 0 := by linarith
      rw [div_eq_div_iff hne1 hne2]; ring
    rw [hlow, hcalc] at hmono
    exact hmono
  have hI_pos : 0 < I_gauss Q := lt_of_lt_of_le (div_pos one_pos (by linarith)) hI_ge
  have hh_ge : 1 ≤ h_gauss Q := by
    unfold h_gauss
    have hpos : 0 < (n : ℝ) / 2 - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hI_ge hpos.le
    rwa [mul_one_div_cancel hpos.ne'] at hmul
  have hW_nn : ∀ i : Fin n, 0 ≤ W_gauss Q i := by
    intro i
    unfold W_gauss
    refine div_nonneg (mul_nonneg (by norm_num) ?_) hI_pos.le
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx.out
    exact mul_nonneg (div_nonneg (by nlinarith [hQ_pos i]) (by nlinarith [hQ_pos i]))
      (F_gauss_pos hQ_pos hx0.le).le
  -- Integrate (x * F_gauss Q x)' on (0, ∞) to get ∑ W_gauss Q i = 1
  have hsum_W : ∑ i : Fin n, W_gauss Q i = 1 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => t * F_gauss Q t)
          (F_gauss Q x - (1 / 2 : ℝ) *
            (∑ i : Fin n, (x * Q i / (1 + x * Q i)) * F_gauss Q x)) x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => t * F_gauss Q t)
          (1 * F_gauss Q x + x * (-(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x)) x :=
        (hasDerivAt_id x).mul (hasDerivAt_F_gauss hQ_pos hx)
      have hsub :
          (1 / 2 : ℝ) * (∑ i : Fin n, (x * Q i / (1 + x * Q i)) * F_gauss Q x) =
            -(x * (-(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x)) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        have : ∑ i : Fin n, x * Q i / (1 + x * Q i) =
            x * ∑ i : Fin n, Q i / (1 + x * Q i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [← Finset.mul_sum, this]; ring
      convert h1 using 1
      linarith
    have hfrac_sum_int :
        IntegrableOn (fun x : ℝ => ∑ i : Fin n, (x * Q i / (1 + x * Q i)) * F_gauss Q x)
          (Ioi (0 : ℝ)) :=
      integrable_finsetSum Finset.univ fun i _ => integrableOn_frac_F_gauss hn hQ_pos i
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hF_int.sub (hfrac_sum_int.const_mul (1 / 2 : ℝ)))
      (tendsto_mul_F_gauss_atTop hn hQ_pos)
    simp only [zero_mul, sub_zero] at hftc
    rw [integral_sub hF_int (hfrac_sum_int.const_mul (1 / 2 : ℝ)), integral_const_mul,
      integral_finsetSum Finset.univ fun i _ => integrableOn_frac_F_gauss hn hQ_pos i] at hftc
    unfold W_gauss
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change ((1 / 2 : ℝ) * ∑ i : Fin n, ∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) /
      I_gauss Q = 1
    rw [div_eq_one_iff_eq hI_pos.ne']
    unfold I_gauss
    linarith
  -- Integrate (F_gauss Q x)' on (0, ∞) to get ∑ W_gauss Q i * Q i = n / 2 - (I_gauss Q)⁻¹
  have hsum_WQ : ∑ i : Fin n, W_gauss Q i * Q i = (n : ℝ) / 2 - (I_gauss Q)⁻¹ := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (F_gauss Q)
          (-(1 / 2 : ℝ) *
            ((n : ℝ) * F_gauss Q x -
              ∑ i : Fin n, Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x))) x := by
      intro x hx
      have h1 := hasDerivAt_F_gauss hQ_pos hx
      convert h1 using 1
      have hsplit : ∀ i : Fin n,
          Q i / (1 + x * Q i) = Q i - Q i * (x * Q i / (1 + x * Q i)) := by
        intro i
        have hden : 1 + x * Q i ≠ 0 := by nlinarith [hx.out, hQ_pos i]
        apply mul_right_cancel₀ hden
        rw [div_mul_cancel₀ _ hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
      have hsum_eq :
          (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x =
            (n : ℝ) * F_gauss Q x -
              ∑ i : Fin n, Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x) := by
        calc (∑ i : Fin n, Q i / (1 + x * Q i)) * F_gauss Q x
            = (∑ i : Fin n, (Q i - Q i * (x * Q i / (1 + x * Q i)))) * F_gauss Q x := by
                congr 1; exact Finset.sum_congr rfl fun i _ => hsplit i
          _ = (∑ i : Fin n, Q i) * F_gauss Q x -
                (∑ i : Fin n, Q i * (x * Q i / (1 + x * Q i))) * F_gauss Q x := by
                rw [Finset.sum_sub_distrib, sub_mul]
          _ = (n : ℝ) * F_gauss Q x -
                ∑ i : Fin n, Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x) := by
                rw [hQ_sum, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [mul_assoc, hsum_eq]
    have hterm_int : ∀ i : Fin n,
        IntegrableOn (fun x : ℝ => Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x))
          (Ioi (0 : ℝ)) :=
      fun i => (integrableOn_frac_F_gauss hn hQ_pos i).const_mul (Q i)
    have hsum_int :
        IntegrableOn (fun x : ℝ => ∑ i : Fin n, Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x))
          (Ioi (0 : ℝ)) :=
      integrable_finsetSum Finset.univ fun i _ => hterm_int i
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (((hF_int.const_mul (n : ℝ)).sub hsum_int).const_mul (-(1 / 2 : ℝ)))
      (tendsto_F_gauss_atTop hn hQ_pos)
    rw [F_gauss_zero, zero_sub, integral_const_mul,
      integral_sub (hF_int.const_mul (n : ℝ)) hsum_int, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ => hterm_int i] at hftc
    have hrew :
        ∑ i : Fin n, ∫ x in Ioi (0 : ℝ), Q i * ((x * Q i / (1 + x * Q i)) * F_gauss Q x) =
          2 * I_gauss Q * ∑ i : Fin n, W_gauss Q i * Q i := by
      simp_rw [integral_const_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold W_gauss
      field_simp [hI_pos.ne']
    rw [hrew] at hftc
    change -(1 / 2 : ℝ) * ((n : ℝ) * I_gauss Q - 2 * I_gauss Q * ∑ i : Fin n, W_gauss Q i * Q i) =
      -1 at hftc
    field_simp [hI_pos.ne'] at hftc ⊢
    linarith
  have hmono : ∀ i j : Fin n, Q i ≤ Q j →
      W_gauss Q i ≤ W_gauss Q j ∧ W_gauss Q j / Q j ≤ W_gauss Q i / Q i := by
    intro i j hij
    constructor
    · unfold W_gauss
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hI_pos.le
      refine setIntegral_mono_on (integrableOn_frac_F_gauss hn hQ_pos i)
        (integrableOn_frac_F_gauss hn hQ_pos j) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx.out
      have hF_nn : 0 ≤ F_gauss Q x := (F_gauss_pos hQ_pos hx0.le).le
      refine mul_le_mul_of_nonneg_right ?_ hF_nn
      have hdi : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
      have hdj : 0 < 1 + x * Q j := by nlinarith [hQ_pos j]
      rw [div_le_div_iff₀ hdi hdj]
      nlinarith
    · unfold W_gauss
      have hQi : 0 < Q i := hQ_pos i
      have hQj : 0 < Q j := hQ_pos j
      have hdiv_eq : ∀ k : Fin n,
          ((1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), (x * Q k / (1 + x * Q k)) * F_gauss Q x) /
              I_gauss Q) / Q k =
            (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), (x / (1 + x * Q k)) * F_gauss Q x) /
              I_gauss Q := by
        intro k
        have hQk : Q k ≠ 0 := (hQ_pos k).ne'
        have hint :
            ∫ x in Ioi (0 : ℝ), (x * Q k / (1 + x * Q k)) * F_gauss Q x =
              Q k * ∫ x in Ioi (0 : ℝ), (x / (1 + x * Q k)) * F_gauss Q x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
        rw [hint]
        field_simp [hQk, hI_pos.ne']
      rw [hdiv_eq j, hdiv_eq i]
      have hint_k : ∀ k : Fin n,
          IntegrableOn (fun x : ℝ => (x / (1 + x * Q k)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
        intro k
        have h1 : IntegrableOn
            (fun x : ℝ => (Q k)⁻¹ * ((x * Q k / (1 + x * Q k)) * F_gauss Q x)) (Ioi (0 : ℝ)) :=
          (integrableOn_frac_F_gauss hn hQ_pos k).const_mul (Q k)⁻¹
        refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
        have hQk : Q k ≠ 0 := (hQ_pos k).ne'
        field_simp [hQk]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hI_pos.le
      refine setIntegral_mono_on (hint_k j) (hint_k i) measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx.out
      have hF_nn : 0 ≤ F_gauss Q x := (F_gauss_pos hQ_pos hx0.le).le
      refine mul_le_mul_of_nonneg_right ?_ hF_nn
      have hdi : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
      have hdj : 0 < 1 + x * Q j := by nlinarith [hQ_pos j]
      rw [div_le_div_iff₀ hdj hdi]
      nlinarith [mul_le_mul_of_nonneg_left hij hx0.le]
  exact ⟨hI_pos, hh_ge, hW_nn, hsum_W, hsum_WQ, hmono⟩

private lemma aux_log_deriv_Fs (ν q y x : ℝ)
    (h1x : 1 + x ≠ 0) (h1s : 1 + x * (1 - q) ≠ 0)
    (h1t : 1 + x * (1 + q * y) ≠ 0) (hqt : q + q * y ≠ 0) :
    -(ν * (q * y) / (q + q * y) * (1 - q) / (1 + x * (1 - q)) +
        ν * q / (q + q * y) * (1 + q * y) / (1 + x * (1 + q * y))) =
      -ν / (1 + x) +
        ν * (q ^ 2 * x / (1 + x) ^ 3) *
          (y / (((1 + x * (1 - q)) / (1 + x)) * ((1 + x * (1 + q * y)) / (1 + x)))) := by
  have hden : (1 + x) ^ 3 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h1x) h1s) h1t) hqt
  apply mul_right_cancel₀ hden
  have hL1 : ν * (q * y) / (q + q * y) * (1 - q) / (1 + x * (1 - q)) *
      ((1 + x) ^ 3 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y)) =
      ν * (q * y) * (1 - q) * (1 + x) ^ 3 * (1 + x * (1 + q * y)) := by
    calc _ = (ν * (q * y) / (q + q * y) * (q + q * y)) *
              ((1 - q) / (1 + x * (1 - q)) * (1 + x * (1 - q))) *
              ((1 + x) ^ 3 * (1 + x * (1 + q * y))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hqt, div_mul_cancel₀ _ h1s]; ring
  have hL2 : ν * q / (q + q * y) * (1 + q * y) / (1 + x * (1 + q * y)) *
      ((1 + x) ^ 3 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y)) =
      ν * q * (1 + q * y) * (1 + x) ^ 3 * (1 + x * (1 - q)) := by
    calc _ = (ν * q / (q + q * y) * (q + q * y)) *
              ((1 + q * y) / (1 + x * (1 + q * y)) * (1 + x * (1 + q * y))) *
              ((1 + x) ^ 3 * (1 + x * (1 - q))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hqt, div_mul_cancel₀ _ h1t]; ring
  have hR1 : -ν / (1 + x) *
      ((1 + x) ^ 3 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y)) =
      -ν * (1 + x) ^ 2 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y) := by
    calc _ = (-ν / (1 + x) * (1 + x)) *
              ((1 + x) ^ 2 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h1x]; ring
  have hR2 : ν * (q ^ 2 * x / (1 + x) ^ 3) *
      (y / (((1 + x * (1 - q)) / (1 + x)) * ((1 + x * (1 + q * y)) / (1 + x)))) *
      ((1 + x) ^ 3 * (1 + x * (1 - q)) * (1 + x * (1 + q * y)) * (q + q * y)) =
      ν * q ^ 2 * x * y * (1 + x) ^ 2 * (q + q * y) := by
    have hprod_div : ((1 + x * (1 - q)) / (1 + x)) * ((1 + x * (1 + q * y)) / (1 + x)) =
        ((1 + x * (1 - q)) * (1 + x * (1 + q * y))) / (1 + x) ^ 2 := by
      rw [div_mul_div_comm, sq]
    rw [hprod_div, div_div_eq_mul_div]
    calc _ = (ν * (q ^ 2 * x / (1 + x) ^ 3 * (1 + x) ^ 3)) *
              (y * (1 + x) ^ 2 / ((1 + x * (1 - q)) * (1 + x * (1 + q * y))) *
                ((1 + x * (1 - q)) * (1 + x * (1 + q * y)))) * (q + q * y) := by ring
      _ = _ := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 h1x), div_mul_cancel₀ _ (mul_ne_zero h1s h1t)]; ring
  rw [neg_mul, add_mul, add_mul, hL1, hL2, hR1, hR2]
  ring

private lemma aux_log_deriv_F_term (q x Ti : ℝ)
    (h1x : 1 + x ≠ 0) (hQi : 1 + x * (1 - q + q * Ti) ≠ 0) :
    (1 - q + q * Ti) / (1 + x * (1 - q + q * Ti)) - 1 / (1 + x) - (q / (1 + x) ^ 2) * (Ti - 1) =
      -(q ^ 2 * x / (1 + x) ^ 3) * ((Ti - 1) ^ 2 / ((1 + x * (1 - q + q * Ti)) / (1 + x))) := by
  have hden : (1 + x) ^ 3 * (1 + x * (1 - q + q * Ti)) ≠ 0 := mul_ne_zero (pow_ne_zero 3 h1x) hQi
  apply mul_right_cancel₀ hden
  have h1 : (1 - q + q * Ti) / (1 + x * (1 - q + q * Ti)) * ((1 + x) ^ 3 * (1 + x * (1 - q + q * Ti))) =
      (1 - q + q * Ti) * (1 + x) ^ 3 := by
    rw [mul_comm ((1 + x) ^ 3), ← mul_assoc, div_mul_cancel₀ _ hQi]
  have h2 : 1 / (1 + x) * ((1 + x) ^ 3 * (1 + x * (1 - q + q * Ti))) =
      (1 + x) ^ 2 * (1 + x * (1 - q + q * Ti)) := by
    calc _ = (1 / (1 + x) * (1 + x)) * ((1 + x) ^ 2 * (1 + x * (1 - q + q * Ti))) := by ring
      _ = _ := by rw [one_div_mul_cancel h1x, one_mul]
  have h3 : (q / (1 + x) ^ 2) * (Ti - 1) * ((1 + x) ^ 3 * (1 + x * (1 - q + q * Ti))) =
      q * (Ti - 1) * (1 + x) * (1 + x * (1 - q + q * Ti)) := by
    calc _ = (q / (1 + x) ^ 2 * (1 + x) ^ 2) * ((Ti - 1) * (1 + x) * (1 + x * (1 - q + q * Ti))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1x)]; ring
  have h4 : -(q ^ 2 * x / (1 + x) ^ 3) * ((Ti - 1) ^ 2 / ((1 + x * (1 - q + q * Ti)) / (1 + x))) *
      ((1 + x) ^ 3 * (1 + x * (1 - q + q * Ti))) =
      -(q ^ 2 * x * (Ti - 1) ^ 2 * (1 + x)) := by
    rw [div_div_eq_mul_div]
    calc _ = -((q ^ 2 * x / (1 + x) ^ 3 * (1 + x) ^ 3) *
              ((Ti - 1) ^ 2 * (1 + x) / (1 + x * (1 - q + q * Ti)) * (1 + x * (1 - q + q * Ti)))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 h1x), div_mul_cancel₀ _ hQi]; ring
  rw [sub_mul, sub_mul, h1, h2, h3, h4]
  ring

private lemma aux_step3_hj_lb {n : ℕ} (hn3 : 3 ≤ n)
    {ν s q t Is J0 j : ℝ} {Fs : ℝ → ℝ}
    (hν_def : ν = (n : ℝ) / 2) (hs_def : s = 1 - q)
    (hq0 : 0 < q) (hs0 : 0 < s) (ht_pos : 0 < t) (h1t_pos : 0 < 1 + t)
    (hIs_pos : 0 < Is) (htq : t ≤ q)
    (hFs_pos : ∀ x, 0 ≤ x → 0 < Fs x)
    (hFs_cont : ContinuousOn Fs (Ici (0 : ℝ)))
    (hFs_int : IntegrableOn Fs (Ioi (0 : ℝ)))
    (hFs_ratio_mono : MonotoneOn (fun x : ℝ => Fs x / (1 + x) ^ (-ν)) (Ici (0 : ℝ)))
    (hint_J0 : IntegrableOn (fun x : ℝ => (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x) (Ioi (0 : ℝ)))
    (hIs_eq : Is = ∫ x in Ioi (0 : ℝ), Fs x)
    (hJ0_eq : J0 = (ν / Is) * ∫ x in Ioi (0 : ℝ), (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x)
    (hj_eq : j = s * (1 + t) * J0) :
    (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j := by
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hν_gt1 : 1 < ν := by linarith
  have hν_pos : 0 < ν := by linarith
  have hdom_v2 : ∀ x ∈ Ioi (0 : ℝ),
      (x / (1 + x)) ^ 2 * Fs x ≤ (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x := by
    intro x hx
    have hx0 : 0 < x := hx.out
    refine mul_le_mul_of_nonneg_right ?_ (hFs_pos x hx0.le).le
    rw [div_pow]
    have hden_le : (1 + x * s) * (1 + x * (1 + t)) ≤ (1 + x) ^ 2 := by
      have hdiff : (1 + x) ^ 2 - (1 + x * s) * (1 + x * (1 + t)) =
          (q - t) * x + (q - t + q * t) * x ^ 2 := by rw [hs_def]; ring
      have hnn : 0 ≤ (q - t) * x + (q - t + q * t) * x ^ 2 :=
        add_nonneg (mul_nonneg (by linarith) hx0.le)
          (mul_nonneg (add_nonneg (by linarith) (mul_nonneg hq0.le ht_pos.le)) (sq_nonneg x))
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg x)
      (mul_pos (by positivity) (by positivity)) hden_le
  have hint_v2_Fs : IntegrableOn (fun x : ℝ => (x / (1 + x)) ^ 2 * Fs x) (Ioi (0 : ℝ)) := by
    refine hFs_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => (x / (1 + x)) ^ 2 * Fs x) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.mul ?_ (hFs_cont.mono Ioi_subset_Ici_self)
        refine (ContinuousOn.div (continuous_id : Continuous (fun x : ℝ => x)).continuousOn
          (continuous_const.add (continuous_id : Continuous (fun x : ℝ => x))).continuousOn
          fun (x : ℝ) hx => (by linarith [hx.out] : 0 < 1 + x).ne').pow 2
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx.out
      have h1x : 0 < 1 + x := by positivity
      have hfr1 : x / (1 + x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
      have hfr0 : 0 ≤ x / (1 + x) := by positivity
      have hsq1 : (x / (1 + x)) ^ 2 ≤ 1 := by nlinarith
      have hFnn : 0 ≤ Fs x := (hFs_pos x hx0.le).le
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hFnn)]
      nlinarith
  have ha0 : -ν < -1 := by linarith
  have ha1 : -(ν + 1) < -1 := by linarith
  have ha2 : -(ν + 2) < -1 := by linarith
  have hi0 := integrableOn_one_add_rpow ha0
  have hi1 := integrableOn_one_add_rpow ha1
  have hi2 := integrableOn_one_add_rpow ha2
  have hv2_eq : ∀ x ∈ Ioi (0 : ℝ),
      (x / (1 + x)) ^ 2 * (1 + x) ^ (-ν) =
        (1 + x) ^ (-ν) - 2 * (1 + x) ^ (-(ν + 1)) + (1 + x) ^ (-(ν + 2)) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.out]
    have h1 : (1 + x) ^ (-(ν + 1)) = (1 + x)⁻¹ * (1 + x) ^ (-ν) := by
      rw [show -(ν + 1) = (-1 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg_one]
    have h2 : (1 + x) ^ (-(ν + 2)) = ((1 + x) ^ 2)⁻¹ * (1 + x) ^ (-ν) := by
      rw [show -(ν + 2) = (-2 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg h1x.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2]; field_simp [h1x.ne']; ring
  have hint_v2_pow :
      IntegrableOn (fun x : ℝ => (x / (1 + x)) ^ 2 * (1 + x) ^ (-ν)) (Ioi (0 : ℝ)) := by
    have hsub : IntegrableOn (fun x : ℝ => (1 + x) ^ (-ν) - 2 * (1 + x) ^ (-(ν + 1))) (Ioi (0 : ℝ)) :=
      hi0.sub (hi1.const_mul 2)
    exact (hsub.add hi2).congr_fun (fun x hx => (hv2_eq x hx).symm) measurableSet_Ioi
  have hval_v2 :
      ∫ x in Ioi (0 : ℝ), (x / (1 + x)) ^ 2 * (1 + x) ^ (-ν) =
        2 / ((ν - 1) * ν * (ν + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hv2_eq]
    exact hint_v2_aux hν_gt1
  have hval_0 : ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-ν) = 1 / (ν - 1) := by
    rw [integral_Ioi_one_add_rpow ha0]
    have h1 : -ν + 1 ≠ 0 := by linarith
    have h2 : ν - 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hcheb :
      (∫ x in Ioi (0 : ℝ), (x / (1 + x)) ^ 2 * (1 + x) ^ (-ν)) * Is ≤
        (∫ x in Ioi (0 : ℝ), (1 + x) ^ (-ν)) *
          ∫ x in Ioi (0 : ℝ), (x / (1 + x)) ^ 2 * Fs x := by
    have hf_mono : MonotoneOn (fun x : ℝ => (x / (1 + x)) ^ 2) (Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := hx.out
      have hy0 : 0 < y := hy.out
      have hlin : x / (1 + x) ≤ y / (1 + y) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact pow_le_pow_left₀ (div_nonneg hx0.le (by linarith)) hlin 2
    have hg_mono : MonotoneOn (fun x : ℝ => Fs x / (1 + x) ^ (-ν)) (Ioi (0 : ℝ)) :=
      hFs_ratio_mono.mono Ioi_subset_Ici_self
    have hgμ_eq : ∀ x ∈ Ioi (0 : ℝ), (Fs x / (1 + x) ^ (-ν)) * (1 + x) ^ (-ν) = Fs x :=
      fun x hx => div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [hx.out]) _).ne'
    have hfgμ_eq : ∀ x ∈ Ioi (0 : ℝ),
        (x / (1 + x)) ^ 2 * (Fs x / (1 + x) ^ (-ν)) * (1 + x) ^ (-ν) =
          (x / (1 + x)) ^ 2 * Fs x := fun x hx => by
      rw [mul_assoc, hgμ_eq x hx]
    have hc := chebyshev_Ioi_nonneg hf_mono hg_mono
      (fun x hx => Real.rpow_nonneg (by linarith [hx.out]) _)
      hi0 hint_v2_pow
      (hFs_int.congr_fun (fun x hx => (hgμ_eq x hx).symm) measurableSet_Ioi)
      (hint_v2_Fs.congr_fun (fun x hx => (hfgμ_eq x hx).symm) measurableSet_Ioi)
    rw [setIntegral_congr_fun measurableSet_Ioi hgμ_eq,
      setIntegral_congr_fun measurableSet_Ioi hfgμ_eq, ← hIs_eq] at hc
    exact hc
  have hv2_le_J0 :
      ∫ x in Ioi (0 : ℝ), (x / (1 + x)) ^ 2 * Fs x ≤
        ∫ x in Ioi (0 : ℝ), (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x :=
    setIntegral_mono_on hint_v2_Fs hint_J0 measurableSet_Ioi hdom_v2
  set I_J0 : ℝ := ∫ x in Ioi (0 : ℝ), (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x
  have hJ0_lb : 4 / ((n : ℝ) + 2) ≤ J0 := by
    have hcheb' : (2 / ((ν - 1) * ν * (ν + 1))) * Is ≤ (1 / (ν - 1)) * I_J0 := by
      rw [hval_v2, hval_0] at hcheb
      exact le_trans hcheb (mul_le_mul_of_nonneg_left hv2_le_J0 (by positivity))
    have h1 : 2 / (ν + 1) ≤ J0 := by
      have hmul : (ν - 1) * ν * ((2 / ((ν - 1) * ν * (ν + 1))) * Is) ≤
          (ν - 1) * ν * ((1 / (ν - 1)) * I_J0) :=
        mul_le_mul_of_nonneg_left hcheb' (by positivity)
      have hL : (ν - 1) * ν * ((2 / ((ν - 1) * ν * (ν + 1))) * Is) = (2 / (ν + 1)) * Is := by
        have hν1 : ν - 1 ≠ 0 := by linarith
        have hνp : ν + 1 ≠ 0 := by linarith
        field_simp [hν1, hν_pos.ne', hνp]
      have hR : (ν - 1) * ν * ((1 / (ν - 1)) * I_J0) = J0 * Is := by
        have hν1 : ν - 1 ≠ 0 := by linarith
        rw [hJ0_eq]
        field_simp [hν1, hIs_pos.ne']
      rw [hL, hR] at hmul
      exact le_of_mul_le_mul_right hmul hIs_pos
    have heq : 4 / ((n : ℝ) + 2) = 2 / (ν + 1) := by
      rw [hν_def]
      have h1' : (n : ℝ) + 2 ≠ 0 := by linarith
      have h2' : (n : ℝ) / 2 + 1 ≠ 0 := by linarith
      field_simp [h1', h2']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hJ0_lb (mul_nonneg hs0.le h1t_pos.le)
  rw [hj_eq]; linarith

set_option maxHeartbeats 600000 in
theorem step3_two_point_comparison
    {n : ℕ} (hn : 3 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i)
    (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    (hT_nonconst : 0 < ∑ i : Fin n, (T i - 1) ^ 2)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let s := 1 - q
    let Q := fun i => s + q * T i
    let t := q * y_fn T q
    let ν := (n : ℝ) / 2
    ∃ j : ℝ,
      0 ≤ j ∧ j ≤ 1 ∧
      (∀ i, 1 - q * (1 - j) ≤ (n : ℝ) * W_gauss Q i) ∧
      (1 + t * (1 - j) ≤ ∑ i : Fin n, W_gauss Q i * T i) ∧
      ((h_gauss Q)⁻¹ ≤ 1 - q * t * (1 - j) / (ν - 1)) ∧
      (t ≤ q → (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j) := by
  intro s Q t ν
  have hn1 : 1 ≤ n := by omega
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hν_gt1 : 1 < ν := by simp only [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  have hs0 : 0 < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  have hQ_pos : ∀ i : Fin n, 0 < Q i := fun i => by
    show 0 < (1 - q) + q * T i; nlinarith [hT_nonneg i]
  have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) := by
    simp only [Q, s, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hyq_pos : 0 < y_fn T q :=
    (y_fn_pos_and_anti hn1 hT_nonneg hT_sum hT_nonconst hq0.le le_rfl hq1).1
  have ht_pos : 0 < t := mul_pos hq0 hyq_pos
  have hqt_pos : 0 < q + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  obtain ⟨hI_pos, _, _, hW_sum, hWQ_sum, _⟩ := gaussian_basic_props hn hQ_pos hQ_sum
  -- Define two-point comparison density F_*
  set α_m : ℝ := ν * t / (q + t)
  set α_p : ℝ := ν * q / (q + t)
  have hα_m_pos : 0 < α_m := by positivity
  have hα_p_pos : 0 < α_p := by positivity
  have hα_sum : α_m + α_p = ν := by
    simp only [α_m, α_p]; field_simp [hqt_pos.ne']; ring
  have hα_wt : α_m * s + α_p * (1 + t) = ν := by
    simp only [α_m, α_p, s]; field_simp [hqt_pos.ne']; ring
  let Fs : ℝ → ℝ := fun x => (1 + x * s) ^ (-α_m) * (1 + x * (1 + t)) ^ (-α_p)
  have hFs_zero : Fs 0 = 1 := by simp [Fs]
  have hFs_pos : ∀ x : ℝ, 0 ≤ x → 0 < Fs x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos (by nlinarith) _) (Real.rpow_pos_of_pos (by nlinarith) _)
  have hFs_dom : ∀ x : ℝ, 0 ≤ x → Fs x ≤ s ^ (-ν) * (1 + x) ^ (-ν) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hsx : s * (1 + x) ≤ 1 + x * s := by nlinarith
    have htx : 1 + x * s ≤ 1 + x * (1 + t) := by nlinarith
    have h1 : (1 + x * (1 + t)) ^ (-α_p) ≤ (1 + x * s) ^ (-α_p) :=
      Real.rpow_le_rpow_of_nonpos (by nlinarith) htx (by linarith)
    have h2 : Fs x ≤ (1 + x * s) ^ (-ν) := by
      calc Fs x = (1 + x * s) ^ (-α_m) * (1 + x * (1 + t)) ^ (-α_p) := rfl
        _ ≤ (1 + x * s) ^ (-α_m) * (1 + x * s) ^ (-α_p) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by nlinarith) _)
        _ = (1 + x * s) ^ (-α_m + -α_p) := (Real.rpow_add (by nlinarith) _ _).symm
        _ = (1 + x * s) ^ (-ν) := by rw [show -α_m + -α_p = -ν by linarith]
    have h3 : (1 + x * s) ^ (-ν) ≤ (s * (1 + x)) ^ (-ν) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hs0 h1x) hsx (by linarith)
    rw [Real.mul_rpow hs0.le h1x.le] at h3
    exact le_trans h2 h3
  have hasDerivAt_Fs : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt Fs (-(α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))) * Fs x) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.out
    have h1s : 0 < 1 + x * s := by nlinarith
    have h1t' : 0 < 1 + x * (1 + t) := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => (1 + u * s) ^ (-α_m))
        (s * (-α_m) * (1 + x * s) ^ (-α_m - 1)) x := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + u * s) s x := by
        simpa using ((hasDerivAt_id x).mul_const s).const_add 1
      exact hlin.rpow_const (Or.inl h1s.ne')
    have hd2 : HasDerivAt (fun u : ℝ => (1 + u * (1 + t)) ^ (-α_p))
        ((1 + t) * (-α_p) * (1 + x * (1 + t)) ^ (-α_p - 1)) x := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + u * (1 + t)) (1 + t) x := by
        simpa using ((hasDerivAt_id x).mul_const (1 + t)).const_add 1
      exact hlin.rpow_const (Or.inl h1t'.ne')
    convert hd1.mul hd2 using 1
    have hp1 : (1 + x * s) ^ (-α_m - 1) = (1 + x * s) ^ (-α_m) / (1 + x * s) :=
      Real.rpow_sub_one h1s.ne' (-α_m)
    have hp2 : (1 + x * (1 + t)) ^ (-α_p - 1) =
        (1 + x * (1 + t)) ^ (-α_p) / (1 + x * (1 + t)) :=
      Real.rpow_sub_one h1t'.ne' (-α_p)
    rw [hp1, hp2]
    dsimp only [Fs]
    ring
  have hFs_cont : ContinuousOn Fs (Ici (0 : ℝ)) := fun _ hx =>
    (hasDerivAt_Fs _ hx).continuousAt.continuousWithinAt
  have hFs_int : IntegrableOn Fs (Ioi (0 : ℝ)) := by
    refine ((integrableOn_one_add_rpow (by linarith : -ν < -1)).const_mul (s ^ (-ν))).mono'
      ((hFs_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hFs_pos x hx.out.le).le]
    exact hFs_dom x hx.out.le
  have hFs_tendsto : Tendsto Fs atTop (𝓝 0) := by
    have hhi : Tendsto (fun x : ℝ => s ^ (-ν) * (1 + x) ^ (-ν)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_one_add_rpow_neg hν_pos).const_mul (s ^ (-ν))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx; exact (hFs_pos x hx).le
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx; exact hFs_dom x hx
  have hxFs_tendsto : Tendsto (fun x : ℝ => x * Fs x) atTop (𝓝 0) := by
    have hhi : Tendsto (fun x : ℝ => s ^ (-ν) * (1 + x) ^ (-(ν - 1))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_one_add_rpow_neg (by linarith : 0 < ν - 1)).const_mul (s ^ (-ν))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx; exact mul_nonneg hx (hFs_pos x hx).le
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
      have hx0 : 0 ≤ x := hx
      have h1x : 0 < 1 + x := by linarith only [hx0]
      calc x * Fs x ≤ (1 + x) * (s ^ (-ν) * (1 + x) ^ (-ν)) :=
            mul_le_mul (by linarith only) (hFs_dom x hx0) (hFs_pos x hx0).le h1x.le
        _ = s ^ (-ν) * ((1 + x) ^ (1 : ℝ) * (1 + x) ^ (-ν)) := by rw [Real.rpow_one]; ring
        _ = s ^ (-ν) * (1 + x) ^ (-(ν - 1)) := by rw [← Real.rpow_add h1x]; congr 2; ring
  -- Helper identity for log-derivatives of F, Fs, and (1+x)^{-ν}
  have hlog_deriv_Fs : ∀ x : ℝ, 0 ≤ x →
      -(α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))) =
        -ν / (1 + x) +
          ν * (q ^ 2 * x / (1 + x) ^ 3) *
            (y_fn T q / ((1 - q * (x / (1 + x))) * (1 + q * (x / (1 + x)) * y_fn T q))) := by
    intro x hx
    have h1x : 0 < 1 + x := by positivity
    have h1s : 0 < 1 + x * s := by positivity
    have h1t' : 0 < 1 + x * (1 + t) := by positivity
    have hdm : 1 - q * (x / (1 + x)) = (1 + x * s) / (1 + x) := by
      simp only [s]; field_simp [h1x.ne']; ring
    have hdp : 1 + q * (x / (1 + x)) * y_fn T q = (1 + x * (1 + t)) / (1 + x) := by
      simp only [t]; field_simp [h1x.ne']; ring
    rw [hdm, hdp]
    exact aux_log_deriv_Fs ν q (y_fn T q) x h1x.ne' h1s.ne' h1t'.ne' hqt_pos.ne'
  have hlog_deriv_F : ∀ x : ℝ, 0 ≤ x →
      -(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) =
        -ν / (1 + x) +
          ν * (q ^ 2 * x / (1 + x) ^ 3) *
            ((∑ i : Fin n, (T i - 1) ^ 2 / (1 + (q * (x / (1 + x))) * (T i - 1))) / (n : ℝ)) := by
    intro x hx
    have h1x : 0 < 1 + x := by positivity
    set lam : ℝ := q * (x / (1 + x))
    have hsum_D : ∑ i : Fin n, (T i - 1) = 0 := by simp [Finset.sum_sub_distrib, hT_sum]
    have hterm : ∀ i : Fin n,
        Q i / (1 + x * Q i) - 1 / (1 + x) - (q / (1 + x) ^ 2) * (T i - 1) =
          -(q ^ 2 * x / (1 + x) ^ 3) * ((T i - 1) ^ 2 / (1 + lam * (T i - 1))) := by
      intro i
      have hQi := hQ_pos i
      have hQi_den : 0 < 1 + x * Q i := by positivity
      have hlam_den : 1 + lam * (T i - 1) = (1 + x * Q i) / (1 + x) := by
        simp only [lam, Q, s]; field_simp [h1x.ne']; ring
      rw [hlam_den]
      exact aux_log_deriv_F_term q x (T i) h1x.ne' hQi_den.ne'
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_D, mul_zero, sub_zero] at hsum
    have hrew : ∑ i : Fin n, Q i / (1 + x * Q i) =
        (n : ℝ) * (1 / (1 + x)) -
          q ^ 2 * x / (1 + x) ^ 3 * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) := by
      linarith only [hsum]
    rw [hrew]
    set Ssum : ℝ := ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))
    simp only [ν]
    field_simp [hn_pos.ne', h1x.ne']
    ring
  -- Monotonicity of F / Fs on Ici 0
  have hratio_mono : MonotoneOn (fun x : ℝ => F_gauss Q x / Fs x) (Ici (0 : ℝ)) := by
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => F_gauss Q u / Fs u)
          ((-(1 / 2 : ℝ) * (∑ i : Fin n, Q i / (1 + x * Q i)) -
            (-(α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))))) *
            (F_gauss Q x / Fs x)) x := by
      intro x hx
      have hFs_ne : Fs x ≠ 0 := (hFs_pos x hx.out).ne'
      convert (hasDerivAt_F_gauss hQ_pos hx).div (hasDerivAt_Fs x hx) hFs_ne using 1
      set Fv : ℝ := F_gauss Q x
      set Fsv : ℝ := Fs x
      set S1 : ℝ := ∑ i : Fin n, Q i / (1 + x * Q i)
      set S2 : ℝ := α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))
      field_simp [hFs_ne]
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx_mem : x ∈ Ici (0 : ℝ) := interior_subset hx
    have hx0 : 0 ≤ x := hx_mem.out
    rw [(hd x hx_mem).deriv, hlog_deriv_F x hx0, hlog_deriv_Fs x hx0]
    set lam : ℝ := q * (x / (1 + x))
    have hlam0 : 0 ≤ lam := by positivity
    have hlam_le : lam ≤ q := by
      have h1 : x / (1 + x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc lam = q * (x / (1 + x)) := rfl
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left h1 hq0.le
        _ = q := mul_one q
    obtain ⟨_, hy_anti, hV_eq⟩ :=
      y_fn_pos_and_anti hn1 hT_nonneg hT_sum hT_nonconst hlam0 hlam_le hq1
    have hV_ge :
        y_fn T q / ((1 - lam) * (1 + lam * y_fn T q)) ≤
          (∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))) / (n : ℝ) := by
      rw [hV_eq]
      have h1ml : 0 < 1 - lam := by linarith
      have hd1 : 0 < (1 - lam) * (1 + lam * y_fn T q) := mul_pos h1ml (by nlinarith)
      have hd2 : 0 < (1 - lam) * (1 + lam * y_fn T lam) :=
        mul_pos h1ml (by nlinarith [lt_of_lt_of_le hyq_pos hy_anti])
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    have hdiff_nn : 0 ≤ (-ν / (1 + x) + ν * (q ^ 2 * x / (1 + x) ^ 3) *
        ((∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1))) / (n : ℝ))) -
        (-ν / (1 + x) + ν * (q ^ 2 * x / (1 + x) ^ 3) *
        (y_fn T q / ((1 - lam) * (1 + lam * y_fn T q)))) := by
      have hfac : 0 ≤ ν * (q ^ 2 * x / (1 + x) ^ 3) := by positivity
      nlinarith
    exact mul_nonneg hdiff_nn (div_nonneg (F_gauss_pos hQ_pos hx0).le (hFs_pos x hx0).le)
  have hFs_le_F : ∀ x : ℝ, 0 ≤ x → Fs x ≤ F_gauss Q x := by
    intro x hx
    have h1 := hratio_mono Set.self_mem_Ici hx hx
    simp only [F_gauss_zero, hFs_zero, div_one] at h1
    exact (one_le_div (hFs_pos x hx)).mp h1
  -- Monotonicity of Fs / (1 + x)^{-ν} on Ici 0
  have hFs_ratio_mono :
      MonotoneOn (fun x : ℝ => Fs x / (1 + x) ^ (-ν)) (Ici (0 : ℝ)) := by
    have hd_pow : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => (1 + u) ^ (-ν)) ((-ν / (1 + x)) * (1 + x) ^ (-ν)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.out]
      have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
      convert hlin.rpow_const (Or.inl h1x.ne') using 1
      rw [Real.rpow_sub_one h1x.ne' (-ν)]; ring
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => Fs u / (1 + u) ^ (-ν))
          ((-(α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))) - (-ν / (1 + x))) *
            (Fs x / (1 + x) ^ (-ν))) x := by
      intro x hx
      have hp_ne : (1 + x) ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos (by linarith [hx.out]) _).ne'
      convert (hasDerivAt_Fs x hx).div (hd_pow x hx) hp_ne using 1
      field_simp [hp_ne]
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx_mem : x ∈ Ici (0 : ℝ) := interior_subset hx
    have hx0 : 0 ≤ x := hx_mem.out
    rw [(hd x hx_mem).deriv, hlog_deriv_Fs x hx0]
    have h1x : 0 < 1 + x := by linarith
    have hlam_lt1 : q * (x / (1 + x)) < 1 := by
      have h1 : x / (1 + x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
      nlinarith
    have hterm_nn : 0 ≤ ν * (q ^ 2 * x / (1 + x) ^ 3) *
        (y_fn T q / ((1 - q * (x / (1 + x))) * (1 + q * (x / (1 + x)) * y_fn T q))) := by
      have hd1 : 0 < 1 - q * (x / (1 + x)) := by linarith
      have hd2 : 0 < 1 + q * (x / (1 + x)) * y_fn T q := by positivity
      positivity
    have hdiv_nn : 0 ≤ Fs x / (1 + x) ^ (-ν) :=
      div_nonneg (hFs_pos x hx0).le (Real.rpow_nonneg h1x.le _)
    have hsub : -ν / (1 + x) + ν * (q ^ 2 * x / (1 + x) ^ 3) *
        (y_fn T q / ((1 - q * (x / (1 + x))) * (1 + q * (x / (1 + x)) * y_fn T q))) -
        -ν / (1 + x) =
      ν * (q ^ 2 * x / (1 + x) ^ 3) *
        (y_fn T q / ((1 - q * (x / (1 + x))) * (1 + q * (x / (1 + x)) * y_fn T q))) := by ring
    rw [hsub]
    exact mul_nonneg hterm_nn hdiv_nn
  have hpow_le_Fs : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-ν) ≤ Fs x := by
    intro x hx
    have h1 := hFs_ratio_mono Set.self_mem_Ici hx hx
    simp only [hFs_zero, add_zero, Real.one_rpow, div_one] at h1
    exact (one_le_div (Real.rpow_pos_of_pos (by linarith) _)).mp h1
  -- Define I_*, w_-, w_+, J_0, j
  set Is : ℝ := ∫ x in Ioi (0 : ℝ), Fs x
  have hIs_pos : 0 < Is := by
    have hlow : ∫ x in Ioi (0 : ℝ), (1 + x) ^ (-ν) ≤ Is :=
      setIntegral_mono_on (integrableOn_one_add_rpow (by linarith : -ν < -1)) hFs_int
        measurableSet_Ioi fun x hx => hpow_le_Fs x hx.out.le
    rw [integral_Ioi_one_add_rpow (by linarith : -ν < -1)] at hlow
    have hpos : 0 < -1 / (-ν + 1) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
    linarith
  have hIs_le_I : Is ≤ I_gauss Q :=
    setIntegral_mono_on hFs_int (integrableOn_F_gauss hn hQ_pos) measurableSet_Ioi
      fun x hx => hFs_le_F x hx.out.le
  -- Integrability of weighted Fs integrands
  have hint_fs_frac : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun x : ℝ => (x * c / (1 + x * c)) * Fs x) (Ioi (0 : ℝ)) := by
    intro c hc
    refine hFs_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => (x * c / (1 + x * c)) * Fs x) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.mul ?_ (hFs_cont.mono Ioi_subset_Ici_self)
        refine ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
          (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun x hx =>
            (by nlinarith [hx.out] : 0 < 1 + x * c).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx.out
      have hden : 0 < 1 + x * c := by nlinarith
      have hfr0 : 0 ≤ x * c / (1 + x * c) := div_nonneg (by nlinarith) hden.le
      have hfr1 : x * c / (1 + x * c) ≤ 1 := (div_le_one hden).mpr (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hfr0 (hFs_pos x hx0.le).le)]
      nlinarith [hFs_pos x hx0.le]
  have hint_fm := hint_fs_frac s hs0
  have hint_fp := hint_fs_frac (1 + t) h1t_pos
  have hint_J0 : IntegrableOn
      (fun x : ℝ => (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn
        (fun x : ℝ => (1 / ((q + t) * s)) * ((x * s / (1 + x * s)) * Fs x) -
          (1 / ((q + t) * (1 + t))) * ((x * (1 + t) / (1 + x * (1 + t))) * Fs x)) (Ioi (0 : ℝ)) :=
      (hint_fm.const_mul _).sub (hint_fp.const_mul _)
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have h1s : 1 + x * s ≠ 0 := by nlinarith [hx.out]
    have h1t' : 1 + x * (1 + t) ≠ 0 := by nlinarith [hx.out]
    have hrew := aux_wt2_pt (f := Fs x) hq1 ht_pos hx.out
    have hdiv : (1 / (q + t)) * ((1 / (1 - q)) * (x * (1 - q) / (1 + x * (1 - q)) * Fs x) -
        (1 / (1 + t)) * (x * (1 + t) / (1 + x * (1 + t)) * Fs x)) =
        x ^ 2 / ((1 + x * (1 - q)) * (1 + x * (1 + t))) * Fs x := by
      rw [hrew, ← mul_assoc, one_div_mul_cancel hqt_pos.ne', one_mul]
    rw [← hdiv]
    simp only [s, one_div, mul_inv]; ring
  set wm : ℝ := (ν / Is) * ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x
  set wp : ℝ := (ν / Is) * ∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x
  set J0 : ℝ := (ν / Is) * ∫ x in Ioi (0 : ℝ),
    (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x
  set j : ℝ := s * (1 + t) * J0
  -- Identity 1 from (x * Fs x)': (t / (q + t)) * wm + (q / (q + t)) * wp = 1
  have hwt1 : (t / (q + t)) * wm + (q / (q + t)) * wp = 1 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => u * Fs u)
          (Fs x - α_m * ((x * s / (1 + x * s)) * Fs x) -
            α_p * ((x * (1 + t) / (1 + x * (1 + t))) * Fs x)) x := by
      intro x hx
      have hmul : HasDerivAt (fun u : ℝ => u * Fs u)
          (1 * Fs x + x * (-(α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t))) * Fs x)) x :=
        (hasDerivAt_id x).mul (hasDerivAt_Fs x hx)
      exact hmul.congr_deriv (by ring)
    have hsub1 : IntegrableOn (fun x : ℝ => Fs x - α_m * ((x * s / (1 + x * s)) * Fs x)) (Ioi (0 : ℝ)) :=
      hFs_int.sub (hint_fm.const_mul α_m)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hsub1.sub (hint_fp.const_mul α_p))
      hxFs_tendsto
    simp only [zero_mul, sub_zero] at hftc
    rw [integral_sub hsub1 (hint_fp.const_mul α_p),
      integral_sub hFs_int (hint_fm.const_mul α_m),
      integral_const_mul, integral_const_mul] at hftc
    set Im : ℝ := ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x
    set Ip : ℝ := ∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x
    have h1 : α_m * Im = Is * (t / (q + t)) * wm := by
      have hwm_def : wm = (ν / Is) * Im := rfl
      rw [hwm_def]; simp only [α_m]; field_simp [hIs_pos.ne', hqt_pos.ne', hν_pos.ne']
    have h2 : α_p * Ip = Is * (q / (q + t)) * wp := by
      have hwp_def : wp = (ν / Is) * Ip := rfl
      rw [hwp_def]; simp only [α_p]; field_simp [hIs_pos.ne', hqt_pos.ne', hν_pos.ne']
    change Is - α_m * Im - α_p * Ip = 0 at hftc
    rw [h1, h2] at hftc
    have h3 : Is * ((t / (q + t)) * wm + (q / (q + t)) * wp - 1) = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_left hIs_pos.ne'
    linarith
  -- Identity 2: wm / s - wp / (1 + t) = (q + t) * J0
  have hwt2 : wm / s - wp / (1 + t) = (q + t) * J0 := by
    have hint_diff :
        (1 / s) * (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) -
          (1 / (1 + t)) * (∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x) =
        (q + t) * ∫ x in Ioi (0 : ℝ), (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hint_fm.const_mul _) (hint_fp.const_mul _), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      exact aux_wt2_pt hq1 ht_pos hx.out
    simp only [wm, wp, J0]
    have hrew : (ν / Is) * ((1 / s) * (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) -
        (1 / (1 + t)) * (∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x)) =
        (ν / Is) * ((q + t) * ∫ x in Ioi (0 : ℝ),
          (x ^ 2 / ((1 + x * s) * (1 + x * (1 + t)))) * Fs x) :=
      congrArg ((ν / Is) * ·) hint_diff
    have hL : (ν / Is) * (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) / s -
        (ν / Is) * (∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x) / (1 + t) =
        (ν / Is) * ((1 / s) * (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) -
          (1 / (1 + t)) * (∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x)) := by
      ring
    linarith only [hrew, hL]
  -- Solve for wm and wp in terms of j
  have hwm_eq : wm = 1 - q * (1 - j) := by
    have hlin1 : t * wm + q * wp = q + t := by
      have := congrArg ((q + t) * ·) hwt1
      field_simp [hqt_pos.ne'] at this; linarith only [this]
    have hlin2 : (1 + t) * wm - s * wp = (q + t) * j := by
      have := congrArg ((s * (1 + t)) * ·) hwt2
      have hL : s * (1 + t) * (wm / s - wp / (1 + t)) = (1 + t) * wm - s * wp := by
        field_simp [hs0.ne', h1t_pos.ne']
      have hR : s * (1 + t) * ((q + t) * J0) = (q + t) * j := by simp only [j]; ring
      linarith only [this, hL, hR]
    have hsolve : (q + t) * (wm - (1 - q * (1 - j))) = 0 := by
      have hs_eq : s = 1 - q := rfl
      calc (q + t) * (wm - (1 - q * (1 - j)))
          = s * (t * wm + q * wp - (q + t)) + q * ((1 + t) * wm - s * wp - (q + t) * j) := by
              rw [hs_eq]; ring
        _ = 0 := by rw [hlin1, hlin2]; ring
    linarith only [(mul_eq_zero.mp hsolve).resolve_left hqt_pos.ne']
  have hwp_eq : wp = 1 + t * (1 - j) := by
    have hlin1 : t * wm + q * wp = q + t := by
      have := congrArg ((q + t) * ·) hwt1
      field_simp [hqt_pos.ne'] at this; linarith only [this]
    rw [hwm_eq] at hlin1
    have hsolve : q * (wp - (1 + t * (1 - j))) = 0 := by linarith only [hlin1]
    linarith only [(mul_eq_zero.mp hsolve).resolve_left hq0.ne']
  -- Bounds 0 ≤ j ≤ 1
  have hj_nn : 0 ≤ j := by
    have hJ0_nn : 0 ≤ J0 := by
      refine mul_nonneg (div_nonneg hν_pos.le hIs_pos.le) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx.out
      exact mul_nonneg (div_nonneg (sq_nonneg x)
        (mul_nonneg (by positivity) (by positivity))) (hFs_pos x hx0.le).le
    exact mul_nonneg (mul_nonneg hs0.le h1t_pos.le) hJ0_nn
  have hj_le1 : j ≤ 1 := by
    have hwm_le_wp : wm ≤ wp := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hν_pos.le hIs_pos.le)
      refine setIntegral_mono_on hint_fm hint_fp measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx.out
      refine mul_le_mul_of_nonneg_right ?_ (hFs_pos x hx0.le).le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hs1, ht_pos, hx0]
    rw [hwm_eq, hwp_eq] at hwm_le_wp
    have h1 : 0 ≤ (q + t) * (1 - j) := by linarith only [hwm_le_wp]
    have h2 : 0 ≤ 1 - j := nonneg_of_mul_nonneg_right h1 hqt_pos
    linarith only [h2]
  -- Inequality (i): 1 - q * (1 - j) ≤ n * W_gauss Q i
  have hW_lb : ∀ i : Fin n, 1 - q * (1 - j) ≤ (n : ℝ) * W_gauss Q i := by
    intro i
    rw [← hwm_eq]
    have hs_le_Qi : s ≤ Q i := by show s ≤ s + q * T i; nlinarith only [hq0, hT_nonneg i]
    have hint_sF : IntegrableOn (fun x : ℝ => (x * s / (1 + x * s)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
      refine (integrableOn_F_gauss hn hQ_pos).mono' ?_ ?_
      · have hcont : ContinuousOn (fun x : ℝ => (x * s / (1 + x * s)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
          refine ContinuousOn.mul ?_ ((continuousOn_F_gauss hQ_pos).mono Ioi_subset_Ici_self)
          refine ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
            (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun x hx =>
              (by have hx0 : 0 < x := hx.out; positivity : 0 < 1 + x * s).ne'
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx.out
        have hden : 0 < 1 + x * s := by positivity
        have hfr0 : 0 ≤ x * s / (1 + x * s) := by positivity
        have hfr1 : x * s / (1 + x * s) ≤ 1 := (div_le_one hden).mpr (by linarith only)
        have hFnn : 0 ≤ F_gauss Q x := (F_gauss_pos hQ_pos hx0.le).le
        rw [Real.norm_of_nonneg (mul_nonneg hfr0 hFnn)]
        nlinarith only [hfr1, hFnn]
    have hmon_Q :
        ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * F_gauss Q x ≤
          ∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x := by
      refine setIntegral_mono_on hint_sF (integrableOn_frac_F_gauss hn hQ_pos i) measurableSet_Ioi
        fun x hx => ?_
      have hx0 : 0 < x := hx.out
      have hQi := hQ_pos i
      refine mul_le_mul_of_nonneg_right ?_ (F_gauss_pos hQ_pos hx0.le).le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hx0, hs_le_Qi]
    have hcheb :
        (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) * I_gauss Q ≤
          Is * ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * F_gauss Q x := by
      have hf_mono : MonotoneOn (fun x : ℝ => x * s / (1 + x * s)) (Ioi (0 : ℝ)) := by
        intro x hx y hy hxy
        have hx0 : 0 < x := hx.out
        have hy0 : 0 < y := hy.out
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hs0, hxy]
      have hg_mono : MonotoneOn (fun x : ℝ => F_gauss Q x / Fs x) (Ioi (0 : ℝ)) :=
        hratio_mono.mono Ioi_subset_Ici_self
      have hgμ_eq : ∀ x ∈ Ioi (0 : ℝ), (F_gauss Q x / Fs x) * Fs x = F_gauss Q x :=
        fun x hx => div_mul_cancel₀ _ (hFs_pos x hx.out.le).ne'
      have hfgμ_eq : ∀ x ∈ Ioi (0 : ℝ),
          (x * s / (1 + x * s)) * (F_gauss Q x / Fs x) * Fs x =
            (x * s / (1 + x * s)) * F_gauss Q x := fun x hx => by
        rw [mul_assoc, hgμ_eq x hx]
      have hgμ_int : IntegrableOn (fun x : ℝ => (F_gauss Q x / Fs x) * Fs x) (Ioi (0 : ℝ)) :=
        (integrableOn_F_gauss hn hQ_pos).congr_fun (fun x hx => (hgμ_eq x hx).symm) measurableSet_Ioi
      have hfgμ_int : IntegrableOn
          (fun x : ℝ => (x * s / (1 + x * s)) * (F_gauss Q x / Fs x) * Fs x) (Ioi (0 : ℝ)) :=
        hint_sF.congr_fun (fun x hx => (hfgμ_eq x hx).symm) measurableSet_Ioi
      have hc := chebyshev_Ioi_nonneg hf_mono hg_mono (fun x hx => (hFs_pos x hx.out.le).le)
        hFs_int hint_fm hgμ_int hfgμ_int
      rw [setIntegral_congr_fun measurableSet_Ioi hgμ_eq,
        setIntegral_congr_fun measurableSet_Ioi hfgμ_eq] at hc
      exact hc
    have hdiv :
        (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) / Is ≤
          (∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) / I_gauss Q := by
      rw [div_le_div_iff₀ hIs_pos hI_pos]
      calc (∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) * I_gauss Q
          ≤ Is * ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * F_gauss Q x := hcheb
        _ ≤ Is * ∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x :=
              mul_le_mul_of_nonneg_left hmon_Q hIs_pos.le
        _ = (∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) * Is := mul_comm _ _
    have hW_eq : (n : ℝ) * W_gauss Q i =
        ν * ((∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) / I_gauss Q) := by
      unfold W_gauss; simp only [ν]; ring
    rw [hW_eq]
    calc wm = ν * ((∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x) / Is) := by
            simp only [wm]; ring
      _ ≤ ν * ((∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) / I_gauss Q) :=
            mul_le_mul_of_nonneg_left hdiv hν_pos.le
  -- Identity 3 from (Fs x)': ν - Is⁻¹ = 1 + q * t * (1 - j)
  have hIs_inv : ν - Is⁻¹ = 1 + q * t * (1 - j) := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt Fs
          (-(ν * Fs x - α_m * s * ((x * s / (1 + x * s)) * Fs x) -
            α_p * (1 + t) * ((x * (1 + t) / (1 + x * (1 + t))) * Fs x))) x := by
      intro x hx
      convert hasDerivAt_Fs x hx using 1
      have hx0 : 0 ≤ x := hx.out
      have h1s : 1 + x * s ≠ 0 := (by positivity : 0 < 1 + x * s).ne'
      have h1t' : 1 + x * (1 + t) ≠ 0 := (by positivity : 0 < 1 + x * (1 + t)).ne'
      have hrew : α_m * s / (1 + x * s) + α_p * (1 + t) / (1 + x * (1 + t)) =
          ν - α_m * s * (x * s / (1 + x * s)) - α_p * (1 + t) * (x * (1 + t) / (1 + x * (1 + t))) := by
        rw [← hα_wt]
        field_simp [h1s, h1t']; ring
      rw [hrew]; ring
    have hsub1 : IntegrableOn (fun x : ℝ => ν * Fs x - α_m * s * ((x * s / (1 + x * s)) * Fs x)) (Ioi (0 : ℝ)) :=
      (hFs_int.const_mul ν).sub (hint_fm.const_mul (α_m * s))
    have hint_rhs : IntegrableOn
        (fun x : ℝ => -(ν * Fs x - α_m * s * ((x * s / (1 + x * s)) * Fs x) -
          α_p * (1 + t) * ((x * (1 + t) / (1 + x * (1 + t))) * Fs x))) (Ioi (0 : ℝ)) :=
      (hsub1.sub (hint_fp.const_mul (α_p * (1 + t)))).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs hFs_tendsto
    rw [hFs_zero, zero_sub, integral_neg,
      integral_sub hsub1 (hint_fp.const_mul (α_p * (1 + t))),
      integral_sub (hFs_int.const_mul ν) (hint_fm.const_mul (α_m * s)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hftc
    set Im : ℝ := ∫ x in Ioi (0 : ℝ), (x * s / (1 + x * s)) * Fs x
    set Ip : ℝ := ∫ x in Ioi (0 : ℝ), (x * (1 + t) / (1 + x * (1 + t))) * Fs x
    have h1 : α_m * s * Im = Is * ((t / (q + t)) * s * wm) := by
      have hwm_def : wm = (ν / Is) * Im := rfl
      rw [hwm_def]; simp only [α_m]; field_simp [hIs_pos.ne', hqt_pos.ne', hν_pos.ne']
    have h2 : α_p * (1 + t) * Ip = Is * ((q / (q + t)) * (1 + t) * wp) := by
      have hwp_def : wp = (ν / Is) * Ip := rfl
      rw [hwp_def]; simp only [α_p]; field_simp [hIs_pos.ne', hqt_pos.ne', hν_pos.ne']
    change -(ν * Is - α_m * s * Im - α_p * (1 + t) * Ip) = -1 at hftc
    rw [h1, h2] at hftc
    have hcomb : (t / (q + t)) * s * wm + (q / (q + t)) * (1 + t) * wp = 1 + q * t * (1 - j) := by
      rw [hwm_eq, hwp_eq]
      simp only [s]
      field_simp [hqt_pos.ne']; ring
    have hfac : Is * ((t / (q + t)) * s * wm) + Is * ((q / (q + t)) * (1 + t) * wp) =
        Is * (1 + q * t * (1 - j)) := by rw [← mul_add, hcomb]
    have h3 : ν * Is - 1 = Is * (1 + q * t * (1 - j)) := by linarith
    have h4 : ν - Is⁻¹ = (ν * Is - 1) / Is := by field_simp [hIs_pos.ne']
    rw [h4, h3, mul_div_cancel_left₀ _ hIs_pos.ne']
  -- Inequalities (ii) and (iii) from I_gauss Q ≥ Is
  have hinv_le : (I_gauss Q)⁻¹ ≤ Is⁻¹ := inv_anti₀ hIs_pos hIs_le_I
  have hWT_lb : 1 + t * (1 - j) ≤ ∑ i : Fin n, W_gauss Q i * T i := by
    have hWQ_exp : ∑ i : Fin n, W_gauss Q i * Q i = s + q * ∑ i : Fin n, W_gauss Q i * T i := by
      have h1 : ∑ i : Fin n, W_gauss Q i * Q i =
          s * (∑ i : Fin n, W_gauss Q i) + q * (∑ i : Fin n, W_gauss Q i * T i) := by
        simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hW_sum, mul_one]
    have hge : 1 + q * t * (1 - j) ≤ s + q * ∑ i : Fin n, W_gauss Q i * T i := by
      rw [← hWQ_exp, hWQ_sum]
      change 1 + q * t * (1 - j) ≤ ν - (I_gauss Q)⁻¹
      linarith
    have hs_eq : s = 1 - q := rfl
    have hq_mul : q * (1 + t * (1 - j)) ≤ q * ∑ i : Fin n, W_gauss Q i * T i := by linarith
    exact le_of_mul_le_mul_left hq_mul hq0
  have hh_inv_le : (h_gauss Q)⁻¹ ≤ 1 - q * t * (1 - j) / (ν - 1) := by
    unfold h_gauss
    change ((ν - 1) * I_gauss Q)⁻¹ ≤ 1 - q * t * (1 - j) / (ν - 1)
    rw [mul_inv]
    have hstep : (ν - 1)⁻¹ * (I_gauss Q)⁻¹ ≤ (ν - 1)⁻¹ * Is⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (by linarith))
    have heq : (ν - 1)⁻¹ * Is⁻¹ = 1 - q * t * (1 - j) / (ν - 1) := by
      have hIs_inv_eq : Is⁻¹ = ν - 1 - q * t * (1 - j) := by linarith
      rw [hIs_inv_eq]
      have hν1 : ν - 1 ≠ 0 := by linarith
      field_simp [hν1]
    linarith
  -- Inequality (iv): when t ≤ q, (4 / (n + 2)) * s * (1 + t) ≤ j
  have hj_lb : t ≤ q → (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j := fun htq =>
    aux_step3_hj_lb hn rfl rfl hq0 hs0 ht_pos h1t_pos hIs_pos htq
      hFs_pos hFs_cont hFs_int hFs_ratio_mono hint_J0 rfl rfl rfl
  exact ⟨j, hj_nn, hj_le1, hW_lb, hWT_lb, hh_inv_le, hj_lb⟩

private lemma sphere_cauchy_schwarz {n : ℕ}
    {f g : Metric.sphere (0 : Euc n) 1 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ, f θ * g θ ∂(sphereMeas n)) ^ 2 ≤
      (∫ θ, (f θ) ^ 2 ∂(sphereMeas n)) * (∫ θ, (g θ) ^ 2 ∂(sphereMeas n)) := by
  set A : ℝ := ∫ θ, (f θ) ^ 2 ∂(sphereMeas n)
  set B : ℝ := ∫ θ, f θ * g θ ∂(sphereMeas n)
  set C : ℝ := ∫ θ, (g θ) ^ 2 ∂(sphereMeas n)
  have hf2 : Integrable (fun θ => (f θ) ^ 2) (sphereMeas n) := sphere_integrable (hf.pow 2)
  have hfg : Integrable (fun θ => f θ * g θ) (sphereMeas n) := sphere_integrable (hf.mul hg)
  have hg2 : Integrable (fun θ => (g θ) ^ 2) (sphereMeas n) := sphere_integrable (hg.pow 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ θ, (t * f θ - g θ) ^ 2 ∂(sphereMeas n) :=
      integral_nonneg fun θ => sq_nonneg _
    have hexp : (fun θ => (t * f θ - g θ) ^ 2) =
        fun θ => t ^ 2 * (f θ) ^ 2 - 2 * t * (f θ * g θ) + (g θ) ^ 2 := by
      ext θ; ring
    have hsub : Integrable (fun θ => t ^ 2 * (f θ) ^ 2 - 2 * t * (f θ * g θ)) (sphereMeas n) :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add hsub hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun θ => sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h1 := hquad (B / A)
    have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h1 hA_pos.le
      rwa [div_mul_cancel₀ _ hA_pos.ne'] at this
    linarith

private lemma aux_step4_cs_arith {n : ℕ} (hn : 74 ≤ n) {q y c_q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hy0 : 0 < y) (hcq0 : 0 ≤ c_q)
    (hmain : 2 * q ^ 2 * y / ((n : ℝ) + 2) ≤
      (2 * q * c_q / ((n : ℝ) - 2)) * (1 + 4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4))) :
    q * y ≤ c_q * (19 / 18 + (401 / 100) * Real.sqrt (y / (n : ℝ))) := by
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hnp2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hnp4 : (0 : ℝ) < (n : ℝ) + 4 := by linarith
  have hrt : Real.sqrt ((n : ℝ) * y) = (n : ℝ) * Real.sqrt (y / (n : ℝ)) := by
    rw [show (n : ℝ) * y = (n : ℝ) ^ 2 * (y / (n : ℝ)) by field_simp [hn_pos.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  rw [hrt] at hmain
  have hstep1 :
      q * y ≤ c_q * (((n : ℝ) + 2) / ((n : ℝ) - 2) +
        (4 * q * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4))) *
          Real.sqrt (y / (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ ((n : ℝ) + 2) / (2 * q))
    have hL : ((n : ℝ) + 2) / (2 * q) * (2 * q ^ 2 * y / ((n : ℝ) + 2)) = q * y := by
      field_simp [hq0.ne', hnp2.ne']
    have hR : ((n : ℝ) + 2) / (2 * q) *
        ((2 * q * c_q / ((n : ℝ) - 2)) *
          (1 + 4 * q * ((n : ℝ) * Real.sqrt (y / (n : ℝ))) / ((n : ℝ) + 4))) =
        c_q * (((n : ℝ) + 2) / ((n : ℝ) - 2) +
          (4 * q * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4))) *
            Real.sqrt (y / (n : ℝ))) := by
      field_simp [hq0.ne', hnm2.ne', hnp4.ne']
    linarith
  have hc1 : ((n : ℝ) + 2) / ((n : ℝ) - 2) ≤ 19 / 18 := by
    rw [div_le_div_iff₀ hnm2 (by norm_num : (0 : ℝ) < 18)]; linarith
  have hc2 : 4 * q * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4)) ≤ 401 / 100 := by
    have hq_le : 4 * q * ((n : ℝ) + 2) * (n : ℝ) ≤ 4 * ((n : ℝ) + 2) * (n : ℝ) := by
      nlinarith [mul_pos hnp2 hn_pos]
    have h1 : 4 * q * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4)) ≤
        4 * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4)) :=
      div_le_div_of_nonneg_right hq_le (mul_pos hnm2 hnp4).le
    have h2 : 4 * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4)) ≤ 401 / 100 := by
      rw [div_le_div_iff₀ (mul_pos hnm2 hnp4) (by norm_num : (0 : ℝ) < 100)]
      nlinarith
    exact le_trans h1 h2
  have hrt_nn : 0 ≤ Real.sqrt (y / (n : ℝ)) := Real.sqrt_nonneg _
  have hbr : ((n : ℝ) + 2) / ((n : ℝ) - 2) +
      (4 * q * ((n : ℝ) + 2) * (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) + 4))) * Real.sqrt (y / (n : ℝ)) ≤
      19 / 18 + (401 / 100) * Real.sqrt (y / (n : ℝ)) := by
    nlinarith
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hbr hcq0)

theorem step4_cauchy_schwarz_ratio
    {n : ℕ} (hn : 74 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i)
    (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    (hT_nonconst : 0 < ∑ i : Fin n, (T i - 1) ^ 2)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let s := 1 - q
    let Q := fun i => s + q * T i
    let y := (∑ i : Fin n, (T i - 1) ^ 2) / (n : ℝ)
    let c_q := ∑ i : Fin n, W_gauss Q i * T i - 1
    q * y ≤ c_q * (19 / 18 + (401 / 100) * Real.sqrt (y / (n : ℝ))) := by
  intro s Q y c_q
  letI : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs0 : 0 < s := by linarith
  have hQ_pos : ∀ i : Fin n, 0 < Q i := fun i => by
    show 0 < (1 - q) + q * T i
    nlinarith [hT_nonneg i]
  have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) := by
    simp only [Q, s, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hy_pos : 0 < y := div_pos hT_nonconst hn_pos
  obtain ⟨hI_pos, hh_ge1, _, hW_sum, hWQ_sum, _⟩ := gaussian_basic_props hn3 hQ_pos hQ_sum
  have hh_pos : 0 < h_gauss Q := lt_of_lt_of_le zero_lt_one hh_ge1
  -- Exact identity: 1 - (h_gauss Q)⁻¹ = 2 * q * c_q / (n - 2)
  have h1_sub_hinv : 1 - (h_gauss Q)⁻¹ = 2 * q * c_q / ((n : ℝ) - 2) := by
    have hWQ_exp : ∑ i : Fin n, W_gauss Q i * Q i = 1 + q * c_q := by
      have h1 : ∑ i : Fin n, W_gauss Q i * Q i =
          s * (∑ i : Fin n, W_gauss Q i) + q * (∑ i : Fin n, W_gauss Q i * T i) := by
        simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hW_sum]
      simp only [s, c_q]; ring
    have hIinv : (I_gauss Q)⁻¹ = (n : ℝ) / 2 - 1 - q * c_q := by linarith
    have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn2 : (n : ℝ) / 2 - 1 ≠ 0 := by linarith
    unfold h_gauss
    rw [mul_inv, hIinv]
    field_simp [hn2, hnm2]; ring
  -- Sphere functions Y, f, g
  let S : ℝ := sphereVol n
  have hS_pos : 0 < S := sphereVol_pos n
  let Y : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, Q i * (θ.1 i) ^ 2
  have hY_cont : Continuous Y :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hY_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < Y θ := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ Q Finset.univ_nonempty
    have hge : Q i0 ≤ Y θ := by
      calc Q i0 = ∑ i : Fin n, Q i0 * (θ.1 i) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin n, Q i * (θ.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (sq_nonneg _)
    linarith [hQ_pos i0]
  let d : Fin n → ℝ := fun i => q * (T i - 1)
  have hd_sum : ∑ i : Fin n, d i = 0 := by
    simp only [d, ← Finset.mul_sum, Finset.sum_sub_distrib, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self, mul_zero]
  have hYm1 : ∀ θ : Metric.sphere (0 : Euc n) 1, Y θ - 1 = ∑ i : Fin n, d i * (θ.1 i) ^ 2 := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    calc Y θ - 1 = (∑ i : Fin n, Q i * (θ.1 i) ^ 2) - ∑ i : Fin n, 1 * (θ.1 i) ^ 2 := by
            simp only [Y, one_mul, hsum1]
      _ = ∑ i : Fin n, (Q i - 1) * (θ.1 i) ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, d i * (θ.1 i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by simp only [d, Q, s]; ring
  -- Evaluate the 4 sphere moments of Y
  have hint_Y : ∫ θ, Y θ ∂(sphereMeas n) = S := by
    have hmat : Y = fun θ => matQuad (Matrix.diagonal Q) θ.1 := by
      ext θ
      unfold matQuad
      simp only [Y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diagonal_apply, sq]; ring
    rw [hmat, sphere_integral_matQuad]
    have htr : Matrix.trace (Matrix.diagonal Q) = (n : ℝ) := by
      simp [Matrix.trace, hQ_sum]
    rw [htr]
    change S / (n : ℝ) * (n : ℝ) = S
    exact div_mul_cancel₀ S hn_pos.ne'
  have hint_Yinv : ∫ θ, (Y θ)⁻¹ ∂(sphereMeas n) = S * h_gauss Q :=
    sphere_inv_quad_eq_h_gauss hn3 hQ_pos
  have hint_Ym1_sq :
      ∫ θ, (Y θ - 1) ^ 2 ∂(sphereMeas n) = S * (2 * q ^ 2 * y / ((n : ℝ) + 2)) := by
    have heq : (fun θ => (Y θ - 1) ^ 2) = fun θ => (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 2 :=
      funext fun θ => by rw [hYm1 θ]
    rw [heq, sphere_centered_quad_sq hd_sum]
    have hdsq : ∑ i : Fin n, (d i) ^ 2 = q ^ 2 * ((n : ℝ) * y) := by
      have hny : (n : ℝ) * y = ∑ i : Fin n, (T i - 1) ^ 2 := by
        simp only [y]; exact mul_div_cancel₀ _ hn_pos.ne'
      rw [hny, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [d]; ring
    rw [hdsq]
    change S * (2 * (q ^ 2 * ((n : ℝ) * y))) / ((n : ℝ) * ((n : ℝ) + 2)) =
      S * (2 * q ^ 2 * y / ((n : ℝ) + 2))
    field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 2 ≠ 0)]
  have hint_Ym1_cube :
      ∫ θ, (Y θ - 1) ^ 3 ∂(sphereMeas n) =
        S * (8 * q ^ 3 * (∑ i : Fin n, (T i - 1) ^ 3) /
          ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4))) := by
    have heq : (fun θ => (Y θ - 1) ^ 3) = fun θ => (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 3 :=
      funext fun θ => by rw [hYm1 θ]
    rw [heq, sphere_centered_quad_cube hd_sum]
    have hdcube : ∑ i : Fin n, (d i) ^ 3 = q ^ 3 * ∑ i : Fin n, (T i - 1) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [d]; ring
    rw [hdcube]
    change S * (8 * (q ^ 3 * ∑ i : Fin n, (T i - 1) ^ 3)) /
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) =
      S * (8 * q ^ 3 * (∑ i : Fin n, (T i - 1) ^ 3) /
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)))
    ring
  -- Cauchy-Schwarz on f = (Y - h⁻¹) / √Y, g = √Y * (Y - 1)
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (Y θ - (h_gauss Q)⁻¹) / Real.sqrt (Y θ)
  let g : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => Real.sqrt (Y θ) * (Y θ - 1)
  have hf_cont : Continuous f :=
    (hY_cont.sub continuous_const).div hY_cont.sqrt (fun θ => (Real.sqrt_pos.mpr (hY_pos θ)).ne')
  have hg_cont : Continuous g := hY_cont.sqrt.mul (hY_cont.sub continuous_const)
  have hcs := sphere_cauchy_schwarz hf_cont hg_cont
  have hint_fg : ∫ θ, f θ * g θ ∂(sphereMeas n) = ∫ θ, (Y θ - 1) ^ 2 ∂(sphereMeas n) := by
    have heq : (fun θ => f θ * g θ) =
        fun θ => (Y θ - 1) ^ 2 + (1 - (h_gauss Q)⁻¹) * (Y θ - 1) := by
      ext θ
      have hsq : Real.sqrt (Y θ) ≠ 0 := (Real.sqrt_pos.mpr (hY_pos θ)).ne'
      simp only [f, g]; field_simp [hsq]; ring
    have hi_sq : Integrable (fun θ => (Y θ - 1) ^ 2) (sphereMeas n) :=
      sphere_integrable ((hY_cont.sub continuous_const).pow 2)
    have hi_lin : Integrable (fun θ => (1 - (h_gauss Q)⁻¹) * (Y θ - 1)) (sphereMeas n) :=
      sphere_integrable (continuous_const.mul (hY_cont.sub continuous_const))
    rw [heq, integral_add hi_sq hi_lin, integral_const_mul,
      integral_sub (sphere_integrable hY_cont) (sphere_integrable continuous_const),
      hint_Y]
    change (∫ θ, (Y θ - 1) ^ 2 ∂(sphereMeas n)) + (1 - (h_gauss Q)⁻¹) * (S - S) = _
    ring
  have hint_f2 : ∫ θ, (f θ) ^ 2 ∂(sphereMeas n) = S * (1 - (h_gauss Q)⁻¹) := by
    have heq : (fun θ => (f θ) ^ 2) =
        fun θ => Y θ - 2 * (h_gauss Q)⁻¹ + (h_gauss Q)⁻¹ ^ 2 * (Y θ)⁻¹ := by
      ext θ
      have hYp : 0 < Y θ := hY_pos θ
      simp only [f, div_pow, Real.sq_sqrt hYp.le]
      field_simp [hYp.ne']; ring
    have hsub : Integrable (fun θ => Y θ - 2 * (h_gauss Q)⁻¹) (sphereMeas n) :=
      (sphere_integrable hY_cont).sub (sphere_integrable continuous_const)
    have hi_inv : Integrable (fun θ => (h_gauss Q)⁻¹ ^ 2 * (Y θ)⁻¹) (sphereMeas n) :=
      sphere_integrable (continuous_const.mul (hY_cont.inv₀ fun θ => (hY_pos θ).ne'))
    rw [heq, integral_add hsub hi_inv,
      integral_sub (sphere_integrable hY_cont) (sphere_integrable continuous_const),
      integral_const_mul ((h_gauss Q)⁻¹ ^ 2), hint_Y, hint_Yinv]
    have hconst : ∫ _ : Metric.sphere (0 : Euc n) 1, 2 * (h_gauss Q)⁻¹ ∂(sphereMeas n) =
        2 * (h_gauss Q)⁻¹ * S := by
      have h1 := integral_const_mul (2 * (h_gauss Q)⁻¹)
        (fun _ : Metric.sphere (0 : Euc n) 1 => (1 : ℝ)) (μ := sphereMeas n)
      simpa [S, sphereVol] using h1
    rw [hconst]
    field_simp [hh_pos.ne']
    ring
  have hint_g2 :
      ∫ θ, (g θ) ^ 2 ∂(sphereMeas n) =
        (∫ θ, (Y θ - 1) ^ 2 ∂(sphereMeas n)) + ∫ θ, (Y θ - 1) ^ 3 ∂(sphereMeas n) := by
    have heq : (fun θ => (g θ) ^ 2) = fun θ => (Y θ - 1) ^ 2 + (Y θ - 1) ^ 3 := by
      ext θ
      simp only [g, mul_pow, Real.sq_sqrt (hY_pos θ).le]
      ring
    have hi_sq : Integrable (fun θ => (Y θ - 1) ^ 2) (sphereMeas n) :=
      sphere_integrable ((hY_cont.sub continuous_const).pow 2)
    have hi_cu : Integrable (fun θ => (Y θ - 1) ^ 3) (sphereMeas n) :=
      sphere_integrable ((hY_cont.sub continuous_const).pow 3)
    rw [heq, integral_add hi_sq hi_cu]
  -- Bound ∑ (T_i - 1)^3 ≤ √(n * y) * (n * y)
  have hcube_ub : ∑ i : Fin n, (T i - 1) ^ 3 ≤ Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y) := by
    have hny : (n : ℝ) * y = ∑ i : Fin n, (T i - 1) ^ 2 := by
      simp only [y]; exact mul_div_cancel₀ _ hn_pos.ne'
    calc ∑ i : Fin n, (T i - 1) ^ 3
        ≤ ∑ i : Fin n, Real.sqrt ((n : ℝ) * y) * (T i - 1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsq_le : (T i - 1) ^ 2 ≤ (n : ℝ) * y := by
            rw [hny]
            exact Finset.single_le_sum (f := fun j => (T j - 1) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have hlin : T i - 1 ≤ Real.sqrt ((n : ℝ) * y) := by
            calc T i - 1 ≤ |T i - 1| := le_abs_self _
              _ = Real.sqrt ((T i - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((n : ℝ) * y) := Real.sqrt_le_sqrt hsq_le
          have h3 : (T i - 1) ^ 3 = (T i - 1) * (T i - 1) ^ 2 := by ring
          rw [h3]
          exact mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
      _ = Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y) := by rw [← Finset.mul_sum, hny]
  -- Nonnegativity of c_q from 0 ≤ ∫ f^2 = S * (2 q c_q / (n - 2))
  have hnm2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hcq_nn : 0 ≤ c_q := by
    have hnn : 0 ≤ S * (1 - (h_gauss Q)⁻¹) := by
      rw [← hint_f2]; exact integral_nonneg fun θ => sq_nonneg _
    rw [h1_sub_hinv] at hnn
    have hpos : 0 < S * (2 * q / ((n : ℝ) - 2)) := by positivity
    have hrew : S * (2 * q * c_q / ((n : ℝ) - 2)) = (S * (2 * q / ((n : ℝ) - 2))) * c_q := by ring
    rw [hrew] at hnn
    exact nonneg_of_mul_nonneg_right hnn hpos
  -- Combine Cauchy-Schwarz with the moment identities and divide by S^2 * E2 > 0
  rw [hint_fg, hint_f2, hint_g2, hint_Ym1_sq, hint_Ym1_cube, h1_sub_hinv] at hcs
  set E2 : ℝ := 2 * q ^ 2 * y / ((n : ℝ) + 2)
  have hE2_pos : 0 < E2 := by positivity
  have hE3_le :
      8 * q ^ 3 * (∑ i : Fin n, (T i - 1) ^ 3) / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) ≤
        E2 * (4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4)) := by
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4) := by positivity
    have h1 : 8 * q ^ 3 * (∑ i : Fin n, (T i - 1) ^ 3) / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) ≤
        8 * q ^ 3 * (Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y)) /
          ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube_ub (by positivity)) hden_pos.le
    have heq : 8 * q ^ 3 * (Real.sqrt ((n : ℝ) * y) * ((n : ℝ) * y)) /
          ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) =
        E2 * (4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4)) := by
      simp only [E2]; field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 2 ≠ 0), (by linarith : (n : ℝ) + 4 ≠ 0)]; ring
    linarith
  have hmain_mul :
      (S ^ 2 * E2) * E2 ≤
        (S ^ 2 * E2) *
          ((2 * q * c_q / ((n : ℝ) - 2)) * (1 + 4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4))) := by
    have hcoeff_nn : 0 ≤ S * (2 * q * c_q / ((n : ℝ) - 2)) := by positivity
    have hsum_le :
        S * E2 + S * (8 * q ^ 3 * (∑ i : Fin n, (T i - 1) ^ 3) /
          ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4))) ≤
        S * (E2 * (1 + 4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4))) := by
      have := mul_le_mul_of_nonneg_left hE3_le hS_pos.le
      linarith
    have hstep := le_trans hcs (mul_le_mul_of_nonneg_left hsum_le hcoeff_nn)
    linarith
  have hmain :
      E2 ≤ (2 * q * c_q / ((n : ℝ) - 2)) * (1 + 4 * q * Real.sqrt ((n : ℝ) * y) / ((n : ℝ) + 4)) :=
    le_of_mul_le_mul_left hmain_mul (by positivity)
  exact aux_step4_cs_arith hn hq0 hq1 hy_pos hcq_nn hmain

private lemma aux_c0_bound {n : ℕ} (hn : 74 ≤ n)
    {T : Fin n → ℝ} {q α μ c0 y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {i j : Fin n} (hTij : T i < T j)
    (hα_eq : α = q * ((T i - 1 + (T j - 1)) / 2))
    (hμ_eq : μ = 2 / ((n : ℝ) / 2 + 2))
    (hc0_eq : c0 = 1 + α * μ)
    (hy_eq : y = (∑ k : Fin n, (T k - 1) ^ 2) / (n : ℝ)) :
    c0 ≤ 1 + Real.sqrt (8 * y / (n : ℝ)) := by
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hij_ne : i ≠ j := fun h => absurd (congrArg T h) (ne_of_lt hTij)
  have hsum2 : (T i - 1) ^ 2 + (T j - 1) ^ 2 ≤ (n : ℝ) * y := by
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hny : (n : ℝ) * y = ∑ k : Fin n, (T k - 1) ^ 2 := by
      rw [hy_eq]; exact mul_div_cancel₀ _ hn_ne
    rw [hny]
    have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun k _ _ => sq_nonneg (T k - 1))
    rwa [Finset.sum_pair hij_ne] at hle
  have hμ0 : 0 ≤ μ := by rw [hμ_eq]; positivity
  by_cases hα_nonpos : α ≤ 0
  · have hrt : 0 ≤ Real.sqrt (8 * y / (n : ℝ)) := Real.sqrt_nonneg _
    have hprod_np : α * μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_nonpos hμ0
    linarith
  · push_neg at hα_nonpos
    have hα_sq : α ^ 2 ≤ (n : ℝ) * y / 2 := by
      have h1 : ((T i - 1 + (T j - 1)) / 2) ^ 2 ≤ ((T i - 1) ^ 2 + (T j - 1) ^ 2) / 2 := by
        nlinarith [sq_nonneg (T i - 1 - (T j - 1))]
      have h2 : q ^ 2 ≤ 1 := by nlinarith
      rw [hα_eq, mul_pow]
      nlinarith [sq_nonneg ((T i - 1 + (T j - 1)) / 2)]
    have hαμ_sq : (α * μ) ^ 2 ≤ 8 * y / (n : ℝ) := by
      have hμ_le : μ ≤ 4 / (n : ℝ) := by
        rw [hμ_eq, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hy_nn : 0 ≤ y := by
        rw [hy_eq]; exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by linarith)
      have h1 : (α * μ) ^ 2 ≤ ((n : ℝ) * y / 2) * (4 / (n : ℝ)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul hα_sq (pow_le_pow_left₀ hμ0 hμ_le 2) (sq_nonneg μ) (by positivity)
      have h2 : ((n : ℝ) * y / 2) * (4 / (n : ℝ)) ^ 2 = 8 * y / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn_ne]; ring
      linarith
    have hαμ_nn : 0 ≤ α * μ := mul_nonneg hα_nonpos.le hμ0
    have hαμ_le : α * μ ≤ Real.sqrt (8 * y / (n : ℝ)) := by
      rw [← Real.sqrt_sq hαμ_nn]
      exact Real.sqrt_le_sqrt hαμ_sq
    linarith

private lemma aux_diff_quot_finish {n : ℕ} (hn : 74 ≤ n)
    {q dT ν cq c0 r I : ℝ}
    (hq0 : 0 < q) (hdT : 0 < dT) (hν_eq : ν = (n : ℝ) / 2)
    (hIinv : 0 < ν - 1 - q * cq) (hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1 + r)
    (hr_nn : 0 ≤ r) (hint_lb : c0⁻¹ ^ 2 / (ν * (ν + 1)) ≤ I) :
    q * (2 * (ν - 1 - q * cq) / ((n : ℝ) + 2)) * (1 + r)⁻¹ ^ 2 * dT ≤
      q * dT * (ν * (ν - 1 - q * cq)) * I := by
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hν_pos : 0 < ν := by linarith
  have hinv_le : (1 + r)⁻¹ ^ 2 ≤ c0⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hc0_pos hc0_le) 2
  have hcoeff_nn : 0 ≤ q * dT * (ν * (ν - 1 - q * cq)) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hint_lb hcoeff_nn
  have halg :
      q * dT * (ν * (ν - 1 - q * cq)) * (c0⁻¹ ^ 2 / (ν * (ν + 1))) =
        q * (2 * (ν - 1 - q * cq) / ((n : ℝ) + 2)) * c0⁻¹ ^ 2 * dT := by
    have hν1 : ν + 1 = ((n : ℝ) + 2) / 2 := by linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    rw [hν1]
    field_simp [hν_pos.ne', hn2]
  have hstep2 :
      q * (2 * (ν - 1 - q * cq) / ((n : ℝ) + 2)) * (1 + r)⁻¹ ^ 2 * dT ≤
        q * dT * (ν * (ν - 1 - q * cq)) * (c0⁻¹ ^ 2 / (ν * (ν + 1))) := by
    rw [halg]
    have hpos_fac : 0 ≤ q * (2 * (ν - 1 - q * cq) / ((n : ℝ) + 2)) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hpos_fac) hdT.le
  exact le_trans hstep2 hstep

private lemma aux_diff_quot_int_lb {ν Qi Qj c0 : ℝ} {F : ℝ → ℝ}
    (hν_gt1 : 1 < ν) (hQi : 0 < Qi) (hQj : 0 < Qj)
    (hc0_eq : c0 = 1 + ((Qi + Qj) / 2 - 1) * (2 / (ν + 2)))
    (hF_ge : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-ν) ≤ F x)
    (hint_lhs : IntegrableOn (fun x : ℝ => (x / ((1 + x * Qi) * (1 + x * Qj))) * F x) (Ioi (0 : ℝ))) :
    0 < c0 ∧
      c0⁻¹ ^ 2 / (ν * (ν + 1)) ≤
        ∫ x in Ioi (0 : ℝ), (x / ((1 + x * Qi) * (1 + x * Qj))) * F x := by
  have hν_pos : 0 < ν := by linarith
  set bQ : ℝ := (Qi + Qj) / 2
  have hbQ_pos : 0 < bQ := by simp only [bQ]; linarith
  set α : ℝ := bQ - 1
  set μ : ℝ := 2 / (ν + 2)
  have hc0_def : c0 = 1 + α * μ := hc0_eq
  have hc0_pos : 0 < c0 := by
    have hμ0 : 0 < μ := by simp only [μ]; positivity
    have hμ1 : μ < 1 := by simp only [μ]; rw [div_lt_one (by linarith)]; linarith
    rw [hc0_def]
    simp only [α]
    nlinarith [hbQ_pos]
  have ha1 : -(ν + 1) < -1 := by linarith
  have ha2 : -(ν + 2) < -1 := by linarith
  have ha3 : -(ν + 3) < -1 := by linarith
  have hi1 := integrableOn_one_add_rpow ha1
  have hi2 := integrableOn_one_add_rpow ha2
  have hi3 := integrableOn_one_add_rpow ha3
  let g1 : ℝ → ℝ := fun x => (1 + x) ^ (-(ν + 1)) - (1 + x) ^ (-(ν + 2))
  let g2 : ℝ → ℝ := fun x =>
    (1 + x) ^ (-(ν + 1)) - 2 * (1 + x) ^ (-(ν + 2)) + (1 + x) ^ (-(ν + 3))
  let g : ℝ → ℝ := fun x => (c0⁻¹ ^ 2 + 2 * α * μ * c0⁻¹ ^ 3) * g1 x - (2 * α * c0⁻¹ ^ 3) * g2 x
  have hg1_int : IntegrableOn g1 (Ioi (0 : ℝ)) := hi1.sub hi2
  have hg2_int : IntegrableOn g2 (Ioi (0 : ℝ)) := (hi1.sub (hi2.const_mul 2)).add hi3
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (hg1_int.const_mul _).sub (hg2_int.const_mul _)
  have hg_le : ∀ x ∈ Ioi (0 : ℝ),
      g x ≤ (x / ((1 + x * Qi) * (1 + x * Qj))) * F x := by
    intro x hx
    have hx0 : 0 < x := hx.out
    have h1x : 0 < 1 + x := by linarith
    have hg1_eq : g1 x = (x / (1 + x) ^ 2) * (1 + x) ^ (-ν) := by
      simp only [g1]
      have h1 : (1 + x) ^ (-(ν + 1)) = (1 + x)⁻¹ * (1 + x) ^ (-ν) := by
        rw [show -(ν + 1) = (-1 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg_one]
      have h2 : (1 + x) ^ (-(ν + 2)) = ((1 + x) ^ 2)⁻¹ * (1 + x) ^ (-ν) := by
        rw [show -(ν + 2) = (-2 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg h1x.le,
          show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, h2]
      field_simp [h1x.ne']; ring
    have hg2_eq : g2 x = (x / (1 + x)) * ((x / (1 + x) ^ 2) * (1 + x) ^ (-ν)) := by
      simp only [g2]
      have h1 : (1 + x) ^ (-(ν + 1)) = (1 + x)⁻¹ * (1 + x) ^ (-ν) := by
        rw [show -(ν + 1) = (-1 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg_one]
      have h2 : (1 + x) ^ (-(ν + 2)) = ((1 + x) ^ 2)⁻¹ * (1 + x) ^ (-ν) := by
        rw [show -(ν + 2) = (-2 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg h1x.le,
          show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h3 : (1 + x) ^ (-(ν + 3)) = ((1 + x) ^ 3)⁻¹ * (1 + x) ^ (-ν) := by
        rw [show -(ν + 3) = (-3 : ℝ) + (-ν) by ring, Real.rpow_add h1x, Real.rpow_neg h1x.le,
          show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, h2, h3]
      field_simp [h1x.ne']; ring
    set u : ℝ := x / (1 + x)
    set a : ℝ := 1 + α * u
    have ha_eq : a = (1 + x * bQ) / (1 + x) := by
      simp only [a, α, u]; field_simp [h1x.ne']; ring
    have ha_pos : 0 < a := by rw [ha_eq]; exact div_pos (by nlinarith) h1x
    have htan : c0⁻¹ ^ 2 - 2 * (a - c0) * c0⁻¹ ^ 3 ≤ a⁻¹ ^ 2 := by
      have hdiff : a⁻¹ ^ 2 - (c0⁻¹ ^ 2 - 2 * (a - c0) * c0⁻¹ ^ 3) =
          (c0 - a) ^ 2 * (c0 + 2 * a) / (a ^ 2 * c0 ^ 3) := by
        field_simp [ha_pos.ne', hc0_pos.ne']; ring
      have hnn : 0 ≤ (c0 - a) ^ 2 * (c0 + 2 * a) / (a ^ 2 * c0 ^ 3) := by positivity
      linarith
    have hg_eq : g x = (c0⁻¹ ^ 2 - 2 * (a - c0) * c0⁻¹ ^ 3) * ((x / (1 + x) ^ 2) * (1 + x) ^ (-ν)) := by
      simp only [g, hg1_eq, hg2_eq, a, u]
      rw [hc0_def]
      ring
    have hfac_nn : 0 ≤ (x / (1 + x) ^ 2) * (1 + x) ^ (-ν) := by positivity
    have hstep1 : g x ≤ a⁻¹ ^ 2 * ((x / (1 + x) ^ 2) * (1 + x) ^ (-ν)) := by
      rw [hg_eq]
      exact mul_le_mul_of_nonneg_right htan hfac_nn
    have hrew_a : a⁻¹ ^ 2 * ((x / (1 + x) ^ 2) * (1 + x) ^ (-ν)) =
        (x / (1 + x * bQ) ^ 2) * (1 + x) ^ (-ν) := by
      rw [ha_eq]
      have hden : 1 + x * bQ ≠ 0 := by nlinarith
      field_simp [h1x.ne', hden]
    have hamgm : (1 + x * Qi) * (1 + x * Qj) ≤ (1 + x * bQ) ^ 2 := by
      have h1 : (1 + x * bQ) ^ 2 - (1 + x * Qi) * (1 + x * Qj) =
          (x * (Qj - Qi) / 2) ^ 2 := by simp only [bQ]; ring
      linarith [h1, sq_nonneg (x * (Qj - Qi) / 2)]
    have hstep2 : (x / (1 + x * bQ) ^ 2) * (1 + x) ^ (-ν) ≤
        (x / ((1 + x * Qi) * (1 + x * Qj))) * F x := by
      have hd1 : 0 < (1 + x * Qi) * (1 + x * Qj) :=
        mul_pos (by nlinarith) (by nlinarith)
      have hdiv : x / (1 + x * bQ) ^ 2 ≤ x / ((1 + x * Qi) * (1 + x * Qj)) :=
        div_le_div_of_nonneg_left hx0.le hd1 hamgm
      exact mul_le_mul hdiv (hF_ge x hx0.le) (Real.rpow_nonneg h1x.le _) (div_nonneg hx0.le hd1.le)
    exact le_trans (hstep1.trans_eq hrew_a) hstep2
  have hint_g1 : ∫ x in Ioi (0 : ℝ), g1 x = 1 / (ν * (ν + 1)) := hint_g1_aux hν_pos
  have hint_g2 : ∫ x in Ioi (0 : ℝ), g2 x = 2 / (ν * (ν + 1) * (ν + 2)) := hint_g2_aux hν_pos
  have hint_g : ∫ x in Ioi (0 : ℝ), g x = c0⁻¹ ^ 2 / (ν * (ν + 1)) := by
    simp only [g]
    rw [integral_sub (hg1_int.const_mul _) (hg2_int.const_mul _),
      integral_const_mul, integral_const_mul, hint_g1, hint_g2]
    have hν1 : ν + 1 ≠ 0 := by linarith
    have hν2 : ν + 2 ≠ 0 := by linarith
    have hcancel : μ * (1 / (ν * (ν + 1))) = 2 / (ν * (ν + 1) * (ν + 2)) := by
      simp only [μ]
      field_simp [hν_pos.ne', hν1, hν2]
    calc (c0⁻¹ ^ 2 + 2 * α * μ * c0⁻¹ ^ 3) * (1 / (ν * (ν + 1))) -
            2 * α * c0⁻¹ ^ 3 * (2 / (ν * (ν + 1) * (ν + 2)))
        = c0⁻¹ ^ 2 / (ν * (ν + 1)) +
            2 * α * c0⁻¹ ^ 3 * (μ * (1 / (ν * (ν + 1))) - 2 / (ν * (ν + 1) * (ν + 2))) := by
            ring
      _ = c0⁻¹ ^ 2 / (ν * (ν + 1)) := by rw [hcancel]; ring
  refine ⟨hc0_pos, ?_⟩
  rw [← hint_g]
  exact setIntegral_mono_on hg_int hint_lhs measurableSet_Ioi hg_le

theorem step4_diff_quotient_lb
    {n : ℕ} (hn : 74 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i)
    (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let s := 1 - q
    let Q := fun i => s + q * T i
    let y := (∑ i : Fin n, (T i - 1) ^ 2) / (n : ℝ)
    let c_q := ∑ i : Fin n, W_gauss Q i * T i - 1
    let ν := (n : ℝ) / 2
    ∀ i j : Fin n, T i < T j →
      q * (2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2)) *
          (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ ^ 2 * (T j - T i) ≤
        (n : ℝ) * (W_gauss Q j - W_gauss Q i) := by
  intro s Q y c_q ν i j hTij
  have hn3 : 3 ≤ n := by omega
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : 0 < s := by linarith
  have hQ_pos : ∀ k : Fin n, 0 < Q k := fun k => by
    show 0 < (1 - q) + q * T k
    nlinarith [hT_nonneg k]
  have hQ_sum : ∑ k : Fin n, Q k = (n : ℝ) := by
    simp only [Q, s, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨hI_pos, _, _, hW_sum, hWQ_sum, _⟩ := gaussian_basic_props hn3 hQ_pos hQ_sum
  -- Exact identity: ν - 1 - q * c_q = (I_gauss Q)⁻¹
  have hI_inv : ν - 1 - q * c_q = (I_gauss Q)⁻¹ := by
    have hWQ_exp : ∑ k : Fin n, W_gauss Q k * Q k = 1 + q * c_q := by
      have h1 : ∑ k : Fin n, W_gauss Q k * Q k =
          s * (∑ k : Fin n, W_gauss Q k) + q * (∑ k : Fin n, W_gauss Q k * T k) := by
        simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hW_sum]
      simp only [s, c_q]; ring
    dsimp only [ν]
    linarith [hWQ_sum]
  have hν_pos : 0 < ν := by simp only [ν]; linarith
  have hIinv_pos : 0 < ν - 1 - q * c_q := by rw [hI_inv]; exact inv_pos.mpr hI_pos
  -- Difference of W_gauss Q j - W_gauss Q i as an integral
  set bQ : ℝ := (Q i + Q j) / 2
  have hbQ_pos : 0 < bQ := by dsimp only [bQ]; linarith [hQ_pos i, hQ_pos j]
  have hdiff_int :
      (n : ℝ) * (W_gauss Q j - W_gauss Q i) =
        q * (T j - T i) * (ν * (ν - 1 - q * c_q)) *
          ∫ x in Ioi (0 : ℝ), (x / ((1 + x * Q i) * (1 + x * Q j))) * F_gauss Q x := by
    rw [hI_inv]
    unfold W_gauss
    have hint_diff :
        (∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x) -
          (∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) =
          (Q j - Q i) *
            ∫ x in Ioi (0 : ℝ), (x / ((1 + x * Q i) * (1 + x * Q j))) * F_gauss Q x := by
      rw [← integral_sub (integrableOn_frac_F_gauss hn3 hQ_pos j)
        (integrableOn_frac_F_gauss hn3 hQ_pos i), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hdi : 1 + x * Q i ≠ 0 := by nlinarith [hx.out, hQ_pos i]
      have hdj : 1 + x * Q j ≠ 0 := by nlinarith [hx.out, hQ_pos j]
      field_simp [hdi, hdj]; ring
    have hQdiff : Q j - Q i = q * (T j - T i) := by simp only [Q, s]; ring
    calc (n : ℝ) * ((1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x) /
            I_gauss Q -
          (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) /
            I_gauss Q)
        = ν * (I_gauss Q)⁻¹ *
            ((∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x) -
              (∫ x in Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x)) := by
            simp only [ν]; ring
      _ = q * (T j - T i) * (ν * (I_gauss Q)⁻¹) *
            ∫ x in Ioi (0 : ℝ), (x / ((1 + x * Q i) * (1 + x * Q j))) * F_gauss Q x := by
            rw [hint_diff, hQdiff]; ring
  -- Lower bound integrand via aux_diff_quot_int_lb
  set α : ℝ := bQ - 1
  set μ : ℝ := 2 / (ν + 2)
  set c0 : ℝ := 1 + α * μ
  have hint_lhs :
      IntegrableOn (fun x : ℝ => (x / ((1 + x * Q i) * (1 + x * Q j))) * F_gauss Q x)
        (Ioi (0 : ℝ)) := by
    have hQdiff_ne : Q j - Q i ≠ 0 := by simp only [Q, s]; nlinarith
    have h1 : IntegrableOn
        (fun x : ℝ => (Q j - Q i)⁻¹ *
          ((x * Q j / (1 + x * Q j)) * F_gauss Q x - (x * Q i / (1 + x * Q i)) * F_gauss Q x))
        (Ioi (0 : ℝ)) :=
      ((integrableOn_frac_F_gauss hn3 hQ_pos j).sub
        (integrableOn_frac_F_gauss hn3 hQ_pos i)).const_mul (Q j - Q i)⁻¹
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hdi : 1 + x * Q i ≠ 0 := by nlinarith [hx.out, hQ_pos i]
    have hdj : 1 + x * Q j ≠ 0 := by nlinarith [hx.out, hQ_pos j]
    have hprod : (1 + x * Q i) * (1 + x * Q j) ≠ 0 := mul_ne_zero hdi hdj
    apply mul_left_cancel₀ hQdiff_ne
    apply mul_left_cancel₀ hprod
    field_simp [hdi, hdj, hQdiff_ne, hprod]
    ring
  have hF_ge : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-ν) ≤ F_gauss Q x := by
    intro x hx
    rw [show -ν = -(n : ℝ) / 2 by dsimp only [ν]; ring]
    exact F_gauss_ge_one_add_rpow hQ_pos hQ_sum hx
  obtain ⟨hc0_pos, hint_lb⟩ := aux_diff_quot_int_lb (by simp only [ν]; linarith : 1 < ν)
    (hQ_pos i) (hQ_pos j) rfl hF_ge hint_lhs
  -- Bound c0 ≤ 1 + √(8 y / n)
  have hα_eq : α = q * ((T i - 1 + (T j - 1)) / 2) := by simp only [α, bQ, Q, s]; ring
  have hc0_le : c0 ≤ 1 + Real.sqrt (8 * y / (n : ℝ)) :=
    aux_c0_bound hn hq0 hq1 hTij hα_eq rfl rfl rfl
  have hfin := aux_diff_quot_finish (n := n) hn (q := q) (dT := T j - T i) (ν := ν) (cq := c_q)
    (c0 := c0) (r := Real.sqrt (8 * y / (n : ℝ)))
    (I := ∫ x in Ioi (0 : ℝ), (x / ((1 + x * Q i) * (1 + x * Q j))) * F_gauss Q x)
    hq0 (sub_pos.mpr hTij) rfl hIinv_pos hc0_pos hc0_le (Real.sqrt_nonneg _) hint_lb
  rw [hdiff_int]
  exact hfin

end MSS251.Thresh74

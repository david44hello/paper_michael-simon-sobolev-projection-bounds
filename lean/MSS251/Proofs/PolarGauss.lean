/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Thresh74Gauss
public import MSS251.Proofs.EllipsoidCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# MSS251.Proofs.PolarGauss

Unified polar-Gamma and product-Gaussian bridge connecting sphere integrals to
`h_gauss`, `W_gauss`, and centered spherical moments `E[(Y - 1)^2]`, `E[(Y - 1)^3]`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory Topology ENNReal
open MeasureTheory Set Filter MSS251.EllipsoidCore

namespace MSS251.Thresh74

noncomputable def sphereVol (n : ℕ) : ℝ :=
  ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)

lemma sphereVol_pos (n : ℕ) [NeZero n] : 0 < sphereVol n :=
  integral_pos_of_integrable_nonneg_nonzero (x := unitSpherePt n)
    continuous_const (sphere_integrable continuous_const)
    (fun _ => zero_le_one) one_ne_zero

/-! ### 1. Polar-Gamma master identity -/

private lemma integrable_volumeIoiPow_of_integrableOn {k : ℕ} {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hint : IntegrableOn (fun x : ℝ => x ^ k * g x) (Ioi (0 : ℝ))) :
    Integrable (fun r : Ioi (0 : ℝ) => g r.1) (Measure.volumeIoiPow k) := by
  refine ⟨(hg_meas.comp measurable_subtype_coe).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, Measure.volumeIoiPow]
  change (∫⁻ a : Ioi (0 : ℝ), ‖(g ∘ Subtype.val) a‖ₑ ∂(Measure.comap Subtype.val volume).withDensity
      (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ k))) < ⊤
  rw [lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ k))
    ((hg_meas.comp measurable_subtype_coe).enorm)]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [MeasureTheory.lintegral_subtype_comap measurableSet_Ioi
    (fun x : ℝ => ENNReal.ofReal (x ^ k) * ‖g x‖ₑ)]
  have heq :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ k) * ‖g x‖ₑ =
        ∫⁻ x in Ioi (0 : ℝ), ‖x ^ k * g x‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 ≤ x ^ k := pow_nonneg (le_of_lt hx) k
    rw [enorm_mul, Real.enorm_eq_ofReal hx0]
  rw [heq]
  exact hint.2

noncomputable def unitDir {n : ℕ} {v : Euc n} (hv : v ≠ 0) :
    Metric.sphere (0 : Euc n) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']⟩

private lemma unitDir_smul {n : ℕ} (θ : Metric.sphere (0 : Euc n) 1) {r : ℝ} (hr : 0 < r)
    (h : r • θ.1 ≠ 0) : unitDir h = θ := by
  ext1
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm : ‖r • θ.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  simp only [unitDir, hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

set_option maxHeartbeats 600000 in
lemma polar_gamma_integral {n : ℕ} [NeZero n] {k : ℝ} (hk : 0 < (n : ℝ) + k)
    {f g : Metric.sphere (0 : Euc n) 1 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg_pos : ∀ θ, 0 < g θ) :
    let Φ : Euc n → ℝ := fun v =>
      if hv : v = 0 then 0
      else ‖v‖ ^ k * Real.exp (-(1 / 2 : ℝ) * g (unitDir hv) * ‖v‖ ^ 2) * f (unitDir hv)
    Integrable Φ volume ∧
    ∫ v : Euc n, Φ v =
      (2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2)) *
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (g θ) ^ (-(((n : ℝ) + k) / 2)) * f θ ∂(sphereMeas n) := by
  intro Φ
  have hn1 : 1 ≤ n := NeZero.pos n
  have hmp := (MeasureTheory.volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  let F : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => Φ (p.2.1 • p.1.1)
  have hF_eval : ∀ p : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ),
      F p = (p.2.1 ^ k * Real.exp (-(g p.1 / 2) * p.2.1 ^ 2)) * f p.1 := by
    rintro ⟨θ, r⟩
    have hr : 0 < r.1 := r.2
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hne : r.1 • θ.1 ≠ 0 := smul_ne_zero hr.ne' (sphere_val_ne_zero θ)
    have hnorm : ‖r.1 • θ.1‖ = r.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
    simp only [F, Φ, dif_neg hne, hnorm, unitDir_smul θ hr hne]
    congr 1; congr 1; congr 1; ring
  have hF_comp :
      (fun x : ({0}ᶜ : Set (Euc n)) => Φ x.1) = F ∘ homeomorphUnitSphereProd (Euc n) := by
    ext x
    change Φ x.1 = Φ (((homeomorphUnitSphereProd (Euc n)).symm
      (homeomorphUnitSphereProd (Euc n) x)).1)
    rw [Homeomorph.symm_apply_apply]
  -- Uniform lower bound on g and upper bound on |f| on the compact sphere
  have hne_sph : (Set.univ : Set (Metric.sphere (0 : Euc n) 1)).Nonempty :=
    ⟨unitSpherePt n, trivial⟩
  obtain ⟨θmin, _, hθmin⟩ := isCompact_univ.exists_isMinOn hne_sph hg.continuousOn
  obtain ⟨θmax, _, hθmax⟩ := isCompact_univ.exists_isMaxOn hne_sph hf.abs.continuousOn
  let m : ℝ := g θmin
  let M : ℝ := |f θmax|
  have hm_pos : 0 < m := hg_pos θmin
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hm_le : ∀ θ, m ≤ g θ := fun θ => hθmin trivial
  have hM_ge : ∀ θ, |f θ| ≤ M := fun θ => hθmax trivial
  -- Radial majorant integrable on volumeIoiPow (n - 1)
  have hrad_int_Ioi :
      IntegrableOn (fun y : ℝ => y ^ (n - 1) * (y ^ k * Real.exp (-(m / 2) * y ^ 2)))
        (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ ((n : ℝ) - 1 + k) * Real.exp (-(m / 2) * y ^ 2))
        (Ioi (0 : ℝ)) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by linarith)
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    rw [← mul_assoc, ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0,
      Nat.cast_sub hn1, Nat.cast_one]
  have hrad_meas : Measurable (fun y : ℝ => y ^ k * Real.exp (-(m / 2) * y ^ 2)) := by
    fun_prop
  have hrad_int :
      Integrable (fun r : Ioi (0 : ℝ) => r.1 ^ k * Real.exp (-(m / 2) * r.1 ^ 2))
        (Measure.volumeIoiPow (n - 1)) :=
    integrable_volumeIoiPow_of_integrableOn hrad_meas hrad_int_Ioi
  have hdom_int :
      Integrable (fun p : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ) =>
          M * (p.2.1 ^ k * Real.exp (-(m / 2) * p.2.1 ^ 2)))
        ((sphereMeas n).prod (Measure.volumeIoiPow (n - 1))) :=
    (sphere_integrable (continuous_const : Continuous fun _ : Metric.sphere (0 : Euc n) 1 => M)).mul_prod
      hrad_int
  have hF_cont : Continuous F := by
    have heq : F = fun p => (p.2.1 ^ k * Real.exp (-(g p.1 / 2) * p.2.1 ^ 2)) * f p.1 :=
      funext hF_eval
    rw [heq]
    refine Continuous.mul (Continuous.mul ?_ ?_) (hf.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_snd).rpow continuous_const
        (fun p => Or.inl p.2.2.ne')
    · exact Real.continuous_exp.comp (((hg.comp continuous_fst).div_const 2).neg.mul
        ((continuous_subtype_val.comp continuous_snd).pow 2))
  have hF_int :
      Integrable F ((sphereMeas n).prod (Measure.volumeIoiPow (n - 1))) := by
    refine hdom_int.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun ⟨θ, r⟩ => ?_)
    rw [hF_eval, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg r.2.le k), abs_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-(g θ / 2) * r.1 ^ 2) ≤ Real.exp (-(m / 2) * r.1 ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := hm_le θ
      nlinarith [sq_nonneg r.1]
    have h1 : r.1 ^ k * Real.exp (-(g θ / 2) * r.1 ^ 2) ≤
        r.1 ^ k * Real.exp (-(m / 2) * r.1 ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg r.2.le k)
    have h2 : (r.1 ^ k * Real.exp (-(g θ / 2) * r.1 ^ 2)) * |f θ| ≤
        (r.1 ^ k * Real.exp (-(m / 2) * r.1 ^ 2)) * M :=
      mul_le_mul h1 (hM_ge θ) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg r.2.le k) (Real.exp_pos _).le)
    linarith
  -- Transfer integrability back to volume on Euc n
  have hΦ_int : Integrable Φ volume := by
    have hF_int' : Integrable F
        ((sphereMeas n).prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
      rwa [finrank_euclideanSpace_fin]
    have hcomp := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hF_int'
    rw [← hF_comp] at hcomp
    have hon : IntegrableOn Φ ({0}ᶜ : Set (Euc n)) volume :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Euc n)).compl).mpr hcomp
    rwa [IntegrableOn, MeasureTheory.restrict_compl_singleton] at hon
  -- Evaluate the integral via polar coordinates + Gamma integral
  have hpolar :
      ∫ v : Euc n, Φ v =
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (∫ r : Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1)) ∂(sphereMeas n) := by
    calc ∫ v : Euc n, Φ v
        = ∫ x : ({0}ᶜ : Set (Euc n)), Φ x.1 ∂(volume.comap Subtype.val) := by
            rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton (0 : Euc n)).compl Φ,
              MeasureTheory.restrict_compl_singleton]
      _ = ∫ p, F p ∂((sphereMeas n).prod
            (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
            rw [hF_comp]
            exact hmp.integral_comp (Homeomorph.measurableEmbedding _) F
      _ = ∫ θ : Metric.sphere (0 : Euc n) 1,
            (∫ r : Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1)) ∂(sphereMeas n) := by
            rw [finrank_euclideanSpace_fin]
            exact integral_prod F hF_int
  have hinner : ∀ θ : Metric.sphere (0 : Euc n) 1,
      ∫ r : Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1) =
        (2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2)) *
          ((g θ) ^ (-(((n : ℝ) + k) / 2)) * f θ) := by
    intro θ
    have hF_eq_θ : (fun r : Ioi (0 : ℝ) => F (θ, r)) =
        fun r => (r.1 ^ k * Real.exp (-(g θ / 2) * r.1 ^ 2)) * f θ :=
      funext fun r => hF_eval (θ, r)
    rw [hF_eq_θ, integral_volumeIoiPow_eq (fun y => (y ^ k * Real.exp (-(g θ / 2) * y ^ 2)) * f θ)]
    have hcongr :
        ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * ((y ^ k * Real.exp (-(g θ / 2) * y ^ 2)) * f θ) =
          (∫ y in Ioi (0 : ℝ), y ^ ((n : ℝ) - 1 + k) * Real.exp (-(g θ / 2) * y ^ (2 : ℝ))) * f θ := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := hy
      have hsq : y ^ (2 : ℝ) = y ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsq, ← mul_assoc, ← mul_assoc, ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [hcongr]
    have hgam := integral_rpow_mul_exp_neg_mul_rpow two_pos
      (by linarith : (-1 : ℝ) < (n : ℝ) - 1 + k) (by have := hg_pos θ; positivity : 0 < g θ / 2)
    rw [hgam]
    have hexp1 : ((n : ℝ) - 1 + k + 1) / 2 = ((n : ℝ) + k) / 2 := by ring
    have hexp2 : -((n : ℝ) - 1 + k + 1) / 2 = -(((n : ℝ) + k) / 2) := by ring
    rw [hexp1, hexp2]
    have hpow_div : (g θ / 2) ^ (-(((n : ℝ) + k) / 2)) * (1 / 2 : ℝ) =
        2 ^ (((n : ℝ) + k) / 2 - 1) * (g θ) ^ (-(((n : ℝ) + k) / 2)) := by
      have hg0 : 0 < g θ := hg_pos θ
      rw [Real.div_rpow hg0.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      have h2m1 : (2 : ℝ) ^ (((n : ℝ) + k) / 2 - 1) = (2 : ℝ) ^ (((n : ℝ) + k) / 2) * (1 / 2) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv, one_div]
      rw [h2m1]
      ring
    calc (g θ / 2) ^ (-(((n : ℝ) + k) / 2)) * (1 / 2) * Real.Gamma (((n : ℝ) + k) / 2) * f θ
        = ((g θ / 2) ^ (-(((n : ℝ) + k) / 2)) * (1 / 2)) * Real.Gamma (((n : ℝ) + k) / 2) * f θ := by
            ring
      _ = (2 ^ (((n : ℝ) + k) / 2 - 1) * (g θ) ^ (-(((n : ℝ) + k) / 2))) *
            Real.Gamma (((n : ℝ) + k) / 2) * f θ := by rw [hpow_div]
      _ = (2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2)) *
            ((g θ) ^ (-(((n : ℝ) + k) / 2)) * f θ) := by ring
  refine ⟨hΦ_int, ?_⟩
  rw [hpolar]
  simp_rw [hinner]
  rw [integral_const_mul]

/-! ### 2. 1D and Product-Gaussian integrals on `Euc n` -/

lemma integral_gauss_1d {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) = Real.sqrt (2 * Real.pi / c) := by
  have h := integral_gaussian (c / 2)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      fun t : ℝ => Real.exp (-(c / 2) * t ^ 2) := by
    ext t; ring_nf
  rw [heq, h]
  congr 1
  field_simp [hc.ne']

lemma integral_even_pow_gauss_1d {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) =
      (c / 2) ^ (-((m : ℝ) + 1 / 2)) * Real.Gamma ((m : ℝ) + 1 / 2) := by
  have h1 : Integrable (fun t : ℝ => t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < c / 2)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * m)) : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Real.rpow_natCast]; ring_nf
  have hsplit :
      ∫ t : ℝ, t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) =
        (∫ t in Iio (0 : ℝ), t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) +
          ∫ t in Ici (0 : ℝ), t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) := by
    rw [← setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici h1.integrableOn h1.integrableOn,
      Iio_union_Ici, setIntegral_univ]
  have hneg :
      ∫ t in Iio (0 : ℝ), t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) =
        ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ => t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) (Ioi (0 : ℝ))
    simp only [Function.comp_def, neg_preimage, neg_Ioi, neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ => ?_
    have hev : (-t) ^ (2 * m) = t ^ (2 * m) := by
      rw [pow_mul, pow_mul, neg_sq]
    rw [hev, neg_sq]
  rw [hsplit, hneg, integral_Ici_eq_integral_Ioi, ← two_mul]
  have hcongr :
      ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 * m : ℕ) : ℝ) * Real.exp (-(c / 2) * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * m)) : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))
    (by positivity : 0 < c / 2)]
  have hexp : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hexp' : -(((2 * m : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) + 1 / 2) := by push_cast; ring
  rw [hexp, hexp']
  ring

lemma integral_sq_gauss_1d {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 2 : ℝ) * c * t ^ 2) =
      c⁻¹ * Real.sqrt (2 * Real.pi / c) := by
  have h := integral_even_pow_gauss_1d (m := 1) hc
  simp only [mul_one, Nat.cast_one] at h
  rw [h, show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hc2 : 0 < c / 2 := by positivity
  have hpow : (c / 2) ^ (-((1 / 2 : ℝ) + 1)) = (c / 2)⁻¹ * Real.sqrt (2 / c) := by
    rw [neg_add, Real.rpow_add hc2, Real.rpow_neg_one, Real.rpow_neg hc2.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div, mul_comm]
  rw [hpow, show 2 * Real.pi / c = Real.pi * (2 / c) by ring, Real.sqrt_mul Real.pi_pos.le]
  field_simp [hc.ne']

lemma integral_pow4_gauss_std :
    ∫ t : ℝ, t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = 3 * Real.sqrt (2 * Real.pi) := by
  have h := integral_even_pow_gauss_1d (m := 2) zero_lt_one
  simp only [mul_one, Nat.cast_ofNat] at h
  have hpow : ((1 : ℝ) / 2) ^ (-((2 : ℝ) + 1 / 2)) = 4 * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      neg_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← one_div, ← Real.sqrt_eq_rpow]
  have hgam : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [h, hpow, hgam, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma integral_pow6_gauss_std :
    ∫ t : ℝ, t ^ 6 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = 15 * Real.sqrt (2 * Real.pi) := by
  have h := integral_even_pow_gauss_1d (m := 3) zero_lt_one
  simp only [mul_one, Nat.cast_ofNat] at h
  have hpow : ((1 : ℝ) / 2) ^ (-((3 : ℝ) + 1 / 2)) = 8 * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      neg_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, ← one_div, ← Real.sqrt_eq_rpow]
  have hgam : Real.Gamma ((3 : ℝ) + 1 / 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) + 1 / 2 = (5 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [h, hpow, hgam, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma integral_euc_prod_eq {n : ℕ} (f : Fin n → ℝ → ℝ) :
    ∫ v : Euc n, (∏ i : Fin n, f i (v i)) = ∏ i : Fin n, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  exact MeasureTheory.integral_fintype_prod_eq_prod f

lemma integral_gauss_euc {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ v : Euc n, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) =
      ∏ i : Fin n, Real.sqrt (2 * Real.pi / a i) := by
  have heq : (fun v : Euc n => Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
      fun v => ∏ i : Fin n, Real.exp (-(1 / 2 : ℝ) * a i * (v i) ^ 2) := by
    ext v
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by ring_nf
  rw [heq, integral_euc_prod_eq (fun i t => Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2))]
  refine Finset.prod_congr rfl fun i _ => integral_gauss_1d (ha i)

lemma integral_coord_sq_gauss_euc {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (j : Fin n) :
    ∫ v : Euc n, (v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) =
      (a j)⁻¹ * ∏ i : Fin n, Real.sqrt (2 * Real.pi / a i) := by
  classical
  let f : Fin n → ℝ → ℝ := fun i t =>
    (if i = j then t ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2)
  have heq :
      (fun v : Euc n => (v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
        fun v => ∏ i : Fin n, f i (v i) := by
    ext v
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by ring_nf
  rw [heq, integral_euc_prod_eq f]
  have hfactor : ∀ i : Fin n,
      ∫ t : ℝ, f i t = (if i = j then (a j)⁻¹ else 1) * Real.sqrt (2 * Real.pi / a i) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [f, ite_true]
      exact integral_sq_gauss_1d (ha i)
    · simp only [f, hij, ite_false, one_mul]
      exact integral_gauss_1d (ha i)
  simp_rw [hfactor]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

lemma gaussNorm_eq_sphereVol (n : ℕ) [NeZero n] :
    (Real.sqrt (2 * Real.pi)) ^ n =
      (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) * sphereVol n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 := (polar_gamma_integral (n := n) (k := 0) (by linarith)
    (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
    continuous_const continuous_const (fun _ => zero_lt_one)).2
  have h2 := integral_gauss_euc (n := n) (a := fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  simp only [div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have hcongr :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (0 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 1 * ‖v‖ ^ 2) * 1) =
        ∫ v : Euc n, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, 1 * (v i) ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
    have hv' : v ≠ 0 := hv
    rw [dif_neg hv', Real.rpow_zero, one_mul, mul_one, mul_one]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← h2, ← hcongr, h1]
  simp only [add_zero, Real.one_rpow, one_mul, sphereVol]

/-! ### 3. Centered 2nd and 3rd spherical moments for `∑ d_i θ_i²` (`∑ d_i = 0`) -/

private def gaussXVal : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 8

private lemma integral_X_gauss_std (k : ℕ) (hk : k ≤ 3) :
    ∫ t : ℝ, (t ^ 2 - 1) ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
      gaussXVal k * Real.sqrt (2 * Real.pi) := by
  have hint : ∀ m : ℕ, Integrable (fun t : ℝ => t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    intro m
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * m)) : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Real.rpow_natCast]
  have h0 := integral_gauss_1d zero_lt_one
  have h2 := integral_sq_gauss_1d zero_lt_one
  have h4 := integral_pow4_gauss_std
  have h6 := integral_pow6_gauss_std
  simp only [mul_one, div_one, one_mul] at h0 h2
  have i0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa using hint 0
  have i2 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa using hint 1
  have i4 : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa using hint 2
  have i6 : Integrable (fun t : ℝ => t ^ 6 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa using hint 3
  interval_cases k
  · simpa [gaussXVal] using h0
  · have heq : (fun t : ℝ => (t ^ 2 - 1) ^ 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        fun t => t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) - Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; ring
    rw [heq, integral_sub i2 i0, h2, h0]; simp [gaussXVal]
  · have heq : (fun t : ℝ => (t ^ 2 - 1) ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        fun t => (t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
          2 * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) + Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; ring
    have i42 : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
        2 * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) := i4.sub (i2.const_mul 2)
    rw [heq, integral_add i42 i0, integral_sub i4 (i2.const_mul 2),
      integral_const_mul, h4, h2, h0]; simp [gaussXVal]; ring
  · have heq : (fun t : ℝ => (t ^ 2 - 1) ^ 3 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        fun t => ((t ^ 6 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
          3 * (t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) +
          3 * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) - Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; ring
    have i64 : Integrable (fun t : ℝ => t ^ 6 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
        3 * (t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) := i6.sub (i4.const_mul 3)
    have i642 : Integrable (fun t : ℝ => (t ^ 6 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
        3 * (t ^ 4 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) +
        3 * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) := i64.add (i2.const_mul 3)
    rw [heq, integral_sub i642 i0, integral_add i64 (i2.const_mul 3),
      integral_sub i6 (i4.const_mul 3), integral_const_mul, integral_const_mul,
      h6, h4, h2, h0]; simp [gaussXVal]; ring

private lemma integrable_poly_gauss_euc {n : ℕ} (p : Fin n → ℕ) :
    Integrable (fun v : Euc n =>
      (∏ i : Fin n, ((v i) ^ 2 - 1) ^ p i) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
  have heq :
      (fun v : Euc n => (∏ i : Fin n, ((v i) ^ 2 - 1) ^ p i) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        fun v => ∏ i : Fin n, (((v i) ^ 2 - 1) ^ p i * Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2)) := by
    ext v
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [heq]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have h1d : ∀ i : Fin n,
      Integrable (fun t : ℝ => (t ^ 2 - 1) ^ p i * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    intro i
    have hpoly : ∀ m : ℕ, Integrable (fun t : ℝ => t ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
      intro m
      have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * m)) : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))
      refine h.congr (ae_of_all _ fun t => ?_)
      dsimp only
      rw [Real.rpow_natCast]
    -- Dominate |(t^2 - 1)^m| ≤ (t^2 + 1)^m ≤ 2^m * (t^(2m) + 1)
    have hdom : Integrable (fun t : ℝ =>
        (2 : ℝ) ^ p i * (t ^ (2 * p i) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) +
          Real.exp (-(1 / 2 : ℝ) * t ^ 2))) :=
      ((hpoly (p i)).add (by simpa using hpoly 0)).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le]
    have habs : |t ^ 2 - 1| ≤ 2 * max (t ^ 2) 1 := by
      rw [abs_le]
      constructor <;> linarith [le_max_left (t ^ 2) 1, le_max_right (t ^ 2) 1, sq_nonneg t]
    have hpow_le : |t ^ 2 - 1| ^ p i ≤ (2 : ℝ) ^ p i * (t ^ (2 * p i) + 1) := by
      calc |t ^ 2 - 1| ^ p i
          ≤ (2 * max (t ^ 2) 1) ^ p i := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = (2 : ℝ) ^ p i * (max (t ^ 2) 1) ^ p i := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ p i * (t ^ (2 * p i) + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total (t ^ 2) 1 with hle | hle
            · rw [max_eq_right hle, one_pow]
              linarith [pow_nonneg (sq_nonneg t) (p i), show t ^ (2 * p i) = (t ^ 2) ^ p i by rw [pow_mul]]
            · rw [max_eq_left hle, ← pow_mul]
              linarith
    have := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-(1 / 2 : ℝ) * t ^ 2)).le
    linarith
  exact Integrable.fintype_prod (f := fun i t => (t ^ 2 - 1) ^ p i * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) h1d

private lemma integral_X_pair_euc {n : ℕ} (i j : Fin n) :
    ∫ v : Euc n, ((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) =
      (if i = j then 2 else 0) * (Real.sqrt (2 * Real.pi)) ^ n := by
  classical
  let deg : Fin n → ℕ := fun r => (if r = i then 1 else 0) + (if r = j then 1 else 0)
  have heq :
      (fun v : Euc n => ((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        fun v => ∏ r : Fin n, (((v r) ^ 2 - 1) ^ deg r * Real.exp (-(1 / 2 : ℝ) * (v r) ^ 2)) := by
    ext v
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    congr 1
    simp only [deg, pow_add, Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin n, ∏ r : Fin n, ((v r) ^ 2 - 1) ^ (if r = a then 1 else 0) = (v a) ^ 2 - 1 := by
      intro a
      rw [Finset.prod_eq_single a]
      · simp
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h1 i, h1 j]
  rw [heq, integral_euc_prod_eq (fun r t => (t ^ 2 - 1) ^ deg r * Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
  have hdeg_le : ∀ r, deg r ≤ 3 := fun r => by dsimp only [deg]; split_ifs <;> omega
  simp_rw [fun r => integral_X_gauss_std (deg r) (hdeg_le r)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.prod_eq_single i]
    · have hdi : deg i = 2 := by simp [deg]
      rw [hdi]; rfl
    · intro r _ hri
      have hdr : deg r = 0 := by simp [deg, hri]
      rw [hdr]; rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hdi : deg i = 1 := by simp [deg, hij]
    rw [hdi]; rfl

private lemma integral_X_triple_euc {n : ℕ} (i j k : Fin n) :
    ∫ v : Euc n,
      ((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * ((v k) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) =
      (if i = j ∧ j = k then 8 else 0) * (Real.sqrt (2 * Real.pi)) ^ n := by
  classical
  let deg : Fin n → ℕ := fun r =>
    (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)
  have heq :
      (fun v : Euc n =>
          ((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * ((v k) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        fun v => ∏ r : Fin n, (((v r) ^ 2 - 1) ^ deg r * Real.exp (-(1 / 2 : ℝ) * (v r) ^ 2)) := by
    ext v
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    congr 1
    simp only [deg, pow_add, Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin n, ∏ r : Fin n, ((v r) ^ 2 - 1) ^ (if r = a then 1 else 0) = (v a) ^ 2 - 1 := by
      intro a
      rw [Finset.prod_eq_single a]
      · simp
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h1 i, h1 j, h1 k]
  rw [heq, integral_euc_prod_eq (fun r t => (t ^ 2 - 1) ^ deg r * Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
  have hdeg_le : ∀ r, deg r ≤ 3 := fun r => by dsimp only [deg]; split_ifs <;> omega
  simp_rw [fun r => integral_X_gauss_std (deg r) (hdeg_le r)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases hijk : i = j ∧ j = k
  · rcases hijk with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩, Finset.prod_eq_single i]
    · have hdi : deg i = 3 := by simp [deg]
      rw [hdi]; rfl
    · intro r _ hri
      have hdr : deg r = 0 := by simp [deg, hri]
      rw [hdr]; rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hijk]
    -- At least one of i, j, k has deg = 1
    by_cases hij : i = j
    · subst hij
      have hik : i ≠ k := fun h => hijk ⟨rfl, h⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have hdk : deg k = 1 := by simp [deg, hik.symm]
      rw [hdk]; rfl
    · by_cases hik : i = k
      · subst hik
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hdj : deg j = 1 := by simp [deg, Ne.symm hij]
        rw [hdj]; rfl
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hdi : deg i = 1 := by simp [deg, hij, hik]
        rw [hdi]; rfl

lemma sphere_centered_quad_sq {n : ℕ} [NeZero n] {d : Fin n → ℝ} (hd : ∑ i : Fin n, d i = 0) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 2 ∂(sphereMeas n) =
      sphereVol n * (2 * ∑ i : Fin n, (d i) ^ 2) / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 2
  have hf_cont : Continuous f := by
    refine (continuous_finset_sum Finset.univ fun i _ => ?_).pow 2
    exact continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hpol := (polar_gamma_integral (n := n) (k := 4) (by linarith) hf_cont continuous_const
    (fun _ => zero_lt_one)).2
  simp only [Real.one_rpow, one_mul] at hpol
  have hLHS_congr :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 1 * ‖v‖ ^ 2) * f (unitDir hv)) =
        ∫ v : Euc n, (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
    have hv' : v ≠ 0 := hv
    rw [dif_neg hv', mul_one]
    have hsum_shift : ∑ i : Fin n, d i * ((v i) ^ 2 - 1) = ∑ i : Fin n, d i * (v i) ^ 2 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hd, sub_zero]
    rw [hsum_shift]
    have hdir : ∑ i : Fin n, d i * ((unitDir hv').1 i) ^ 2 =
        (‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, d i * (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [unitDir, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      ring
    simp only [f, hdir, mul_pow, ← pow_mul]
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv'
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hnv]
  -- Evaluate Gaussian side by expanding the double sum
  have hgauss_eval :
      ∫ v : Euc n, (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) =
        (2 * ∑ i : Fin n, (d i) ^ 2) * (Real.sqrt (2 * Real.pi)) ^ n := by
    have hexp :
        (fun v : Euc n => (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
          fun v => ∑ i : Fin n, ∑ j : Fin n,
            (d i * d j) * (((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
      ext v
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun v : Euc n =>
          (d i * d j) * (((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2))) := by
      classical
      intro i j
      let p : Fin n → ℕ := fun r => (if r = i then 1 else 0) + (if r = j then 1 else 0)
      refine ((integrable_poly_gauss_euc p).const_mul (d i * d j)).congr (ae_of_all _ fun v => ?_)
      congr 1
      simp only [p, pow_add, Finset.prod_mul_distrib]
      have h1 : ∀ a : Fin n, ∏ r : Fin n, ((v r) ^ 2 - 1) ^ (if r = a then 1 else 0) = (v a) ^ 2 - 1 := by
        intro a
        rw [Finset.prod_eq_single a]
        · simp
        · intro r _ hra; simp [hra]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1 i, h1 j]
    rw [hexp, integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
    simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ => hint_ij i j),
      integral_const_mul, integral_X_pair_euc]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hLHS_congr, hgauss_eval, gaussNorm_eq_sphereVol n] at hpol
  have hgam_rel :
      2 ^ (((n : ℝ) + 4) / 2 - 1) * Real.Gamma (((n : ℝ) + 4) / 2) =
        ((n : ℝ) * ((n : ℝ) + 2)) * (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [show ((n : ℝ) + 4) / 2 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
      show ((n : ℝ) / 2 + 1) + 1 - 1 = ((n : ℝ) / 2 - 1) + 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    ring
  rw [hgam_rel] at hpol
  have hC_pos : 0 < 2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hmul :
      ((n : ℝ) * ((n : ℝ) + 2)) * ∫ θ : Metric.sphere (0 : Euc n) 1, f θ ∂(sphereMeas n) =
        (2 * ∑ i : Fin n, (d i) ^ 2) * sphereVol n := by
    have h1 : (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        (((n : ℝ) * ((n : ℝ) + 2)) * ∫ θ : Metric.sphere (0 : Euc n) 1, f θ ∂(sphereMeas n)) =
        (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        ((2 * ∑ i : Fin n, (d i) ^ 2) * sphereVol n) := by
      linarith
    exact mul_left_cancel₀ hC_pos.ne' h1
  have hden : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hden (by linarith)

lemma sphere_centered_quad_cube {n : ℕ} [NeZero n] {d : Fin n → ℝ} (hd : ∑ i : Fin n, d i = 0) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 3 ∂(sphereMeas n) =
      sphereVol n * (8 * ∑ i : Fin n, (d i) ^ 3) / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (∑ i : Fin n, d i * (θ.1 i) ^ 2) ^ 3
  have hf_cont : Continuous f := by
    refine (continuous_finset_sum Finset.univ fun i _ => ?_).pow 3
    exact continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hpol := (polar_gamma_integral (n := n) (k := 6) (by linarith) hf_cont continuous_const
    (fun _ => zero_lt_one)).2
  simp only [Real.one_rpow, one_mul] at hpol
  have hLHS_congr :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (6 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 1 * ‖v‖ ^ 2) * f (unitDir hv)) =
        ∫ v : Euc n, (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 3 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
    have hv' : v ≠ 0 := hv
    rw [dif_neg hv', mul_one]
    have hsum_shift : ∑ i : Fin n, d i * ((v i) ^ 2 - 1) = ∑ i : Fin n, d i * (v i) ^ 2 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hd, sub_zero]
    rw [hsum_shift]
    have hdir : ∑ i : Fin n, d i * ((unitDir hv').1 i) ^ 2 =
        (‖v‖ ^ 2)⁻¹ * ∑ i : Fin n, d i * (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [unitDir, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      ring
    simp only [f, hdir, mul_pow, ← pow_mul]
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv'
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hnv]
  have hgauss_eval :
      ∫ v : Euc n, (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 3 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) =
        (8 * ∑ i : Fin n, (d i) ^ 3) * (Real.sqrt (2 * Real.pi)) ^ n := by
    have hexp :
        (fun v : Euc n => (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 3 * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
          fun v => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (d i * d j * d k) *
              (((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * ((v k) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
      ext v
      have hcube : (∑ i : Fin n, d i * ((v i) ^ 2 - 1)) ^ 3 =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (d i * ((v i) ^ 2 - 1)) * (d j * ((v j) ^ 2 - 1)) * (d k * ((v k) ^ 2 - 1)) := by
        let u : Fin n → ℝ := fun i => d i * ((v i) ^ 2 - 1)
        calc (∑ i : Fin n, u i) ^ 3
            = (∑ i : Fin n, u i) * ((∑ j : Fin n, u j) * (∑ k : Fin n, u k)) := by ring
          _ = ∑ i : Fin n, u i * ((∑ j : Fin n, u j) * (∑ k : Fin n, u k)) := Finset.sum_mul _ _ _
          _ = ∑ i : Fin n, ∑ j : Fin n, u i * (u j * ∑ k : Fin n, u k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, u i * u j * u k := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcube, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hint_ijk : ∀ i j k : Fin n,
        Integrable (fun v : Euc n =>
          (d i * d j * d k) *
            (((v i) ^ 2 - 1) * ((v j) ^ 2 - 1) * ((v k) ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2))) := by
      classical
      intro i j k
      let p : Fin n → ℕ := fun r =>
        (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)
      refine ((integrable_poly_gauss_euc p).const_mul (d i * d j * d k)).congr (ae_of_all _ fun v => ?_)
      congr 1
      simp only [p, pow_add, Finset.prod_mul_distrib]
      have h1 : ∀ a : Fin n, ∏ r : Fin n, ((v r) ^ 2 - 1) ^ (if r = a then 1 else 0) = (v a) ^ 2 - 1 := by
        intro a
        rw [Finset.prod_eq_single a]
        · simp
        · intro r _ hra; simp [hra]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1 i, h1 j, h1 k]
    rw [hexp,
      integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ =>
          integrable_finsetSum Finset.univ (fun k _ => hint_ijk i j k)))]
    simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ =>
        integrable_finsetSum Finset.univ (fun k _ => hint_ijk i j k)),
      fun i j => integral_finsetSum Finset.univ (fun k _ => hint_ijk i j k),
      integral_const_mul, integral_X_triple_euc]
    have hsum_collapse :
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            d i * d j * d k * ((if i = j ∧ j = k then (8 : ℝ) else 0) * (Real.sqrt (2 * Real.pi)) ^ n) =
          (8 * ∑ i : Fin n, (d i) ^ 3) * (Real.sqrt (2 * Real.pi)) ^ n := by
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, ∑ k : Fin n,
              d i * d j * d k * ((if i = j ∧ j = k then (8 : ℝ) else 0) * (Real.sqrt (2 * Real.pi)) ^ n) =
            8 * (d i) ^ 3 * (Real.sqrt (2 * Real.pi)) ^ n := by
        intro i
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp; ring
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hji
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hsum_collapse
  rw [hLHS_congr, hgauss_eval, gaussNorm_eq_sphereVol n] at hpol
  have hgam_rel :
      2 ^ (((n : ℝ) + 6) / 2 - 1) * Real.Gamma (((n : ℝ) + 6) / 2) =
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) * (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [show ((n : ℝ) + 6) / 2 = (((n : ℝ) / 2 + 1) + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one (by linarith),
      show (((n : ℝ) / 2 + 1) + 1) + 1 - 1 = ((n : ℝ) / 2 - 1) + 3 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    ring
  rw [hgam_rel] at hpol
  have hC_pos : 0 < 2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hmul :
      ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) *
        ∫ θ : Metric.sphere (0 : Euc n) 1, f θ ∂(sphereMeas n) =
        (8 * ∑ i : Fin n, (d i) ^ 3) * sphereVol n := by
    have h1 : (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        (((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) *
          ∫ θ : Metric.sphere (0 : Euc n) 1, f θ ∂(sphereMeas n)) =
        (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        ((8 * ∑ i : Fin n, (d i) ^ 3) * sphereVol n) := by
      linarith
    exact mul_left_cancel₀ hC_pos.ne' h1
  have hden : (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hden (by linarith)

/-! ### 4. Four Golden Sphere-Gaussian Identities via Tonelli -/

private lemma integral_Ioi_rpow_exp_neg_half {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(1 / 2 : ℝ) * c * t) =
      (2 / c) ^ (α + 1) * Real.Gamma (α + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow one_pos hα (by positivity : 0 < c / 2)
  have hcongr :
      ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(1 / 2 : ℝ) * c * t) =
        ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(c / 2) * t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_one]; congr 2; ring
  rw [hcongr, h]
  simp only [div_one, mul_one]
  rw [Real.rpow_neg (by positivity : 0 ≤ c / 2), ← Real.inv_rpow (by positivity : 0 ≤ c / 2), inv_div]

private lemma integrableOn_F_gauss_polar {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ}
    (hQ_pos : ∀ i, 0 < Q i) :
    IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := by
  letI : NeZero n := ⟨by omega⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ Q Finset.univ_nonempty
  let m : ℝ := Q i0
  have hm : 0 < m := hQ_pos i0
  let a : ℝ := -(n : ℝ) / 2
  have ha : a < -1 := by simp only [a]; linarith
  have hdom : IntegrableOn (fun x : ℝ => (1 + m * x) ^ a) (Ioi (0 : ℝ)) := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => (1 + m * t) ^ (a + 1) / (m * (a + 1))) ((1 + m * x) ^ a) x := by
      intro x hx
      have h1x : 0 < 1 + m * x := by nlinarith [hx.out]
      have hd1 : HasDerivAt (fun t : ℝ => 1 + m * t) m x := by
        simpa using ((hasDerivAt_id x).const_mul m).const_add 1
      have hd2 := hd1.rpow_const (p := a + 1) (Or.inl h1x.ne')
      convert hd2.div_const (m * (a + 1)) using 1
      have ha1 : a + 1 ≠ 0 := by linarith
      rw [show a + 1 - 1 = a by ring]
      field_simp [hm.ne', ha1]
    have htend : Tendsto (fun t : ℝ => (1 + m * t) ^ (a + 1) / (m * (a + 1))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ => 1 + m * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hm tendsto_id)
      have hp : 0 < -(a + 1) := by linarith
      have hrp : Tendsto (fun t : ℝ => (1 + m * t) ^ (a + 1)) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_neg_atTop hp).comp hlin
        simpa [Function.comp_def, neg_neg] using h1
      simpa [zero_div] using hrp.div_const (m * (a + 1))
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun x hx => Real.rpow_nonneg (by nlinarith [hx.out]) a) htend
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (F_gauss Q) (Ioi (0 : ℝ)) :=
      continuousOn_finsetProd Finset.univ fun i _ =>
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.rpow_const
          fun x hx => Or.inl (by change 1 + x * Q i ≠ 0; have hx0 : 0 < x := hx; nlinarith [hQ_pos i])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hFnn : 0 ≤ F_gauss Q x :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hQ_pos i]) _
    rw [Real.norm_of_nonneg hFnn]
    calc F_gauss Q x
        ≤ ∏ _i : Fin n, (1 + m * x) ^ (-(1 / 2 : ℝ)) := by
          unfold F_gauss
          have hple : ∀ (s : Finset (Fin n)),
              ∏ i ∈ s, (1 + x * Q i) ^ (-(1 / 2 : ℝ)) ≤ ∏ _i ∈ s, (1 + m * x) ^ (-(1 / 2 : ℝ)) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul
                (Real.rpow_le_rpow_of_nonpos (by positivity)
                  (by nlinarith [hi0 a (Finset.mem_univ a)]) (by norm_num))
                ih
                (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hQ_pos i]) _)
                (Real.rpow_nonneg (by positivity) _)
          exact hple Finset.univ
      _ = (1 + m * x) ^ a := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; simp only [a]; ring

private lemma ofReal_integral_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
  (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn))

private lemma integral_inv_Ioi_eq {f : ℝ → ℝ} :
    ∫ t in Ioi (0 : ℝ), f t = ∫ x in Ioi (0 : ℝ), x ^ (-2 : ℝ) * f x⁻¹ := by
  have h := MeasureTheory.integral_comp_rpow_Ioi f (show (-1 : ℝ) ≠ 0 by norm_num)
  simp only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, smul_eq_mul,
    show (-1 : ℝ) - 1 = -2 by norm_num] at h
  exact h.symm

/-- (A) `∫_{S^{n-1}} (∑ Q_i θ_i^2)⁻¹ dσ = S_n * h_gauss Q`. -/
lemma sphere_inv_quad_eq_h_gauss {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (∑ i : Fin n, Q i * (θ.1 i) ^ 2)⁻¹ ∂(sphereMeas n) =
      sphereVol n * h_gauss Q := by
  haveI : NeZero n := ⟨by omega⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let g : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, Q i * (θ.1 i) ^ 2
  have hg_cont : Continuous g :=
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hg_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < g θ := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    obtain ⟨m, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i : Fin n, m ≤ Q i := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ Q Finset.univ_nonempty
      exact ⟨Q i0, hQ_pos i0, fun i => hi0 i (Finset.mem_univ i)⟩
    have hge : m ≤ g θ := by
      calc m = ∑ i : Fin n, m * (θ.1 i) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin n, Q i * (θ.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm.2 i) (sq_nonneg _)
    linarith [hm.1]
  -- Step 1: Polar-Gamma at k = 2 - n
  have hpol := polar_gamma_integral (n := n) (k := 2 - (n : ℝ)) (by linarith)
    (f := fun _ => (1 : ℝ)) (g := g) continuous_const hg_cont hg_pos
  have hpol_eq :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (2 - (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2)) =
        ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n) := by
    have h1 := hpol.2
    have hexp1 : ((n : ℝ) + (2 - (n : ℝ))) / 2 = 1 := by ring
    rw [hexp1, sub_self, Real.rpow_zero, Real.Gamma_one, mul_one, one_mul] at h1
    have hinv_simp :
        ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-1 : ℝ) * 1 ∂(sphereMeas n) =
          ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n) := by
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      dsimp only
      rw [Real.rpow_neg_one, mul_one]
    rw [hinv_simp] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv, mul_one]
      congr 2
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, Q i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]
        field_simp [hnv]
      rw [mul_assoc, hg_dir]
  have hΦ_int :
      Integrable (fun v : Euc n =>
        if hv : v = 0 then (0 : ℝ)
        else ‖v‖ ^ (2 - (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2)) volume := by
    refine hpol.1.congr (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv, mul_one]
      congr 2
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, Q i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]
        field_simp [hnv]
      rw [mul_assoc, hg_dir]
  -- Step 2: Tonelli on K(v, t) = t^((n-4)/2) * exp(-(1/2) * (∑ Q_i v_i² + t ‖v‖²))
  let C : ℝ := 2 ^ (((n : ℝ) - 2) / 2) * Real.Gamma (((n : ℝ) - 2) / 2)
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  let K : Euc n → ℝ → ℝ := fun v t =>
    t ^ (((n : ℝ) - 4) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, (Q i + t) * (v i) ^ 2)
  have hK_nn : ∀ v t, 0 < t → 0 ≤ K v t := fun v t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hK_meas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  -- Swap lintegrals on volume × volume.restrict (Ioi 0)
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure (Euc n))) (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (f := fun v t => ENNReal.ofReal (K v t))
    (ENNReal.measurable_ofReal.comp hK_meas).aemeasurable
  -- Inner t-integral for v ≠ 0 gives C * ‖v‖^(2 - n) * exp(-(1/2) ∑ Q_i v_i²)
  have hinner_t : ∀ v : Euc n, v ≠ 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K v t) =
        ENNReal.ofReal (C * (‖v‖ ^ (2 - (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2))) := by
    intro v hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    have hfac : ∀ t : ℝ, K v t =
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2) *
          (t ^ (((n : ℝ) - 4) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 * t)) := by
      intro t
      simp only [K]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint_t : IntegrableOn (K v) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (((n : ℝ) - 4) / 2) *
          Real.exp (-(‖v‖ ^ 2 / 2) * t ^ (1 : ℝ))) (Ioi (0 : ℝ)) :=
        integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by positivity)
      refine IntegrableOn.congr_fun
        (h1.const_mul (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2)))
        (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [hfac t, Real.rpow_one]; congr 1; congr 1; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hK_nn v t ht)]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfac t), integral_const_mul,
      integral_Ioi_rpow_exp_neg_half (by linarith) hnv2]
    have hexp : ((n : ℝ) - 4) / 2 + 1 = ((n : ℝ) - 2) / 2 := by ring
    have hdiv_pow : (2 / ‖v‖ ^ 2) ^ (((n : ℝ) - 2) / 2) =
        2 ^ (((n : ℝ) - 2) / 2) * ‖v‖ ^ (2 - (n : ℝ)) := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hnv2.le,
        div_eq_mul_inv (2 ^ (((n : ℝ) - 2) / 2)),
        ← Real.rpow_neg hnv2.le, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul hnv.le]
      congr 2; push_cast; ring
    rw [hexp, hdiv_pow]
    simp only [C]; ring
  -- Inner v-integral for t > 0 gives G0 n * ∏ (Q_i + t)^(-1/2) * t^((n-4)/2)
  have hinner_v : ∀ t : ℝ, 0 < t →
      ∫⁻ v : Euc n, ENNReal.ofReal (K v t) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n *
          (t ^ (((n : ℝ) - 4) / 2) * ∏ i : Fin n, (Q i + t) ^ (-(1 / 2 : ℝ)))) := by
    intro t ht
    have hQt : ∀ i : Fin n, 0 < Q i + t := fun i => by linarith [hQ_pos i]
    have hint_v : Integrable (fun v : Euc n => K v t) volume := by
      have heq : (fun v : Euc n => K v t) = fun v =>
          t ^ (((n : ℝ) - 4) / 2) *
            ∏ i : Fin n, Real.exp (-(1 / 2 : ℝ) * (Q i + t) * (v i) ^ 2) := by
        ext v
        simp only [K, Finset.mul_sum, Real.exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      rw [heq]
      refine Integrable.const_mul ?_ _
      rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      refine Integrable.fintype_prod (f := fun i x => Real.exp (-(1 / 2 : ℝ) * (Q i + t) * x ^ 2))
        fun i => ?_
      have h := integrable_exp_neg_mul_sq (by have := hQt i; positivity : 0 < (Q i + t) / 2)
      refine h.congr (ae_of_all _ fun x => by ring_nf)
    rw [← ofReal_integral_eq_lintegral (fun v => hK_nn v t ht) hint_v]
    congr 1
    simp only [K, integral_const_mul, integral_gauss_euc hQt]
    have hprod : ∏ i : Fin n, Real.sqrt (2 * Real.pi / (Q i + t)) =
        (Real.sqrt (2 * Real.pi)) ^ n * ∏ i : Fin n, (Q i + t) ^ (-(1 / 2 : ℝ)) := by
      have h1 : ∀ i : Fin n, Real.sqrt (2 * Real.pi / (Q i + t)) =
          Real.sqrt (2 * Real.pi) * (Q i + t) ^ (-(1 / 2 : ℝ)) := by
        intro i
        rw [Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow (Q i + t),
          ← Real.rpow_neg (hQt i).le]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  -- Evaluate LHS of hswap
  have hLHS_swap :
      ∫⁻ v : Euc n, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K v t) =
        ENNReal.ofReal (C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n)) := by
    have hcongr :
        ∫⁻ v : Euc n, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K v t) =
          ∫⁻ v : Euc n, ENNReal.ofReal (C * (if hv : v = 0 then 0 else
            ‖v‖ ^ (2 - (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, Q i * (v i) ^ 2))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
      have hv' : v ≠ 0 := hv
      rw [hinner_t v hv', dif_neg hv']
    rw [hcongr, ← ofReal_integral_eq_lintegral (fun v => by
      split_ifs
      · simp
      · exact mul_nonneg hC_pos.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) (Real.exp_pos _).le))
      (hΦ_int.const_mul C), integral_const_mul, hpol_eq]
  -- Evaluate RHS of hswap via substitution t = 1/x
  have hRHS_swap :
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v : Euc n, ENNReal.ofReal (K v t) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * I_gauss Q) := by
    have hcongr :
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v : Euc n, ENNReal.ofReal (K v t) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n *
            (t ^ (((n : ℝ) - 4) / 2) * ∏ i : Fin n, (Q i + t) ^ (-(1 / 2 : ℝ)))) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht => hinner_v t ht
    rw [hcongr]
    -- Show integrability of the t-integrand via substitution t = x⁻¹ and F_gauss integrability
    have hsub_eq : ∀ x : ℝ, 0 < x →
        x ^ (-2 : ℝ) * ((x⁻¹) ^ (((n : ℝ) - 4) / 2) * ∏ i : Fin n, (Q i + x⁻¹) ^ (-(1 / 2 : ℝ))) =
          F_gauss Q x := by
      intro x hx
      unfold F_gauss
      have hprod : ∏ i : Fin n, (Q i + x⁻¹) ^ (-(1 / 2 : ℝ)) =
          x ^ ((n : ℝ) / 2) * ∏ i : Fin n, (1 + x * Q i) ^ (-(1 / 2 : ℝ)) := by
        have h1 : ∀ i : Fin n, (Q i + x⁻¹) ^ (-(1 / 2 : ℝ)) =
            x ^ (1 / 2 : ℝ) * (1 + x * Q i) ^ (-(1 / 2 : ℝ)) := by
          intro i
          have hpos : 0 < 1 + x * Q i := by nlinarith [hQ_pos i]
          rw [show Q i + x⁻¹ = x⁻¹ * (1 + x * Q i) by field_simp [hx.ne']; ring,
            Real.mul_rpow (inv_nonneg.mpr hx.le) hpos.le,
            Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        congr 2; ring
      rw [hprod, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      have hexp : -2 + -(((n : ℝ) - 4) / 2) + (n : ℝ) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    have hF_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F_gauss Q x := fun x hx =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hx.out, hQ_pos i]) _
    have hF_int : IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := integrableOn_F_gauss_polar hn hQ_pos
    -- Apply integrableOn_Ioi_comp_rpow_iff on t -> x⁻¹
    have ht_int :
        IntegrableOn (fun t : ℝ => t ^ (((n : ℝ) - 4) / 2) * ∏ i : Fin n, (Q i + t) ^ (-(1 / 2 : ℝ)))
          (Ioi (0 : ℝ)) := by
      refine (integrableOn_Ioi_comp_rpow_iff (f := fun t : ℝ =>
        t ^ (((n : ℝ) - 4) / 2) * ∏ i : Fin n, (Q i + t) ^ (-(1 / 2 : ℝ)))
        (show (-1 : ℝ) ≠ 0 by norm_num)).mp ?_
      refine hF_int.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, smul_eq_mul,
        show (-1 : ℝ) - 1 = -2 by norm_num]
      exact (hsub_eq x hx).symm
    rw [← ofReal_integral_eq_lintegral_ofReal (ht_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by linarith [hQ_pos i, ht.out]) _))),
      integral_const_mul, integral_inv_Ioi_eq]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => hsub_eq x hx.out
  -- Combine LHS = RHS and cancel C
  rw [hLHS_swap, hRHS_swap] at hswap
  have hLHS_nn : 0 ≤ C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n) :=
    mul_nonneg hC_pos.le (integral_nonneg fun θ => inv_nonneg.mpr (hg_pos θ).le)
  have hRHS_nn : 0 ≤ (Real.sqrt (2 * Real.pi)) ^ n * I_gauss Q := by
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hx.out, hQ_pos i]) _
  have heq_real : C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n) =
      (Real.sqrt (2 * Real.pi)) ^ n * I_gauss Q :=
    (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hswap
  rw [gaussNorm_eq_sphereVol n] at heq_real
  have hgam_rel :
      2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) = ((n : ℝ) / 2 - 1) * C := by
    simp only [C]
    rw [show (n : ℝ) / 2 = ((n : ℝ) - 2) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith), show ((n : ℝ) - 2) / 2 + 1 - 1 = ((n : ℝ) - 2) / 2 by ring]
    ring
  rw [hgam_rel] at heq_real
  have hmul : C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ)⁻¹ ∂(sphereMeas n) =
      C * (sphereVol n * h_gauss Q) := by
    unfold h_gauss; linarith
  exact mul_left_cancel₀ hC_pos.ne' hmul

/-- (B) `∫_{S^{n-1}} (∑ Q_i⁻¹ θ_i^2)^{-(n-2)/2} dσ = (∏ √Q_i) * S_n * h_gauss Q`. -/
lemma sphere_ellipsoid_Z_eq_h_gauss {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    ∫ θ : Metric.sphere (0 : Euc n) 1,
        (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
      (∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * h_gauss Q := by
  haveI : NeZero n := ⟨by omega⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let a : Fin n → ℝ := fun i => (Q i)⁻¹
  have ha_pos : ∀ i, 0 < a i := fun i => inv_pos.mpr (hQ_pos i)
  let g : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, a i * (θ.1 i) ^ 2
  have hg_cont : Continuous g :=
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hg_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < g θ := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    have hge : a i0 ≤ g θ := by
      calc a i0 = ∑ i : Fin n, a i0 * (θ.1 i) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin n, a i * (θ.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (sq_nonneg _)
    linarith [ha_pos i0]
  -- Step 1: Polar-Gamma at k = -2
  have hpol := polar_gamma_integral (n := n) (k := -2) (by linarith)
    (f := fun _ => (1 : ℝ)) (g := g) continuous_const hg_cont hg_pos
  let C : ℝ := 2 ^ (((n : ℝ) - 2) / 2 - 1) * Real.Gamma (((n : ℝ) - 2) / 2)
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hpol_eq :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
        C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) := by
    have h1 := hpol.2
    simp only [mul_one, show (n : ℝ) + (-2 : ℝ) = (n : ℝ) - 2 by ring] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv]
      congr 2
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, a i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]
        field_simp [hnv]
      rw [mul_assoc, hg_dir]
  have hΦ_int :
      Integrable (fun v : Euc n =>
        if hv : v = 0 then (0 : ℝ)
        else ‖v‖ ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) volume := by
    refine hpol.1.congr (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv, mul_one]
      congr 2
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, a i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]
        field_simp [hnv]
      rw [mul_assoc, hg_dir]
  -- Step 2: Tonelli on K(v, x) = exp(-(1/2) * ∑ (a_i + x) v_i²)
  let K : Euc n → ℝ → ℝ := fun v x =>
    Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, (a i + x) * (v i) ^ 2)
  have hK_nn : ∀ v x, 0 ≤ K v x := fun v x => (Real.exp_pos _).le
  have hK_meas : Measurable (Function.uncurry K) := by unfold Function.uncurry K; fun_prop
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure (Euc n))) (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (f := fun v x => ENNReal.ofReal (K v x))
    (ENNReal.measurable_ofReal.comp hK_meas).aemeasurable
  have hinner_x : ∀ v : Euc n, v ≠ 0 →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
        ENNReal.ofReal (2 * (‖v‖ ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2))) := by
    intro v hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    have hfac : ∀ x : ℝ, K v x =
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) *
          (x ^ (0 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 * x)) := by
      intro x
      simp only [K, Real.rpow_zero, one_mul, ← Real.exp_add]
      congr 1
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint_x : IntegrableOn (K v) (Ioi (0 : ℝ)) := by
      have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0) one_pos
        (by positivity : 0 < ‖v‖ ^ 2 / 2)
      refine IntegrableOn.congr_fun
        (h1.const_mul (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)))
        (fun x _ => ?_) measurableSet_Ioi
      dsimp only
      rw [hfac x, Real.rpow_one]; congr 1; congr 1; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => hK_nn v x)]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfac x), integral_const_mul,
      integral_Ioi_rpow_exp_neg_half (by norm_num : (-1 : ℝ) < 0) hnv2]
    rw [zero_add, Real.rpow_one, Real.Gamma_one, mul_one,
      show ‖v‖ ^ (-2 : ℝ) = (‖v‖ ^ 2)⁻¹ by
        rw [Real.rpow_neg hnv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    ring
  have hinner_v : ∀ x : ℝ, 0 < x →
      ∫⁻ v : Euc n, ENNReal.ofReal (K v x) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * F_gauss Q x) := by
    intro x hx
    have hax : ∀ i : Fin n, 0 < a i + x := fun i => by linarith [ha_pos i]
    have hint_v : Integrable (fun v : Euc n => K v x) volume := by
      have heq : (fun v : Euc n => K v x) = fun v =>
          ∏ i : Fin n, Real.exp (-(1 / 2 : ℝ) * (a i + x) * (v i) ^ 2) := by
        ext v
        simp only [K, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      rw [heq, ← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      refine Integrable.fintype_prod (f := fun i t => Real.exp (-(1 / 2 : ℝ) * (a i + x) * t ^ 2))
        fun i => ?_
      have h := integrable_exp_neg_mul_sq (by have := hax i; positivity : 0 < (a i + x) / 2)
      refine h.congr (ae_of_all _ fun t => by ring_nf)
    rw [← ofReal_integral_eq_lintegral (fun v => hK_nn v x) hint_v]
    congr 1
    simp only [K, integral_gauss_euc hax]
    have hprod : ∏ i : Fin n, Real.sqrt (2 * Real.pi / (a i + x)) =
        (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * F_gauss Q x := by
      unfold F_gauss
      have h1 : ∀ i : Fin n, Real.sqrt (2 * Real.pi / (a i + x)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (Q i) * (1 + x * Q i) ^ (-(1 / 2 : ℝ)) := by
        intro i
        have hQi := hQ_pos i
        have h1x : 0 < 1 + x * Q i := by nlinarith
        have hax_eq : 2 * Real.pi / (a i + x) = 2 * Real.pi * Q i / (1 + x * Q i) := by
          simp only [a]; field_simp [hQi.ne', h1x.ne']
        rw [hax_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          div_eq_mul_inv, Real.sqrt_eq_rpow (1 + x * Q i), ← Real.rpow_neg h1x.le]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    exact hprod
  have hLHS_swap :
      ∫⁻ v : Euc n, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
        ENNReal.ofReal (2 * C * ∫ θ : Metric.sphere (0 : Euc n) 1,
          (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n)) := by
    have hcongr :
        ∫⁻ v : Euc n, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
          ∫⁻ v : Euc n, ENNReal.ofReal (2 * (if hv : v = 0 then 0 else
            ‖v‖ ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
      have hv' : v ≠ 0 := hv
      rw [hinner_x v hv', dif_neg hv']
    rw [hcongr, ← ofReal_integral_eq_lintegral (fun v => by
      split_ifs
      · simp
      · exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) (Real.exp_pos _).le))
      (hΦ_int.const_mul 2), integral_const_mul, hpol_eq]
    congr 1; simp only [C]; ring
  have hF_int : IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := integrableOn_F_gauss_polar hn hQ_pos
  have hRHS_swap :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ v : Euc n, ENNReal.ofReal (K v x) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * I_gauss Q) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx => hinner_v x hx]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _))
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hx.out, hQ_pos i]) _)),
      integral_const_mul]
    rfl
  rw [hLHS_swap, hRHS_swap] at hswap
  have hLHS_nn : 0 ≤ 2 * C * ∫ θ : Metric.sphere (0 : Euc n) 1,
      (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) :=
    mul_nonneg (by positivity) (integral_nonneg fun θ => Real.rpow_nonneg (hg_pos θ).le _)
  have hRHS_nn : 0 ≤ (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * I_gauss Q :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _))
      (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hx.out, hQ_pos i]) _)
  have heq_real :
      2 * C * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
        (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * I_gauss Q :=
    (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hswap
  rw [gaussNorm_eq_sphereVol n] at heq_real
  have hgam_rel :
      2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) = 2 * ((n : ℝ) / 2 - 1) * C := by
    simp only [C]
    rw [show (n : ℝ) / 2 = ((n : ℝ) - 2) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith),
      show ((n : ℝ) - 2) / 2 + 1 - 1 = (((n : ℝ) - 2) / 2 - 1) + 1 by ring,
      Real.rpow_add_one two_ne_zero]
    ring
  rw [hgam_rel] at heq_real
  have hmul :
      (2 * C) * ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
        (2 * C) * ((∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * h_gauss Q) := by
    unfold h_gauss; linarith
  exact mul_left_cancel₀ (by positivity : 2 * C ≠ 0) hmul

/-- (C) `∫_{S^{n-1}} θ_j² (∑ Q_i⁻¹ θ_i²)^{-(n-2)/2} dσ = W_gauss Q j * ((∏ √Q_i) * S_n * h_gauss Q)`. -/
lemma sphere_ellipsoid_coord_sq_eq_W_gauss {n : ℕ} (hn : 3 ≤ n) {Q : Fin n → ℝ}
    (hQ_pos : ∀ i, 0 < Q i) (j : Fin n) :
    ∫ θ : Metric.sphere (0 : Euc n) 1,
        (θ.1 j) ^ 2 * (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
      W_gauss Q j * ((∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * h_gauss Q) := by
  haveI : NeZero n := ⟨by omega⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let a : Fin n → ℝ := fun i => (Q i)⁻¹
  have ha_pos : ∀ i, 0 < a i := fun i => inv_pos.mpr (hQ_pos i)
  let g : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, a i * (θ.1 i) ^ 2
  have hg_cont : Continuous g :=
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hg_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < g θ := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    have hge : a i0 ≤ g θ := by
      calc a i0 = ∑ i : Fin n, a i0 * (θ.1 i) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin n, a i * (θ.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (sq_nonneg _)
    linarith [ha_pos i0]
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (θ.1 j) ^ 2
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).pow 2
  -- Step 1: Polar-Gamma at k = -2, f(θ) = θ_j²
  have hpol := polar_gamma_integral (n := n) (k := -2) (by linarith) hf_cont hg_cont hg_pos
  let C : ℝ := 2 ^ (((n : ℝ) - 2) / 2 - 1) * Real.Gamma (((n : ℝ) - 2) / 2)
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hpol_eq :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else (v j) ^ 2 * ‖v‖ ^ (-4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
        C * ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) := by
    have h1 := hpol.2
    simp only [show (n : ℝ) + (-2 : ℝ) = (n : ℝ) - 2 by ring] at h1
    have hcomm :
        ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-(((n : ℝ) - 2) / 2)) * f θ ∂(sphereMeas n) =
          ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) :=
      integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)
    rw [hcomm] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv]
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, a i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]; field_simp [hnv.ne']
      have hf_dir : f (unitDir hv) = (v j) ^ 2 * ‖v‖ ^ (-2 : ℝ) := by
        simp only [f, unitDir, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
        rw [Real.rpow_neg hnv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [mul_assoc (-(1 / 2 : ℝ)), hg_dir, hf_dir]
      have hpow4 : ‖v‖ ^ (-2 : ℝ) * ‖v‖ ^ (-2 : ℝ) = ‖v‖ ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hnv]; norm_num
      rw [← hpow4]; ring
  have hΦ_int :
      Integrable (fun v : Euc n =>
        if hv : v = 0 then (0 : ℝ)
        else (v j) ^ 2 * ‖v‖ ^ (-4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) volume := by
    refine hpol.1.congr (ae_of_all _ fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · simp only [dif_neg hv]
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hg_dir : g (unitDir hv) * ‖v‖ ^ 2 = ∑ i : Fin n, a i * (v i) ^ 2 := by
        simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow]; field_simp [hnv.ne']
      have hf_dir : f (unitDir hv) = (v j) ^ 2 * ‖v‖ ^ (-2 : ℝ) := by
        simp only [f, unitDir, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
        rw [Real.rpow_neg hnv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [mul_assoc (-(1 / 2 : ℝ)), hg_dir, hf_dir]
      have hpow4 : ‖v‖ ^ (-2 : ℝ) * ‖v‖ ^ (-2 : ℝ) = ‖v‖ ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hnv]; norm_num
      rw [← hpow4]; ring
  -- Step 2: Tonelli on K(v, x) = x * (v j)^2 * exp(-(1/2) * ∑ (a_i + x) v_i²)
  let K : Euc n → ℝ → ℝ := fun v x =>
    x * (v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, (a i + x) * (v i) ^ 2)
  have hK_nn : ∀ v x, 0 < x → 0 ≤ K v x := fun v x hx =>
    mul_nonneg (mul_nonneg hx.le (sq_nonneg _)) (Real.exp_pos _).le
  have hK_meas : Measurable (Function.uncurry K) := by unfold Function.uncurry K; fun_prop
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure (Euc n))) (ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (f := fun v x => ENNReal.ofReal (K v x))
    (ENNReal.measurable_ofReal.comp hK_meas).aemeasurable
  have hinner_x : ∀ v : Euc n, v ≠ 0 →
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
        ENNReal.ofReal (4 * ((v j) ^ 2 * ‖v‖ ^ (-4 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2))) := by
    intro v hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    have hfac : ∀ x : ℝ, K v x =
        ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) *
          (x ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 * x)) := by
      intro x
      simp only [K, Real.rpow_one]
      rw [show ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) *
            (x * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 * x)) =
          x * (v j) ^ 2 * (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 * x)) by ring, ← Real.exp_add]
      congr 2
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint_x : IntegrableOn (K v) (Ioi (0 : ℝ)) := by
      have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1) one_pos
        (by positivity : 0 < ‖v‖ ^ 2 / 2)
      refine IntegrableOn.congr_fun
        (h1.const_mul ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)))
        (fun x _ => ?_) measurableSet_Ioi
      dsimp only
      rw [hfac x, Real.rpow_one]; congr 1; congr 1; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => hK_nn v x hx)]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfac x), integral_const_mul,
      integral_Ioi_rpow_exp_neg_half (by norm_num : (-1 : ℝ) < 1) hnv2]
    have hgam2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hgam2, mul_one, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show ‖v‖ ^ (-4 : ℝ) = (‖v‖ ^ 4)⁻¹ by
        rw [Real.rpow_neg hnv.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    field_simp [hnv.ne']; ring
  have hinner_v : ∀ x : ℝ, 0 < x →
      ∫⁻ v : Euc n, ENNReal.ofReal (K v x) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) *
          ((x * Q j / (1 + x * Q j)) * F_gauss Q x)) := by
    intro x hx
    have hax : ∀ i : Fin n, 0 < a i + x := fun i => by linarith [ha_pos i]
    have hint_v : Integrable (fun v : Euc n => K v x) volume := by
      classical
      let f1 : Fin n → ℝ → ℝ := fun i t =>
        (if i = j then t ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * (a i + x) * t ^ 2)
      have heq : (fun v : Euc n => K v x) = fun v => x * ∏ i : Fin n, f1 i (v i) := by
        ext v
        simp only [K, f1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
          Finset.mul_sum, Real.exp_sum]
        rw [mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      rw [heq]
      refine Integrable.const_mul ?_ x
      rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      refine Integrable.fintype_prod fun i => ?_
      by_cases hij : i = j
      · subst hij
        simp only [f1, ite_true]
        have h := integrable_rpow_mul_exp_neg_mul_sq (by have := hax i; positivity : 0 < (a i + x) / 2)
          (by norm_num : (-1 : ℝ) < (2 : ℝ))
        refine h.congr (ae_of_all _ fun t => ?_)
        dsimp only
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring_nf
      · simp only [f1, hij, ite_false, one_mul]
        have h := integrable_exp_neg_mul_sq (by have := hax i; positivity : 0 < (a i + x) / 2)
        refine h.congr (ae_of_all _ fun t => by ring_nf)
    rw [← ofReal_integral_eq_lintegral (fun v => hK_nn v x hx) hint_v]
    congr 1
    have hK_eq : (fun v : Euc n => K v x) = fun v =>
        x * ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, (a i + x) * (v i) ^ 2)) := by
      ext v; simp only [K]; ring
    rw [hK_eq, integral_const_mul, integral_coord_sq_gauss_euc hax j]
    have hprod : ∏ i : Fin n, Real.sqrt (2 * Real.pi / (a i + x)) =
        (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * F_gauss Q x := by
      unfold F_gauss
      have h1 : ∀ i : Fin n, Real.sqrt (2 * Real.pi / (a i + x)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (Q i) * (1 + x * Q i) ^ (-(1 / 2 : ℝ)) := by
        intro i
        have hQi := hQ_pos i
        have h1x : 0 < 1 + x * Q i := by nlinarith
        have hax_eq : 2 * Real.pi / (a i + x) = 2 * Real.pi * Q i / (1 + x * Q i) := by
          simp only [a]; field_simp [hQi.ne', h1x.ne']
        rw [hax_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          div_eq_mul_inv, Real.sqrt_eq_rpow (1 + x * Q i), ← Real.rpow_neg h1x.le]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hQj := hQ_pos j
    have h1xj : 0 < 1 + x * Q j := by nlinarith
    have hfrac : x * (a j + x)⁻¹ = x * Q j / (1 + x * Q j) := by
      simp only [a]; field_simp [hQj.ne', h1xj.ne']
    calc x * ((a j + x)⁻¹ * ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * F_gauss Q x))
        = (x * (a j + x)⁻¹) * ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) * F_gauss Q x) := by
            ring
      _ = (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) *
            ((x * Q j / (1 + x * Q j)) * F_gauss Q x) := by rw [hfrac]; ring
  have hLHS_swap :
      ∫⁻ v : Euc n, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
        ENNReal.ofReal (4 * C * ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n)) := by
    have hcongr :
        ∫⁻ v : Euc n, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K v x) =
          ∫⁻ v : Euc n, ENNReal.ofReal (4 * (if hv : v = 0 then 0 else
            (v j) ^ 2 * ‖v‖ ^ (-4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
      have hv' : v ≠ 0 := hv
      rw [hinner_x v hv', dif_neg hv']
    rw [hcongr, ← ofReal_integral_eq_lintegral (fun v => by
      split_ifs
      · simp
      · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (norm_nonneg v) _)) (Real.exp_pos _).le))
      (hΦ_int.const_mul 4), integral_const_mul, hpol_eq]
    congr 1; simp only [C]; ring
  -- Integrability of (x Q_j / (1 + x Q_j)) * F_gauss Q x (dominated by F_gauss Q x)
  have hF_int : IntegrableOn (F_gauss Q) (Ioi (0 : ℝ)) := integrableOn_F_gauss_polar hn hQ_pos
  have hfrac_int :
      IntegrableOn (fun x : ℝ => (x * Q j / (1 + x * Q j)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
    refine hF_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => (x * Q j / (1 + x * Q j)) * F_gauss Q x) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.mul ?_ (continuousOn_finsetProd Finset.univ fun i _ =>
          (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.rpow_const
            fun x hx => Or.inl (by change 1 + x * Q i ≠ 0; have hx0 : 0 < x := hx; nlinarith [hQ_pos i]))
        exact ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
          (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
          fun x hx => by change 1 + x * Q j ≠ 0; have hx0 : 0 < x := hx; nlinarith [hQ_pos j]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hQj := hQ_pos j
      have hden : 0 < 1 + x * Q j := by nlinarith
      have hFnn : 0 ≤ F_gauss Q x :=
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by nlinarith [hQ_pos i]) _
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (by nlinarith) hden.le) hFnn)]
      have hle1 : x * Q j / (1 + x * Q j) ≤ 1 := (div_le_one hden).mpr (by linarith)
      nlinarith
  have hRHS_swap :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ v : Euc n, ENNReal.ofReal (K v x) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) *
          ∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx => hinner_v x hx]
    rw [← ofReal_integral_eq_lintegral_ofReal (hfrac_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _))
          (mul_nonneg (div_nonneg (by have hx0 : 0 < x := hx; nlinarith [hQ_pos j])
            (by have hx0 : 0 < x := hx; nlinarith [hQ_pos j]))
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by have hx0 : 0 < x := hx; nlinarith [hQ_pos i]) _))),
      integral_const_mul]
  rw [hLHS_swap, hRHS_swap] at hswap
  have hLHS_nn : 0 ≤ 4 * C * ∫ θ : Metric.sphere (0 : Euc n) 1,
      (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) :=
    mul_nonneg (by positivity)
      (integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hg_pos θ).le _))
  have hRHS_nn : 0 ≤ (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) *
      ∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _))
      (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg (div_nonneg (by have hx0 : 0 < x := hx; nlinarith [hQ_pos j])
          (by have hx0 : 0 < x := hx; nlinarith [hQ_pos j]))
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by have hx0 : 0 < x := hx; nlinarith [hQ_pos i]) _))
  have heq_real :
      4 * C * ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
        (Real.sqrt (2 * Real.pi)) ^ n * (∏ i : Fin n, Real.sqrt (Q i)) *
          ∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x :=
    (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hswap
  -- Show I_gauss Q > 0 so W_gauss Q j * I_gauss Q = (1/2) * ∫ (x Q_j / (1 + x Q_j)) F_gauss Q x
  have hI_pos : 0 < I_gauss Q := by
    unfold I_gauss
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by have hx0 : 0 < x := hx; nlinarith [hQ_pos i]) _)
      hF_int).mpr (by
        have hsub : Ioi (0 : ℝ) ⊆ Function.support (F_gauss Q) ∩ Ioi (0 : ℝ) := fun x hx =>
          ⟨(Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by have hx0 : 0 < x := hx; nlinarith [hQ_pos i]) _).ne', hx⟩
        exact lt_of_lt_of_le (by simp) (measure_mono hsub))
  have hW_mul :
      ∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x =
        2 * W_gauss Q j * I_gauss Q := by
    set J : ℝ := ∫ x in Ioi (0 : ℝ), (x * Q j / (1 + x * Q j)) * F_gauss Q x
    have hW_def : W_gauss Q j = (1 / 2 : ℝ) * J / I_gauss Q := rfl
    rw [hW_def]
    field_simp [hI_pos.ne']
  rw [hW_mul, gaussNorm_eq_sphereVol n] at heq_real
  have hgam_rel :
      2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) = 2 * ((n : ℝ) / 2 - 1) * C := by
    simp only [C]
    rw [show (n : ℝ) / 2 = ((n : ℝ) - 2) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith),
      show ((n : ℝ) - 2) / 2 + 1 - 1 = (((n : ℝ) - 2) / 2 - 1) + 1 by ring,
      Real.rpow_add_one two_ne_zero]
    ring
  rw [hgam_rel] at heq_real
  have hmul :
      (4 * C) * ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 j) ^ 2 * (g θ) ^ (-(((n : ℝ) - 2) / 2)) ∂(sphereMeas n) =
        (4 * C) * (W_gauss Q j * ((∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * h_gauss Q)) := by
    unfold h_gauss; linarith
  exact mul_left_cancel₀ (by positivity : 4 * C ≠ 0) hmul

/-- (D) `∫_{S^{n-1}} (∑ Q_i⁻² θ_i²) (∑ Q_i⁻¹ θ_i²)^{-(n+2)/2} dσ = (∏ √Q_i) * S_n * (∑ Q_i⁻¹) / n`. -/
lemma sphere_ellipsoid_dirichlet_eq {n : ℕ} [NeZero n] {Q : Fin n → ℝ} (hQ_pos : ∀ i, 0 < Q i) :
    ∫ θ : Metric.sphere (0 : Euc n) 1,
        (∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
          (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n) =
      (∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let a : Fin n → ℝ := fun i => (Q i)⁻¹
  have ha_pos : ∀ i, 0 < a i := fun i => inv_pos.mpr (hQ_pos i)
  let g : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, a i * (θ.1 i) ^ 2
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => ∑ i : Fin n, a i ^ 2 * (θ.1 i) ^ 2
  have hg_cont : Continuous g :=
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hf_cont : Continuous f :=
    continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hg_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < g θ := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hsum1 : ∑ i : Fin n, (θ.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    have hge : a i0 ≤ g θ := by
      calc a i0 = ∑ i : Fin n, a i0 * (θ.1 i) ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin n, a i * (θ.1 i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (sq_nonneg _)
    linarith [ha_pos i0]
  have hpol := (polar_gamma_integral (n := n) (k := 2) (by linarith) hf_cont hg_cont hg_pos).2
  have hLHS_congr :
      ∫ v : Euc n,
        (if hv : v = 0 then (0 : ℝ)
         else ‖v‖ ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * g (unitDir hv) * ‖v‖ ^ 2) * f (unitDir hv)) =
        ∫ v : Euc n, (∑ j : Fin n, a j ^ 2 * (v j) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with v hv
    have hv' : v ≠ 0 := hv
    rw [dif_neg hv']
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv'
    have hg_dir : g (unitDir hv') * ‖v‖ ^ 2 = ∑ i : Fin n, a i * (v i) ^ 2 := by
      simp only [g, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, inv_pow]; field_simp [hnv]
    have hf_dir : ‖v‖ ^ (2 : ℝ) * f (unitDir hv') = ∑ j : Fin n, a j ^ 2 * (v j) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [f, unitDir, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, inv_pow]; field_simp [hnv]
    rw [mul_assoc (-(1 / 2 : ℝ)), hg_dir, mul_right_comm, hf_dir]
  have hgauss_eval :
      ∫ v : Euc n, (∑ j : Fin n, a j ^ 2 * (v j) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2) =
        (∑ j : Fin n, a j) * ((Real.sqrt (2 * Real.pi)) ^ n * ∏ i : Fin n, Real.sqrt (Q i)) := by
    have hexp :
        (fun v : Euc n => (∑ j : Fin n, a j ^ 2 * (v j) ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
          fun v => ∑ j : Fin n, a j ^ 2 *
            ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) := by
      ext v
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_j : ∀ j : Fin n,
        Integrable (fun v : Euc n => a j ^ 2 *
          ((v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2))) volume := by
      classical
      intro j
      refine Integrable.const_mul ?_ (a j ^ 2)
      let f1 : Fin n → ℝ → ℝ := fun i t =>
        (if i = j then t ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * a i * t ^ 2)
      have heq : (fun v : Euc n => (v j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, a i * (v i) ^ 2)) =
          fun v => ∏ i : Fin n, f1 i (v i) := by
        ext v
        simp only [f1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
          Finset.mul_sum, Real.exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by ring_nf
      rw [heq, ← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      refine Integrable.fintype_prod fun i => ?_
      by_cases hij : i = j
      · subst hij
        simp only [f1, ite_true]
        have h := integrable_rpow_mul_exp_neg_mul_sq (by have := ha_pos i; positivity : 0 < a i / 2)
          (by norm_num : (-1 : ℝ) < (2 : ℝ))
        refine h.congr (ae_of_all _ fun t => ?_)
        dsimp only
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring_nf
      · simp only [f1, hij, ite_false, one_mul]
        have h := integrable_exp_neg_mul_sq (by have := ha_pos i; positivity : 0 < a i / 2)
        refine h.congr (ae_of_all _ fun t => by ring_nf)
    rw [hexp, integral_finsetSum Finset.univ (fun j _ => hint_j j)]
    simp_rw [integral_const_mul, integral_coord_sq_gauss_euc ha_pos]
    have hprod : ∏ i : Fin n, Real.sqrt (2 * Real.pi / a i) =
        (Real.sqrt (2 * Real.pi)) ^ n * ∏ i : Fin n, Real.sqrt (Q i) := by
      have h1 : ∀ i : Fin n, Real.sqrt (2 * Real.pi / a i) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (Q i) := by
        intro i
        simp only [a, div_inv_eq_mul]
        exact Real.sqrt_mul (by positivity) (Q i)
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hterm : ∀ j : Fin n,
        a j ^ 2 * ((a j)⁻¹ * ((Real.sqrt (2 * Real.pi)) ^ n * ∏ i : Fin n, Real.sqrt (Q i))) =
          a j * ((Real.sqrt (2 * Real.pi)) ^ n * ∏ i : Fin n, Real.sqrt (Q i)) := by
      intro j
      have haj : a j ≠ 0 := (ha_pos j).ne'
      field_simp [haj]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
  rw [hLHS_congr, hgauss_eval, gaussNorm_eq_sphereVol n] at hpol
  have hcomm :
      ∫ θ : Metric.sphere (0 : Euc n) 1, (g θ) ^ (-(((n : ℝ) + 2) / 2)) * f θ ∂(sphereMeas n) =
        ∫ θ : Metric.sphere (0 : Euc n) 1, f θ * (g θ) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n) :=
    integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)
  rw [hcomm] at hpol
  have hgam_rel :
      2 ^ (((n : ℝ) + 2) / 2 - 1) * Real.Gamma (((n : ℝ) + 2) / 2) =
        (n : ℝ) * (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring,
      Real.Gamma_add_one (by linarith),
      show (n : ℝ) / 2 + 1 - 1 = ((n : ℝ) / 2 - 1) + 1 by ring,
      Real.rpow_add_one two_ne_zero]
    ring
  rw [hgam_rel] at hpol
  have hC_pos : 0 < 2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hmul :
      (n : ℝ) * ∫ θ : Metric.sphere (0 : Euc n) 1,
          f θ * (g θ) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n) =
        (∑ j : Fin n, a j) * (sphereVol n * ∏ i : Fin n, Real.sqrt (Q i)) := by
    have h1 : (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        ((n : ℝ) * ∫ θ : Metric.sphere (0 : Euc n) 1,
          f θ * (g θ) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n)) =
        (2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) *
        ((∑ j : Fin n, a j) * (sphereVol n * ∏ i : Fin n, Real.sqrt (Q i))) := by
      linarith
    exact mul_left_cancel₀ hC_pos.ne' h1
  have hfinal :
      ∫ θ : Metric.sphere (0 : Euc n) 1, f θ * (g θ) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n) =
        (∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * ((∑ i : Fin n, a i) / (n : ℝ)) := by
    apply mul_left_cancel₀ hn_pos.ne'
    calc (n : ℝ) * ∫ θ : Metric.sphere (0 : Euc n) 1,
            f θ * (g θ) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n)
        = (∑ j : Fin n, a j) * (sphereVol n * ∏ i : Fin n, Real.sqrt (Q i)) := hmul
      _ = (n : ℝ) * ((∏ i : Fin n, Real.sqrt (Q i)) * sphereVol n * ((∑ i : Fin n, a i) / (n : ℝ))) := by
            field_simp [hn_pos.ne']
  exact hfinal

end MSS251.Thresh74

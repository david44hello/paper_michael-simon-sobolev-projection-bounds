/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.CritCatenoid

@[expose] public section

/-!
# MSS251.Proofs.CritCatenoid

Complete, unconditional proof of **Theorem 5.6** (`fs:thm:crit-catenoid`,
`fold_stability.tex:183–198`, Order #4): all `n`-dimensional critical catenoids and
rotational minimal collars (`n ≥ 2`).
-/

noncomputable section

namespace MSS251
namespace CritCatenoidProof

open Set Filter Topology

/-! ### 1. Basic arithmetic and `u₀ = n^(1 / (2n - 2))` -/

private lemma two_mul_sub_two_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < 2 * (n : ℝ) - 2 := by
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma n_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma cast_two_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
  have h1 : 2 ≤ 2 * n := by omega
  rw [Nat.cast_sub h1]; push_cast; ring

private lemma catenoidU0_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < catenoidU0 n := by
  unfold catenoidU0
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hexp : (0 : ℝ) < 1 / (2 * (n : ℝ) - 2) := div_pos one_pos (two_mul_sub_two_pos hn)
  exact Real.one_lt_rpow hn1 hexp

private lemma catenoidU0_pos {n : ℕ} (hn : 2 ≤ n) : 0 < catenoidU0 n :=
  lt_trans zero_lt_one (catenoidU0_gt_one hn)

private lemma catenoidU0_pow_eq {n : ℕ} (hn : 2 ≤ n) :
    (catenoidU0 n) ^ (2 * n - 2) = (n : ℝ) := by
  unfold catenoidU0
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (2 * (n : ℝ) - 2) ≠ 0 := (two_mul_sub_two_pos hn).ne'
  rw [← Real.rpow_natCast, cast_two_mul_sub_two hn, ← Real.rpow_mul hn0]
  rw [one_div_mul_cancel h2, Real.rpow_one]

private lemma pow_sub_one_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 < u) :
    0 < u ^ (2 * n - 2) - 1 := by
  have hk : 0 < 2 * n - 2 := by omega
  have h1 : (1 : ℝ) < u ^ (2 * n - 2) := one_lt_pow₀ hu hk.ne'
  linarith

private lemma pow_sub_one_nonneg {n : ℕ} (_hn : 2 ≤ n) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ u ^ (2 * n - 2) - 1 := by
  have h1 : (1 : ℝ) ≤ u ^ (2 * n - 2) := one_le_pow₀ hu
  linarith

/-! ### 2. Properties of the nonsingular axial integral `catenoidTime` -/

private def timeIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  ((1 : ℝ) / ((n : ℝ) - 1)) * (1 + x ^ 2) ^ ((3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2))

private lemma timeIntegrand_continuous (n : ℕ) : Continuous (timeIntegrand n) := by
  unfold timeIntegrand
  refine continuous_const.mul ?_
  refine Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) (fun x => Or.inl ?_)
  positivity

private lemma timeIntegrand_pos {n : ℕ} (hn : 2 ≤ n) (x : ℝ) : 0 < timeIntegrand n x := by
  unfold timeIntegrand
  apply mul_pos (div_pos one_pos (n_sub_one_pos hn))
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma timeIntegrand_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    timeIntegrand n x ≤ 1 / ((n : ℝ) - 1) := by
  unfold timeIntegrand
  have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  have hexp : (3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2) ≤ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (two_mul_sub_two_pos hn).le
  have hpow : (1 + x ^ 2) ^ ((3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
  have hc : 0 ≤ (1 : ℝ) / ((n : ℝ) - 1) := (div_pos one_pos (n_sub_one_pos hn)).le
  calc
    (1 / ((n : ℝ) - 1)) * (1 + x ^ 2) ^ ((3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2))
      ≤ (1 / ((n : ℝ) - 1)) * 1 := mul_le_mul_of_nonneg_left hpow hc
    _ = 1 / ((n : ℝ) - 1) := mul_one _

private lemma catenoidTime_one (n : ℕ) : catenoidTime n 1 = 0 := by
  unfold catenoidTime
  simp

private lemma continuous_catenoidTime (n : ℕ) : Continuous (catenoidTime n) := by
  unfold catenoidTime
  have hG : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..y, timeIntegrand n x) :=
    intervalIntegral.continuous_primitive (fun a b => (timeIntegrand_continuous n).intervalIntegrable a b) 0
  exact hG.comp (Real.continuous_sqrt.comp ((continuous_id.pow (2 * n - 2)).sub continuous_const))

private lemma hasDerivAt_catenoidTime {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (catenoidTime n) (1 / Real.sqrt (u ^ (2 * n - 2) - 1)) u := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  have hsqrt_pos : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have hG : HasDerivAt (fun y : ℝ => ∫ x in (0 : ℝ)..y, timeIntegrand n x)
      (timeIntegrand n (Real.sqrt (u ^ (2 * n - 2) - 1))) (Real.sqrt (u ^ (2 * n - 2) - 1)) := by
    exact intervalIntegral.integral_hasDerivAt_right
      ((timeIntegrand_continuous n).intervalIntegrable _ _)
      ((timeIntegrand_continuous n).stronglyMeasurableAtFilter _ _)
      (timeIntegrand_continuous n).continuousAt
  have hpow : HasDerivAt (fun w : ℝ => w ^ (2 * n - 2) - 1)
      (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) u :=
    (hasDerivAt_pow (2 * n - 2) u).sub_const 1
  have hs : HasDerivAt (fun w : ℝ => Real.sqrt (w ^ (2 * n - 2) - 1))
      ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1))) u := by
    have h1 := (Real.hasDerivAt_sqrt hsub.ne').comp u hpow
    have h1' : HasDerivAt (fun w : ℝ => Real.sqrt (w ^ (2 * n - 2) - 1))
        ((2 * Real.sqrt (u ^ (2 * n - 2) - 1))⁻¹ * (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1))) u := by
      simpa [Function.comp_def, one_div] using h1
    have hd_eq : (2 * Real.sqrt (u ^ (2 * n - 2) - 1))⁻¹ * (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) =
        (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)) := by ring
    rwa [hd_eq] at h1'
  have hcomp : HasDerivAt (catenoidTime n)
      (timeIntegrand n (Real.sqrt (u ^ (2 * n - 2) - 1)) *
        ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)))) u := by
    change HasDerivAt
      ((fun y : ℝ => ∫ x in (0 : ℝ)..y, timeIntegrand n x) ∘
        (fun w : ℝ => Real.sqrt (w ^ (2 * n - 2) - 1))) _ u
    exact hG.comp u hs
  have heq : timeIntegrand n (Real.sqrt (u ^ (2 * n - 2) - 1)) *
        ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1))) =
      1 / Real.sqrt (u ^ (2 * n - 2) - 1) := by
    unfold timeIntegrand
    have hsq : 1 + (Real.sqrt (u ^ (2 * n - 2) - 1)) ^ 2 = u ^ (2 * n - 2) := by
      rw [Real.sq_sqrt hsub.le]; ring
    rw [hsq]
    have hrpow : (u ^ (2 * n - 2)) ^ ((3 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 2)) =
        (u ^ (2 * n - 3))⁻¹ := by
      have h2n : (2 * (n : ℝ) - 2) ≠ 0 := (two_mul_sub_two_pos hn).ne'
      rw [← Real.rpow_natCast, cast_two_mul_sub_two hn, ← Real.rpow_mul hu0.le]
      rw [mul_div_cancel₀ _ h2n]
      have h3 : (3 - 2 * (n : ℝ)) = -((2 * n - 3 : ℕ) : ℝ) := by
        have hle : 3 ≤ 2 * n := by omega
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [h3, Real.rpow_neg hu0.le, Real.rpow_natCast]
    rw [hrpow, cast_two_mul_sub_two hn]
    have hidx : 2 * n - 2 - 1 = 2 * n - 3 := by omega
    rw [hidx]
    have hnm1 : ((n : ℝ) - 1) ≠ 0 := (n_sub_one_pos hn).ne'
    have hupow : u ^ (2 * n - 3) ≠ 0 := (pow_pos hu0 _).ne'
    field_simp [hnm1, hupow, hsqrt_pos.ne']
  rwa [heq] at hcomp

private lemma strictMonoOn_catenoidTime {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (catenoidTime n) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (continuous_catenoidTime n).continuousOn ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_catenoidTime hn hu).deriv]
  exact div_pos one_pos (Real.sqrt_pos.mpr (pow_sub_one_pos hn hu))

private lemma catenoidTime_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 < u) :
    0 < catenoidTime n u := by
  rw [← catenoidTime_one n]
  exact strictMonoOn_catenoidTime hn le_rfl (le_of_lt hu) hu

private lemma catenoidTime_u0_le {n : ℕ} (hn : 2 ≤ n) :
    catenoidTime n (catenoidU0 n) ≤ 1 / Real.sqrt ((n : ℝ) - 1) := by
  unfold catenoidTime
  have hpow : (catenoidU0 n) ^ (2 * n - 2) - 1 = (n : ℝ) - 1 := by
    rw [catenoidU0_pow_eq hn]
  rw [hpow]
  have hb : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
  calc
    ∫ x in (0 : ℝ)..Real.sqrt ((n : ℝ) - 1), timeIntegrand n x
      ≤ ∫ _x in (0 : ℝ)..Real.sqrt ((n : ℝ) - 1), (1 / ((n : ℝ) - 1)) := by
        refine intervalIntegral.integral_mono_on hb
          ((timeIntegrand_continuous n).intervalIntegrable _ _)
          intervalIntegrable_const (fun x _ => timeIntegrand_le hn x)
    _ = (Real.sqrt ((n : ℝ) - 1) - 0) * (1 / ((n : ℝ) - 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 1 / Real.sqrt ((n : ℝ) - 1) := by
        have hpos : 0 < (n : ℝ) - 1 := n_sub_one_pos hn
        have hs : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hpos
        rw [sub_zero]
        field_simp [hs.ne']
        nlinarith [Real.sq_sqrt hpos.le]

/-! ### 3. Properties of `catenoidF` and existence/uniqueness of the critical catenoid -/

private lemma hasDerivAt_catenoidF {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (catenoidF n)
      (((n : ℝ) - 1) * u ^ (2 * n - 2) /
        ((u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1))) u := by
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  have hsqrt_pos : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have ht := hasDerivAt_catenoidTime hn hu
  have hpow : HasDerivAt (fun w : ℝ => w ^ (2 * n - 2) - 1)
      (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) u :=
    (hasDerivAt_pow (2 * n - 2) u).sub_const 1
  have hs : HasDerivAt (fun w : ℝ => Real.sqrt (w ^ (2 * n - 2) - 1))
      ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1))) u := by
    have h1 := (Real.hasDerivAt_sqrt hsub.ne').comp u hpow
    have h1' : HasDerivAt (fun w : ℝ => Real.sqrt (w ^ (2 * n - 2) - 1))
        ((2 * Real.sqrt (u ^ (2 * n - 2) - 1))⁻¹ * (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1))) u := by
      simpa [Function.comp_def, one_div] using h1
    have hd_eq : (2 * Real.sqrt (u ^ (2 * n - 2) - 1))⁻¹ * (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) =
        (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)) := by ring
    rwa [hd_eq] at h1'
  have hdiv : HasDerivAt (fun w : ℝ => w / Real.sqrt (w ^ (2 * n - 2) - 1))
      ((1 * Real.sqrt (u ^ (2 * n - 2) - 1) -
        u * ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)))) /
        (Real.sqrt (u ^ (2 * n - 2) - 1)) ^ 2) u :=
    (hasDerivAt_id u).div hs hsqrt_pos.ne'
  have hsub' : HasDerivAt (catenoidF n)
      (1 / Real.sqrt (u ^ (2 * n - 2) - 1) -
        (1 * Real.sqrt (u ^ (2 * n - 2) - 1) -
          u * ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)))) /
        (Real.sqrt (u ^ (2 * n - 2) - 1)) ^ 2) u :=
    ht.sub hdiv
  have heq : 1 / Real.sqrt (u ^ (2 * n - 2) - 1) -
        (1 * Real.sqrt (u ^ (2 * n - 2) - 1) -
          u * ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1)) / (2 * Real.sqrt (u ^ (2 * n - 2) - 1)))) /
        (Real.sqrt (u ^ (2 * n - 2) - 1)) ^ 2 =
      ((n : ℝ) - 1) * u ^ (2 * n - 2) /
        ((u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) := by
    rw [Real.sq_sqrt hsub.le, cast_two_mul_sub_two hn]
    have hupow : u * u ^ (2 * n - 2 - 1) = u ^ (2 * n - 2) := by
      have hk : 1 ≤ 2 * n - 2 := by omega
      rw [← pow_succ', Nat.sub_add_cancel hk]
    field_simp [hsub.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hsub.le]
    linear_combination ((n : ℝ) - 1) * hupow
  rwa [heq] at hsub'

private lemma continuousOn_catenoidF {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (catenoidF n) (Set.Ioi 1) := by
  intro u hu
  exact (hasDerivAt_catenoidF hn hu).continuousAt.continuousWithinAt

private lemma strictMonoOn_catenoidF {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (catenoidF n) (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) (continuousOn_catenoidF hn) ?_
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_catenoidF hn hu).deriv]
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  exact div_pos (mul_pos (n_sub_one_pos hn) (pow_pos hu0 _))
    (mul_pos hsub (Real.sqrt_pos.mpr hsub))

private lemma catenoidF_u0_neg {n : ℕ} (hn : 2 ≤ n) :
    catenoidF n (catenoidU0 n) < 0 := by
  unfold catenoidF
  have hpow : (catenoidU0 n) ^ (2 * n - 2) - 1 = (n : ℝ) - 1 := by
    rw [catenoidU0_pow_eq hn]
  rw [hpow]
  have ht := catenoidTime_u0_le hn
  have hu0 : 1 < catenoidU0 n := catenoidU0_gt_one hn
  have hs : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (n_sub_one_pos hn)
  have hlt : 1 / Real.sqrt ((n : ℝ) - 1) < catenoidU0 n / Real.sqrt ((n : ℝ) - 1) :=
    div_lt_div_of_pos_right hu0 hs
  linarith

private lemma exists_catenoidF_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℝ, catenoidU0 n < u ∧ 0 < catenoidF n u := by
  by_cases hn2 : n = 2
  · subst hn2
    -- Explicit witness for n = 2: u = exp 3 + 1
    refine ⟨Real.exp 3 + 1, ?_, ?_⟩
    · have hu0 : catenoidU0 2 ≤ 2 := by
        unfold catenoidU0
        have : (2 : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) - 2)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      have hexp : (2 : ℝ) < Real.exp 3 := by
        have h1 : (3 : ℝ) + 1 ≤ Real.exp 3 := Real.add_one_le_exp 3
        linarith
      linarith
    · set u := Real.exp 3 + 1
      have he3 : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
      have hu2 : (2 : ℝ) < u := by linarith
      have hs_gt : Real.exp 3 < Real.sqrt (u ^ 2 - 1) := by
        rw [Real.lt_sqrt (Real.exp_pos 3).le]
        have : u ^ 2 - 1 = (Real.exp 3) ^ 2 + 2 * Real.exp 3 := by ring
        nlinarith [Real.exp_pos 3]
      have htime : 3 < catenoidTime 2 u := by
        unfold catenoidTime
        have h22 : (2 * 2 - 2 : ℕ) = 2 := by norm_num
        rw [h22]
        have hlog : Real.log (1 + Real.sqrt (u ^ 2 - 1)) ≤
            ∫ x in (0 : ℝ)..Real.sqrt (u ^ 2 - 1),
              (1 / ((2 : ℝ) - 1)) * (1 + x ^ 2) ^ ((3 - 2 * (2 : ℝ)) / (2 * (2 : ℝ) - 2)) := by
          have hlow : ∫ x in (0 : ℝ)..Real.sqrt (u ^ 2 - 1), (1 + x)⁻¹ =
              Real.log (1 + Real.sqrt (u ^ 2 - 1)) := by
            have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.sqrt (u ^ 2 - 1)),
                HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + x)⁻¹ x := by
              intro x hx
              rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hx
              have hxpos : 0 < 1 + x := by linarith [hx.1]
              have hd := (Real.hasDerivAt_log hxpos.ne').comp x ((hasDerivAt_id x).const_add 1)
              simpa [Function.comp_def, one_div] using hd
            have hint : IntervalIntegrable (fun x : ℝ => (1 + x)⁻¹) MeasureTheory.volume 0
                (Real.sqrt (u ^ 2 - 1)) := by
              refine ContinuousOn.intervalIntegrable ?_
              intro x hx
              rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hx
              have hxne : 1 + x ≠ 0 := by linarith [hx.1]
              exact (continuousAt_const.add continuousAt_id).inv₀ hxne |>.continuousWithinAt
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
            simp
          rw [← hlow]
          refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg _) ?_
            ((timeIntegrand_continuous 2).intervalIntegrable _ _) ?_
          · refine ContinuousOn.intervalIntegrable ?_
            intro x hx
            rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hx
            have hxne : 1 + x ≠ 0 := by linarith [hx.1]
            exact (continuousAt_const.add continuousAt_id).inv₀ hxne |>.continuousWithinAt
          · intro x hx
            have hx0 : 0 ≤ x := hx.1
            have hexp : (3 - 2 * (2 : ℝ)) / (2 * (2 : ℝ) - 2) = -(1 / 2 : ℝ) := by norm_num
            have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
            rw [h1, one_mul, hexp, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
            have hsq : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
              rw [Real.sqrt_le_iff]
              exact ⟨by linarith, by nlinarith⟩
            exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
        have h3lt : (3 : ℝ) < Real.log (1 + Real.sqrt (u ^ 2 - 1)) := by
          rw [← Real.log_exp 3]
          exact Real.log_lt_log (Real.exp_pos 3) (by linarith)
        linarith
      have hdiv : u / Real.sqrt (u ^ (2 * 2 - 2) - 1) < 2 := by
        have h22 : (2 * 2 - 2 : ℕ) = 2 := by norm_num
        rw [h22]
        have hspos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
        rw [div_lt_iff₀ hspos]
        have hsq : u ^ 2 < (2 * Real.sqrt (u ^ 2 - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg (u ^ 2 - 1)]
      unfold catenoidF
      linarith
  · -- For n ≥ 3: u / √(u^(2n-2) - 1) → 0 while t_n(u) ≥ t_n(u₀) > 0
    have hn3 : 3 ≤ n := by omega
    set t0 := catenoidTime n (catenoidU0 n)
    have ht0 : 0 < t0 := catenoidTime_pos hn (catenoidU0_gt_one hn)
    set u := max (catenoidU0 n + 1) (max 2 (2 / t0))
    have hu0 : catenoidU0 n < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hu2 : (2 : ℝ) ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
    have hut : 2 / t0 ≤ u := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨u, hu0, ?_⟩
    have htime : t0 < catenoidTime n u :=
      strictMonoOn_catenoidTime hn (le_of_lt (catenoidU0_gt_one hn))
        (le_trans (le_of_lt (catenoidU0_gt_one hn)) (le_of_lt hu0)) hu0
    have hpow4 : 4 ≤ 2 * n - 2 := by omega
    have hupow : u ^ 4 ≤ u ^ (2 * n - 2) := pow_le_pow_right₀ (by linarith) hpow4
    have hhalf : u ^ 4 / 2 ≤ u ^ (2 * n - 2) - 1 := by
      have h16 : (16 : ℝ) ≤ u ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu2 4
        norm_num at this; exact this
      linarith
    have hspos : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) :=
      Real.sqrt_pos.mpr (pow_sub_one_pos hn (by linarith))
    have hdiv : u / Real.sqrt (u ^ (2 * n - 2) - 1) < t0 := by
      rw [div_lt_iff₀ hspos]
      have hsq : u ^ 2 < (t0 * Real.sqrt (u ^ (2 * n - 2) - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_sub_one_pos hn (by linarith)).le]
        have htu : 2 ≤ t0 * u := by
          have := mul_le_mul_of_nonneg_left hut ht0.le
          rwa [mul_div_cancel₀ _ ht0.ne'] at this
        have h1 : 2 * u ^ 2 ≤ t0 ^ 2 * u ^ 4 / 2 := by nlinarith [sq_nonneg (t0 * u - 2)]
        have h2 : t0 ^ 2 * (u ^ 4 / 2) ≤ t0 ^ 2 * (u ^ (2 * n - 2) - 1) :=
          mul_le_mul_of_nonneg_left hhalf (sq_nonneg t0)
        nlinarith [pow_pos (by linarith : (0 : ℝ) < u) 2]
      nlinarith [mul_pos ht0 hspos]
    unfold catenoidF
    linarith

private lemma exists_unique_catenoidF_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃! u : ℝ, 1 < u ∧ catenoidF n u = 0 := by
  obtain ⟨u_hi, huhi, hFhi⟩ := exists_catenoidF_pos hn
  have hFu0 : catenoidF n (catenoidU0 n) < 0 := catenoidF_u0_neg hn
  have hcont : ContinuousOn (catenoidF n) (Set.Icc (catenoidU0 n) u_hi) :=
    (continuousOn_catenoidF hn).mono (fun x hx => lt_of_lt_of_le (catenoidU0_gt_one hn) hx.1)
  have hmem : (0 : ℝ) ∈ Set.Icc (catenoidF n (catenoidU0 n)) (catenoidF n u_hi) :=
    ⟨hFu0.le, hFhi.le⟩
  obtain ⟨u, huIcc, hFu⟩ := intermediate_value_Icc huhi.le hcont hmem
  refine ⟨u, ⟨lt_of_lt_of_le (catenoidU0_gt_one hn) huIcc.1, hFu⟩, ?_⟩
  intro v ⟨hv1, hFv⟩
  exact (strictMonoOn_catenoidF hn).injOn hv1 (lt_of_lt_of_le (catenoidU0_gt_one hn) huIcc.1) (hFv.trans hFu.symm)

private lemma catenoidU0_lt_of_catenoidF_zero {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : 1 < u) (hF : catenoidF n u = 0) : catenoidU0 n < u := by
  by_contra hle
  push Not at hle
  have hle' : catenoidF n u ≤ catenoidF n (catenoidU0 n) := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_catenoidF hn hu (catenoidU0_gt_one hn) hlt).le
  linarith [catenoidF_u0_neg hn]

/-! ### 4. Ruling out asymmetric rotational minimal collars (`F(u₁) + F(u₂) < 2 F(u₀) < 0`) -/

private lemma catenoidG_sq_eq_catenoidH {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 < u) :
    (catenoidG n u) ^ 2 = catenoidH n (u ^ 2) := by
  unfold catenoidG catenoidH
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hsub : 0 ≤ u ^ (2 * n - 2) - 1 := (pow_sub_one_pos hn hu).le
  rw [div_pow, Real.sq_sqrt hsub]
  have hpow : (u ^ 2) ^ n = u ^ (2 * n) := by rw [← pow_mul]
  have hmul : (u ^ n) ^ 2 = u ^ (2 * n) := by rw [← pow_mul, mul_comm]
  have h2n : u ^ (2 * n) = u ^ (2 * n - 2) * u ^ 2 := by
    have : 2 ≤ 2 * n := by omega
    rw [← pow_add, Nat.sub_add_cancel this]
  rw [hpow, hmul]
  have hup : u ^ 2 ≠ 0 := (pow_pos hu0 2).ne'
  have hupn : u ^ (2 * n) ≠ 0 := (pow_pos hu0 _).ne'
  rw [sub_div, inv_eq_one_div, inv_eq_one_div]
  congr 1
  rw [h2n]
  field_simp [hup, hupn]

private lemma hasDerivAt_catenoidH {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (catenoidH n) (((n : ℝ) - z ^ (n - 1)) / z ^ (n + 1)) z := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz.ne'
  have h2 : HasDerivAt (fun x : ℝ => (x ^ n)⁻¹)
      (-((n : ℝ) * z ^ (n - 1)) / (z ^ n) ^ 2) z := by
    have hp := (hasDerivAt_pow n z).inv (pow_pos hz n).ne'
    simpa [Pi.inv_def] using hp
  have hsub : HasDerivAt (catenoidH n)
      (-(z ^ 2)⁻¹ - -((n : ℝ) * z ^ (n - 1)) / (z ^ n) ^ 2) z :=
    h1.sub h2
  have heq : -(z ^ 2)⁻¹ - -((n : ℝ) * z ^ (n - 1)) / (z ^ n) ^ 2 =
      ((n : ℝ) - z ^ (n - 1)) / z ^ (n + 1) := by
    have hzpow : z ^ (n + 1) = z ^ 2 * z ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hzn2 : (z ^ n) ^ 2 = z ^ (n + 1) * z ^ (n - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    field_simp [hz.ne', (pow_pos hz n).ne', (pow_pos hz (n + 1)).ne']
    rw [hzpow, hzn2]
    have hpow_eq : z ^ 4 * z ^ ((n - 1) * 2) = z ^ 3 * z ^ n * z ^ (n - 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    ring_nf
    linear_combination (n : ℝ) * hpow_eq
  rwa [heq] at hsub

private lemma strictMonoOn_catenoidH_left {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (catenoidH n) (Set.Icc 1 ((catenoidU0 n) ^ 2)) := by
  set z0 := (catenoidU0 n) ^ 2
  have hz0_gt : 1 < z0 := by nlinarith [catenoidU0_gt_one hn]
  have hz0_pow : z0 ^ (n - 1) = (n : ℝ) := by
    have : z0 ^ (n - 1) = (catenoidU0 n) ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [this, catenoidU0_pow_eq hn]
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 z0) ?_ ?_
  · intro z hz
    exact (hasDerivAt_catenoidH hn (lt_of_lt_of_le zero_lt_one hz.1)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hzpos : 0 < z := lt_trans zero_lt_one hz.1
    rw [(hasDerivAt_catenoidH hn hzpos).deriv]
    have hlt : z ^ (n - 1) < (n : ℝ) := by
      rw [← hz0_pow]
      exact pow_lt_pow_left₀ hz.2 hzpos.le (by omega)
    exact div_pos (by linarith) (pow_pos hzpos _)

private lemma strictAntiOn_catenoidH_right {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (catenoidH n) (Set.Ici ((catenoidU0 n) ^ 2)) := by
  set z0 := (catenoidU0 n) ^ 2
  have hz0_gt : 1 < z0 := by nlinarith [catenoidU0_gt_one hn]
  have hz0_pow : z0 ^ (n - 1) = (n : ℝ) := by
    have : z0 ^ (n - 1) = (catenoidU0 n) ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [this, catenoidU0_pow_eq hn]
  refine strictAntiOn_of_deriv_neg (convex_Ici z0) ?_ ?_
  · intro z hz
    exact (hasDerivAt_catenoidH hn (lt_of_lt_of_le (lt_trans zero_lt_one hz0_gt) hz)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hzpos : 0 < z := lt_trans (lt_trans zero_lt_one hz0_gt) hz
    rw [(hasDerivAt_catenoidH hn hzpos).deriv]
    have hgt : (n : ℝ) < z ^ (n - 1) := by
      rw [← hz0_pow]
      exact pow_lt_pow_left₀ hz (lt_trans zero_lt_one hz0_gt).le (by omega)
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hzpos _)

private lemma sinh_div_gt_sinh {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Real.sinh s < Real.sinh ((n : ℝ) * s) / (n : ℝ) := by
  set φ : ℝ → ℝ := fun t => Real.sinh ((n : ℝ) * t) / (n : ℝ) - Real.sinh t
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hderiv : ∀ t : ℝ, HasDerivAt φ (Real.cosh ((n : ℝ) * t) - Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.sinh ((n : ℝ) * x))
        (Real.cosh ((n : ℝ) * t) * (n : ℝ)) t := by
      have h := (Real.hasDerivAt_sinh ((n : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun x : ℝ => Real.sinh ((n : ℝ) * x) / (n : ℝ))
        (Real.cosh ((n : ℝ) * t)) t := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h := h1.div_const (n : ℝ)
      have hd_eq : Real.cosh ((n : ℝ) * t) * (n : ℝ) / (n : ℝ) = Real.cosh ((n : ℝ) * t) :=
        mul_div_cancel_right₀ _ hn0
      simpa [Pi.div_def, hd_eq] using h
    simpa [φ, Pi.sub_def] using h2.sub (Real.hasDerivAt_sinh t)
  have hmono : StrictMonoOn φ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hnt : t < (n : ℝ) * t := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have ht0 : 0 < t := ht
      nlinarith
    have hcosh : Real.cosh t < Real.cosh ((n : ℝ) * t) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have he : Real.exp t < Real.exp ((n : ℝ) * t) := Real.exp_lt_exp.mpr hnt
      have he1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have he2 : 1 < Real.exp ((n : ℝ) * t) := lt_trans he1 he
      have hprod : 1 < Real.exp t * Real.exp ((n : ℝ) * t) := by nlinarith
      rw [Real.exp_neg, Real.exp_neg]
      have hdiff : (Real.exp ((n : ℝ) * t) + (Real.exp ((n : ℝ) * t))⁻¹) -
          (Real.exp t + (Real.exp t)⁻¹) =
          (Real.exp ((n : ℝ) * t) - Real.exp t) *
            (1 - (Real.exp t * Real.exp ((n : ℝ) * t))⁻¹) := by
        field_simp [(Real.exp_pos t).ne', (Real.exp_pos ((n : ℝ) * t)).ne']
        ring
      have hinv : (Real.exp t * Real.exp ((n : ℝ) * t))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ hprod
      have hpos : 0 < (Real.exp ((n : ℝ) * t) - Real.exp t) *
          (1 - (Real.exp t * Real.exp ((n : ℝ) * t))⁻¹) :=
        mul_pos (by linarith) (by linarith)
      linarith
    linarith
  have := hmono le_rfl hs.le hs
  rw [hφ0] at this
  dsimp [φ] at this
  linarith

private lemma catenoidH_asym {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    catenoidH n ((catenoidU0 n) ^ 2 * Real.exp (-s)) <
      catenoidH n ((catenoidU0 n) ^ 2 * Real.exp s) := by
  set z0 := (catenoidU0 n) ^ 2
  have hz0_pos : 0 < z0 := pow_pos (catenoidU0_pos hn) 2
  have hz0_pow : z0 ^ (n - 1) = (n : ℝ) := by
    have : z0 ^ (n - 1) = (catenoidU0 n) ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [this, catenoidU0_pow_eq hn]
  have hz0_n : z0 ^ n = (n : ℝ) * z0 := by
    have : n = n - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ, hz0_pow]
  have hdiff : catenoidH n (z0 * Real.exp s) - catenoidH n (z0 * Real.exp (-s)) =
      2 * z0⁻¹ * (Real.sinh ((n : ℝ) * s) / (n : ℝ) - Real.sinh s) := by
    unfold catenoidH
    rw [mul_pow, mul_pow, hz0_n, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [Real.sinh_eq, Real.sinh_eq]
    have hns : (n : ℝ) * (-s) = -((n : ℝ) * s) := by ring
    rw [hns, Real.exp_neg, Real.exp_neg]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hz0_pos.ne', hn0, (Real.exp_pos s).ne', (Real.exp_pos ((n : ℝ) * s)).ne']
    ring
  have hpos : 0 < 2 * z0⁻¹ * (Real.sinh ((n : ℝ) * s) / (n : ℝ) - Real.sinh s) :=
    mul_pos (mul_pos two_pos (inv_pos.mpr hz0_pos)) (sub_pos.mpr (sinh_div_gt_sinh hn hs))
  linarith

private lemma asym_product_gt_n {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : ℝ}
    (hu₁ : 1 < u₁) (h1 : u₁ < catenoidU0 n) (h2 : catenoidU0 n < u₂)
    (hg : catenoidG n u₁ = catenoidG n u₂) :
    (n : ℝ) < u₁ ^ (n - 1) * u₂ ^ (n - 1) := by
  set z0 := (catenoidU0 n) ^ 2
  set z1 := u₁ ^ 2
  set z2 := u₂ ^ 2
  have hz1_pos : 0 < z1 := pow_pos (lt_trans zero_lt_one hu₁) 2
  have hz0_pos : 0 < z0 := pow_pos (catenoidU0_pos hn) 2
  have hz1_lt : z1 < z0 := by nlinarith [lt_trans zero_lt_one hu₁]
  have hz0_lt : z0 < z2 := by nlinarith [catenoidU0_pos hn]
  set s := Real.log (z0 / z1)
  have hs : 0 < s := Real.log_pos (by rw [one_lt_div hz1_pos]; exact hz1_lt)
  have hexp_neg : z0 * Real.exp (-s) = z1 := by
    rw [Real.exp_neg, Real.exp_log (div_pos hz0_pos hz1_pos)]
    field_simp [hz0_pos.ne', hz1_pos.ne']
  have hexp_pos : z0 * Real.exp s = z0 ^ 2 / z1 := by
    rw [Real.exp_log (div_pos hz0_pos hz1_pos)]
    ring
  have hH_eq : catenoidH n z1 = catenoidH n z2 := by
    rw [← catenoidG_sq_eq_catenoidH hn hu₁, ← catenoidG_sq_eq_catenoidH hn (lt_trans (catenoidU0_gt_one hn) h2), hg]
  have hH_lt : catenoidH n z2 < catenoidH n (z0 ^ 2 / z1) := by
    rw [← hH_eq, ← hexp_pos, ← hexp_neg]
    exact catenoidH_asym hn hs
  have hz_lt : z0 ^ 2 / z1 < z2 := by
    by_contra hle
    push Not at hle
    have hmem1 : z0 ≤ z2 := hz0_lt.le
    have hmem2 : z0 ≤ z0 ^ 2 / z1 := by
      rw [le_div_iff₀ hz1_pos]; nlinarith
    have hge : catenoidH n (z0 ^ 2 / z1) ≤ catenoidH n z2 := by
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [hEq]
      · exact (strictAntiOn_catenoidH_right hn hmem1 hmem2 hLt).le
    linarith
  have hz12 : z0 ^ 2 < z1 * z2 := by
    rwa [div_lt_iff₀ hz1_pos, mul_comm] at hz_lt
  have hprod : (catenoidU0 n) ^ 2 < u₁ * u₂ := by
    have hsq : ((catenoidU0 n) ^ 2) ^ 2 < (u₁ * u₂) ^ 2 := by
      dsimp [z0, z1, z2] at hz12; nlinarith
    nlinarith [mul_pos (lt_trans zero_lt_one hu₁) (lt_trans (catenoidU0_pos hn) h2),
      pow_pos (catenoidU0_pos hn) 2]
  have hpow : ((catenoidU0 n) ^ 2) ^ (n - 1) < (u₁ * u₂) ^ (n - 1) :=
    pow_lt_pow_left₀ hprod (pow_pos (catenoidU0_pos hn) 2).le (by omega)
  have hlhs : ((catenoidU0 n) ^ 2) ^ (n - 1) = (n : ℝ) := by
    rw [← pow_mul]
    have : 2 * (n - 1) = 2 * n - 2 := by omega
    rw [this, catenoidU0_pow_eq hn]
  rwa [hlhs, mul_pow] at hpow

/-- Right-branch partner `ψ(u₁) ≥ u₀` solving `h_n(ψ(u₁)^2) = h_n(u₁^2)`. -/
private def catenoidPartner (n : ℕ) (u₁ : ℝ) : ℝ :=
  Real.sqrt (Function.invFunOn (catenoidH n) (Set.Ici ((catenoidU0 n) ^ 2)) (catenoidH n (u₁ ^ 2)))

private lemma catenoidH_surj_right {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 < c) (hcle : c ≤ catenoidH n ((catenoidU0 n) ^ 2)) :
    ∃ z : ℝ, (catenoidU0 n) ^ 2 ≤ z ∧ catenoidH n z = c := by
  set z0 := (catenoidU0 n) ^ 2
  set z_hi := max z0 (2 / c)
  have hz0_le : z0 ≤ z_hi := le_max_left _ _
  have hzhi_pos : 0 < z_hi := lt_of_lt_of_le (pow_pos (catenoidU0_pos hn) 2) hz0_le
  have hH_hi : catenoidH n z_hi ≤ c := by
    unfold catenoidH
    have h1 : z_hi⁻¹ ≤ c / 2 := by
      have hle : 2 / c ≤ z_hi := le_max_right _ _
      rw [inv_le_comm₀ hzhi_pos (by positivity)]
      simpa [div_eq_mul_inv] using hle
    have h2 : 0 < (z_hi ^ n)⁻¹ := inv_pos.mpr (pow_pos hzhi_pos n)
    linarith
  have hcont : ContinuousOn (catenoidH n) (Set.Icc z0 z_hi) := fun z hz =>
    (hasDerivAt_catenoidH hn (lt_of_lt_of_le (pow_pos (catenoidU0_pos hn) 2) hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hzIcc, hHz⟩ := intermediate_value_Icc' hz0_le hcont ⟨hH_hi, hcle⟩
  exact ⟨z, hzIcc.1, hHz⟩

private lemma catenoidPartner_spec {n : ℕ} (hn : 2 ≤ n) {u₁ : ℝ}
    (hu₁ : 1 < u₁) (hle : u₁ ≤ catenoidU0 n) :
    catenoidU0 n ≤ catenoidPartner n u₁ ∧
      catenoidH n ((catenoidPartner n u₁) ^ 2) = catenoidH n (u₁ ^ 2) := by
  set z0 := (catenoidU0 n) ^ 2
  have hz1_gt : 1 < u₁ ^ 2 := by nlinarith
  have hz1_le : u₁ ^ 2 ≤ z0 := by nlinarith [lt_trans zero_lt_one hu₁]
  have hH_pos : 0 < catenoidH n (u₁ ^ 2) := by
    have hH1 : catenoidH n 1 = 0 := by unfold catenoidH; simp
    rw [← hH1]
    exact strictMonoOn_catenoidH_left hn ⟨le_rfl, (by nlinarith [catenoidU0_gt_one hn])⟩
      ⟨hz1_gt.le, hz1_le⟩ hz1_gt
  have hH_le : catenoidH n (u₁ ^ 2) ≤ catenoidH n z0 := by
    rcases eq_or_lt_of_le hz1_le with hEq | hLt
    · rw [hEq]
    · exact (strictMonoOn_catenoidH_left hn ⟨hz1_gt.le, hz1_le⟩
        ⟨by nlinarith [catenoidU0_gt_one hn], le_rfl⟩ hLt).le
  obtain ⟨z, hz_ge, hHz⟩ := catenoidH_surj_right hn hH_pos hH_le
  have hmem : catenoidH n (u₁ ^ 2) ∈ catenoidH n '' Set.Ici z0 := ⟨z, hz_ge, hHz⟩
  set w := Function.invFunOn (catenoidH n) (Set.Ici z0) (catenoidH n (u₁ ^ 2))
  have hw_ge : z0 ≤ w := Function.invFunOn_mem hmem
  have hw_eq : catenoidH n w = catenoidH n (u₁ ^ 2) := Function.invFunOn_eq hmem
  have hw_nonneg : 0 ≤ w := le_trans (pow_nonneg (catenoidU0_pos hn).le 2) hw_ge
  refine ⟨?_, ?_⟩
  · unfold catenoidPartner
    rw [Real.le_sqrt (catenoidU0_pos hn).le hw_nonneg]
    exact hw_ge
  · unfold catenoidPartner
    rw [Real.sq_sqrt hw_nonneg]
    exact hw_eq

private lemma catenoidPartner_eq_of_eq {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : ℝ}
    (hu₁ : 1 < u₁) (hle : u₁ ≤ catenoidU0 n) (hu₂ : catenoidU0 n ≤ u₂)
    (hH : catenoidH n (u₂ ^ 2) = catenoidH n (u₁ ^ 2)) :
    catenoidPartner n u₁ = u₂ := by
  have ⟨hge, hHeq⟩ := catenoidPartner_spec hn hu₁ hle
  have hsq : (catenoidPartner n u₁) ^ 2 = u₂ ^ 2 := by
    refine (strictAntiOn_catenoidH_right hn).injOn ?_ ?_ (hHeq.trans hH.symm)
    · exact pow_le_pow_left₀ (catenoidU0_pos hn).le hge 2
    · exact pow_le_pow_left₀ (catenoidU0_pos hn).le hu₂ 2
  have hp_pos : 0 ≤ catenoidPartner n u₁ := le_trans (catenoidU0_pos hn).le hge
  have hu2_pos : 0 ≤ u₂ := le_trans (catenoidU0_pos hn).le hu₂
  nlinarith

private lemma catenoidPartner_u0 {n : ℕ} (hn : 2 ≤ n) :
    catenoidPartner n (catenoidU0 n) = catenoidU0 n :=
  catenoidPartner_eq_of_eq hn (catenoidU0_gt_one hn) le_rfl le_rfl rfl

private lemma catenoidPartner_gt_u0 {n : ℕ} (hn : 2 ≤ n) {u₁ : ℝ}
    (hu₁ : 1 < u₁) (hlt : u₁ < catenoidU0 n) :
    catenoidU0 n < catenoidPartner n u₁ := by
  have ⟨hge, hH⟩ := catenoidPartner_spec hn hu₁ hlt.le
  rcases eq_or_lt_of_le hge with hEq | hGt
  · exfalso
    rw [← hEq] at hH
    have hltH : catenoidH n (u₁ ^ 2) < catenoidH n ((catenoidU0 n) ^ 2) :=
      strictMonoOn_catenoidH_left hn ⟨by nlinarith, by nlinarith [lt_trans zero_lt_one hu₁]⟩
        ⟨by nlinarith [catenoidU0_gt_one hn], le_rfl⟩ (by nlinarith [lt_trans zero_lt_one hu₁])
    linarith
  · exact hGt

private lemma continuousWithinAt_catenoidPartner {n : ℕ} (hn : 2 ≤ n) {u₁ : ℝ}
    (hu₁ : 1 < u₁) (hle : u₁ ≤ catenoidU0 n) :
    ContinuousWithinAt (catenoidPartner n) (Set.Ioc 1 (catenoidU0 n)) u₁ := by
  -- Use ε-δ directly from strict monotonicity of catenoidH on [z₀, ∞)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set p := catenoidPartner n u₁
  have ⟨hp_ge, hp_H⟩ := catenoidPartner_spec hn hu₁ hle
  have hp_pos : 0 < p := lt_of_lt_of_le (catenoidU0_pos hn) hp_ge
  set z0 := (catenoidU0 n) ^ 2
  have hH_cont : ContinuousAt (fun u : ℝ => catenoidH n (u ^ 2)) u₁ :=
    ContinuousAt.comp (g := catenoidH n) (f := fun u : ℝ => u ^ 2)
      (hasDerivAt_catenoidH hn (pow_pos (lt_trans zero_lt_one hu₁) 2)).continuousAt
      (continuous_pow 2).continuousAt
  -- Upper bound on p + ε/2
  set p_hi := p + ε / 2
  have hhi_gt : p < p_hi := by dsimp [p_hi]; linarith
  have hH_hi_lt : catenoidH n (p_hi ^ 2) < catenoidH n (u₁ ^ 2) := by
    rw [← hp_H]
    exact strictAntiOn_catenoidH_right hn
      (pow_le_pow_left₀ (catenoidU0_pos hn).le hp_ge 2)
      (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hp_ge hhi_gt.le) 2)
      (by nlinarith)
  by_cases hEq : p = catenoidU0 n
  · -- At u₁ = u₀ (so p = u₀), we only need upper bound p_hi since catenoidPartner ≥ u₀
    have hη : 0 < catenoidH n (u₁ ^ 2) - catenoidH n (p_hi ^ 2) := sub_pos.mpr hH_hi_lt
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hH_cont _ hη
    refine ⟨δ, hδ, fun v hv hdist => ?_⟩
    have ⟨hv_ge, hv_H⟩ := catenoidPartner_spec hn hv.1 hv.2
    have hH_diff : |catenoidH n (v ^ 2) - catenoidH n (u₁ ^ 2)| <
        catenoidH n (u₁ ^ 2) - catenoidH n (p_hi ^ 2) := hδ_prop hdist
    have hH_gt : catenoidH n (p_hi ^ 2) < catenoidH n ((catenoidPartner n v) ^ 2) := by
      rw [hv_H]; linarith [(abs_lt.mp hH_diff).1]
    have hv_lt : catenoidPartner n v < p_hi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hEq2 | hLt2
      · rw [← hEq2] at hH_gt; exact lt_irrefl _ hH_gt
      · have hanti := strictAntiOn_catenoidH_right hn
          (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hp_ge hhi_gt.le) 2)
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hv_ge 2)
          (by nlinarith [hp_pos])
        linarith
    rw [Real.dist_eq, abs_lt]
    have hphi : p_hi = p + ε / 2 := rfl
    constructor <;> linarith [hEq, hv_ge, hv_lt, hphi]
  · -- Strict interior p > u₀: bound from both p_lo = max u₀ (p - ε/2) and p_hi
    have hp_gt : catenoidU0 n < p := lt_of_le_of_ne hp_ge (Ne.symm hEq)
    set p_lo := max (catenoidU0 n) (p - ε / 2)
    have hlo_ge : catenoidU0 n ≤ p_lo := le_max_left _ _
    have hlo_lt : p_lo < p := max_lt hp_gt (by linarith)
    have hH_lo_gt : catenoidH n (u₁ ^ 2) < catenoidH n (p_lo ^ 2) := by
      rw [← hp_H]
      exact strictAntiOn_catenoidH_right hn
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hlo_ge 2)
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hp_ge 2)
        (by nlinarith [lt_of_lt_of_le (catenoidU0_pos hn) hlo_ge])
    set η := min (catenoidH n (u₁ ^ 2) - catenoidH n (p_hi ^ 2))
                 (catenoidH n (p_lo ^ 2) - catenoidH n (u₁ ^ 2))
    have hη : 0 < η := lt_min (sub_pos.mpr hH_hi_lt) (sub_pos.mpr hH_lo_gt)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hH_cont _ hη
    refine ⟨δ, hδ, fun v hv hdist => ?_⟩
    have ⟨hv_ge, hv_H⟩ := catenoidPartner_spec hn hv.1 hv.2
    have hH_diff := abs_lt.mp (hδ_prop hdist)
    have hH_gt : catenoidH n (p_hi ^ 2) < catenoidH n ((catenoidPartner n v) ^ 2) := by
      rw [hv_H]; linarith [min_le_left (catenoidH n (u₁ ^ 2) - catenoidH n (p_hi ^ 2))
        (catenoidH n (p_lo ^ 2) - catenoidH n (u₁ ^ 2)), hH_diff.1]
    have hH_lt : catenoidH n ((catenoidPartner n v) ^ 2) < catenoidH n (p_lo ^ 2) := by
      rw [hv_H]; linarith [min_le_right (catenoidH n (u₁ ^ 2) - catenoidH n (p_hi ^ 2))
        (catenoidH n (p_lo ^ 2) - catenoidH n (u₁ ^ 2)), hH_diff.2]
    have hv_lt : catenoidPartner n v < p_hi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hEq2 | hLt2
      · rw [← hEq2] at hH_gt; exact lt_irrefl _ hH_gt
      · have hanti := strictAntiOn_catenoidH_right hn
          (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hp_ge hhi_gt.le) 2)
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hv_ge 2) (by nlinarith [hp_pos])
        linarith
    have hv_gt : p_lo < catenoidPartner n v := by
      by_contra hle2
      push Not at hle2
      rcases eq_or_lt_of_le hle2 with hEq2 | hLt2
      · rw [hEq2] at hH_lt; exact lt_irrefl _ hH_lt
      · have hanti := strictAntiOn_catenoidH_right hn
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hv_ge 2)
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hlo_ge 2)
          (by nlinarith [lt_of_lt_of_le (catenoidU0_pos hn) hv_ge])
        linarith
    rw [Real.dist_eq, abs_lt]
    have hlo_sub : p - ε / 2 ≤ p_lo := le_max_right _ _
    have hphi : p_hi = p + ε / 2 := rfl
    constructor <;> linarith [hv_gt, hv_lt, hlo_sub, hphi]

private lemma hasDerivAt_catenoidPartner {n : ℕ} (hn : 2 ≤ n) {u₁ : ℝ}
    (hu₁ : 1 < u₁) (hlt : u₁ < catenoidU0 n) :
    HasDerivAt (catenoidPartner n)
      ((((n : ℝ) - u₁ ^ (2 * n - 2)) / u₁ ^ (2 * n + 1)) /
        (((n : ℝ) - (catenoidPartner n u₁) ^ (2 * n - 2)) / (catenoidPartner n u₁) ^ (2 * n + 1)))
      u₁ := by
  set p := catenoidPartner n u₁
  have hp_gt : catenoidU0 n < p := catenoidPartner_gt_u0 hn hu₁ hlt
  have hu1_pos : 0 < u₁ := lt_trans zero_lt_one hu₁
  have hp_pos : 0 < p := lt_trans (catenoidU0_pos hn) hp_gt
  -- First show `f(u) = catenoidH n (u^2)` has explicit derivative
  have hH_sq_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x : ℝ => catenoidH n (x ^ 2))
        (2 * ((n : ℝ) - u ^ (2 * n - 2)) / u ^ (2 * n + 1)) u := by
    intro u hu
    have h1 := HasDerivAt.comp (h₂ := catenoidH n) (h := fun x : ℝ => x ^ 2) u
      (hasDerivAt_catenoidH hn (pow_pos hu 2)) (hasDerivAt_pow 2 u)
    have h1' : HasDerivAt (fun x : ℝ => catenoidH n (x ^ 2))
        ((((n : ℝ) - (u ^ 2) ^ (n - 1)) / (u ^ 2) ^ (n + 1)) * (2 * u)) u := by
      simpa [Function.comp_def] using h1
    have heq : (((n : ℝ) - (u ^ 2) ^ (n - 1)) / (u ^ 2) ^ (n + 1)) * (2 * u) =
        2 * ((n : ℝ) - u ^ (2 * n - 2)) / u ^ (2 * n + 1) := by
      have h2n2 : (u ^ 2) ^ (n - 1) = u ^ (2 * n - 2) := by
        rw [← pow_mul]; congr 1; omega
      have h2n1 : (u ^ 2) ^ (n + 1) = u ^ (2 * n + 1) * u := by
        rw [← pow_mul, ← pow_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      rw [h2n2, h2n1]
      field_simp [hu.ne']
    rwa [heq] at h1'
  set f : ℝ → ℝ := fun x => catenoidH n (x ^ 2)
  set g : ℝ → ℝ := fun c => Real.sqrt (Function.invFunOn (catenoidH n) (Set.Ici ((catenoidU0 n) ^ 2)) c)
  have hf_u1 := hH_sq_deriv u₁ hu1_pos
  have hf_p := hH_sq_deriv p hp_pos
  have hfp_ne : 2 * ((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1) ≠ 0 := by
    have hgt : (n : ℝ) < p ^ (2 * n - 2) := by
      rw [← catenoidU0_pow_eq hn]
      exact pow_lt_pow_left₀ hp_gt (catenoidU0_pos hn).le (by omega)
    exact div_ne_zero (by linarith) (pow_pos hp_pos _).ne'
  have hc_pos : 0 < f u₁ := by
    have hH1 : catenoidH n 1 = 0 := by unfold catenoidH; simp
    rw [← hH1]
    exact strictMonoOn_catenoidH_left hn ⟨le_rfl, by nlinarith [catenoidU0_gt_one hn]⟩
      ⟨by nlinarith, by nlinarith [hu1_pos, catenoidU0_gt_one hn]⟩ (by nlinarith)
  have hc_lt : f u₁ < catenoidH n ((catenoidU0 n) ^ 2) :=
    strictMonoOn_catenoidH_left hn ⟨by nlinarith, by nlinarith [hu1_pos, catenoidU0_gt_one hn]⟩
      ⟨by nlinarith [catenoidU0_gt_one hn], le_rfl⟩ (by nlinarith [hu1_pos, catenoidU0_gt_one hn])
  have hfg : ∀ᶠ y in 𝓝 (f u₁), f (g y) = y := by
    filter_upwards [Ioo_mem_nhds hc_pos hc_lt] with y hy
    obtain ⟨z, hz_ge, hHz⟩ := catenoidH_surj_right hn hy.1 hy.2.le
    have hmem : y ∈ catenoidH n '' Set.Ici ((catenoidU0 n) ^ 2) := ⟨z, hz_ge, hHz⟩
    have hw_ge := Function.invFunOn_mem hmem
    have hw_nn : 0 ≤ Function.invFunOn (catenoidH n) (Set.Ici ((catenoidU0 n) ^ 2)) y :=
      le_trans (pow_nonneg (catenoidU0_pos hn).le 2) hw_ge
    dsimp [f, g]
    rw [Real.sq_sqrt hw_nn]
    exact Function.invFunOn_eq hmem
  have hg_cont : ContinuousAt g (f u₁) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set p_hi := p + ε / 2
    set p_lo := max (catenoidU0 n) (p - ε / 2)
    have hlo_ge : catenoidU0 n ≤ p_lo := le_max_left _ _
    have hlo_lt : p_lo < p := max_lt hp_gt (by linarith)
    have hhi_gt : p < p_hi := by dsimp [p_hi]; linarith
    have hp_H : f p = f u₁ := (catenoidPartner_spec hn hu₁ hlt.le).2
    have hH_hi_lt : f p_hi < f u₁ := by
      rw [← hp_H]
      exact strictAntiOn_catenoidH_right hn
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hp_gt.le 2)
        (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hp_gt.le hhi_gt.le) 2)
        (by nlinarith)
    have hH_lo_gt : f u₁ < f p_lo := by
      rw [← hp_H]
      exact strictAntiOn_catenoidH_right hn
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hlo_ge 2)
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hp_gt.le 2)
        (by nlinarith [lt_of_lt_of_le (catenoidU0_pos hn) hlo_ge])
    set δ1 := min (f u₁ - f p_hi) (f p_lo - f u₁)
    set δ2 := min (f u₁) (catenoidH n ((catenoidU0 n) ^ 2) - f u₁)
    set δ := min δ1 δ2
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hH_hi_lt) (sub_pos.mpr hH_lo_gt))
      (lt_min hc_pos (sub_pos.mpr hc_lt))
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    have hδ_le1 : δ ≤ f u₁ - f p_hi := le_trans (min_le_left δ1 δ2) (min_le_left _ _)
    have hδ_le2 : δ ≤ f p_lo - f u₁ := le_trans (min_le_left δ1 δ2) (min_le_right _ _)
    have hδ_le3 : δ ≤ f u₁ := le_trans (min_le_right δ1 δ2) (min_le_left _ _)
    have hδ_le4 : δ ≤ catenoidH n ((catenoidU0 n) ^ 2) - f u₁ := le_trans (min_le_right δ1 δ2) (min_le_right _ _)
    have h1 : f p_hi < y := by linarith
    have h2 : y < f p_lo := by linarith
    have hy0 : 0 < y := by linarith
    have hyle : y ≤ catenoidH n ((catenoidU0 n) ^ 2) := by linarith
    obtain ⟨z, hz_ge, hHz⟩ := catenoidH_surj_right hn hy0 hyle
    have hmem : y ∈ catenoidH n '' Set.Ici ((catenoidU0 n) ^ 2) := ⟨z, hz_ge, hHz⟩
    have hw_ge := Function.invFunOn_mem hmem
    have hw_nn : 0 ≤ Function.invFunOn (catenoidH n) (Set.Ici ((catenoidU0 n) ^ 2)) y :=
      le_trans (pow_nonneg (catenoidU0_pos hn).le 2) hw_ge
    have hgy_ge : catenoidU0 n ≤ g y := by
      dsimp [g]; rw [Real.le_sqrt (catenoidU0_pos hn).le hw_nn]; exact hw_ge
    have hfgy : f (g y) = y := by
      dsimp [f, g]; rw [Real.sq_sqrt hw_nn]; exact Function.invFunOn_eq hmem
    have hgy_lt : g y < p_hi := by
      by_contra hge2; push Not at hge2
      rcases eq_or_lt_of_le hge2 with hEq2 | hLt2
      · rw [← hEq2] at hfgy; linarith
      · have := strictAntiOn_catenoidH_right hn
          (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hp_gt.le hhi_gt.le) 2)
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hgy_ge 2) (by nlinarith)
        dsimp [f] at hfgy h1; linarith
    have hgy_gt : p_lo < g y := by
      by_contra hle2; push Not at hle2
      rcases eq_or_lt_of_le hle2 with hEq2 | hLt2
      · rw [hEq2] at hfgy; linarith
      · have := strictAntiOn_catenoidH_right hn
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hgy_ge 2)
          (pow_le_pow_left₀ (catenoidU0_pos hn).le hlo_ge 2)
          (by nlinarith [lt_of_lt_of_le (catenoidU0_pos hn) hgy_ge])
        dsimp [f] at hfgy h2; linarith
    rw [Real.dist_eq, abs_lt]
    have hlo_sub : p - ε / 2 ≤ p_lo := le_max_right _ _
    have hphi : p_hi = p + ε / 2 := rfl
    have hgf : g (f u₁) = p := rfl
    constructor <;> linarith [hgy_gt, hgy_lt, hlo_sub, hphi, hgf]
  have hg_deriv : HasDerivAt g (2 * ((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1))⁻¹ (f u₁) :=
    hf_p.of_local_left_inverse hg_cont hfp_ne hfg
  have hcomp : HasDerivAt (catenoidPartner n)
      ((2 * ((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1))⁻¹ *
        (2 * ((n : ℝ) - u₁ ^ (2 * n - 2)) / u₁ ^ (2 * n + 1))) u₁ :=
    hg_deriv.comp u₁ hf_u1
  have hd_eq : (2 * ((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1))⁻¹ *
        (2 * ((n : ℝ) - u₁ ^ (2 * n - 2)) / u₁ ^ (2 * n + 1)) =
      (((n : ℝ) - u₁ ^ (2 * n - 2)) / u₁ ^ (2 * n + 1)) /
        (((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1)) := by
    field_simp
  rwa [hd_eq] at hcomp

private lemma asym_collar_F_sum_neg {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : ℝ}
    (hu₁ : 1 < u₁) (h1 : u₁ < catenoidU0 n) (h2 : catenoidU0 n < u₂)
    (hg : catenoidG n u₁ = catenoidG n u₂) :
    catenoidF n u₁ + catenoidF n u₂ < 0 := by
  set L : ℝ → ℝ := fun u => catenoidF n u + catenoidF n (catenoidPartner n u)
  have hu2_eq : catenoidPartner n u₁ = u₂ := by
    refine catenoidPartner_eq_of_eq hn hu₁ h1.le h2.le ?_
    rw [← catenoidG_sq_eq_catenoidH hn (lt_trans (catenoidU0_gt_one hn) h2),
        ← catenoidG_sq_eq_catenoidH hn hu₁, hg]
  have hcont : ContinuousOn L (Set.Icc u₁ (catenoidU0 n)) := by
    intro u hu
    have hu_gt : 1 < u := lt_of_lt_of_le hu₁ hu.1
    have hF1 : ContinuousWithinAt (catenoidF n) (Set.Icc u₁ (catenoidU0 n)) u :=
      ((hasDerivAt_catenoidF hn hu_gt).continuousAt).continuousWithinAt
    have hP : ContinuousWithinAt (catenoidPartner n) (Set.Icc u₁ (catenoidU0 n)) u :=
      (continuousWithinAt_catenoidPartner hn hu_gt hu.2).mono
        (fun v hv => ⟨lt_of_lt_of_le hu₁ hv.1, hv.2⟩)
    have hp_gt : 1 < catenoidPartner n u :=
      lt_of_lt_of_le (catenoidU0_gt_one hn) (catenoidPartner_spec hn hu_gt hu.2).1
    have hF2 : ContinuousWithinAt (fun x => catenoidF n (catenoidPartner n x))
        (Set.Icc u₁ (catenoidU0 n)) u :=
      ((hasDerivAt_catenoidF hn hp_gt).continuousAt).comp_continuousWithinAt hP
    exact hF1.add hF2
  have hmono : StrictMonoOn L (Set.Icc u₁ (catenoidU0 n)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u₁ (catenoidU0 n)) hcont ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_gt : 1 < u := lt_trans hu₁ hu.1
    set p := catenoidPartner n u
    have hp_gt : catenoidU0 n < p := catenoidPartner_gt_u0 hn hu_gt hu.2
    have hp_gt1 : 1 < p := lt_trans (catenoidU0_gt_one hn) hp_gt
    have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt
    have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt1
    have hdF1 := hasDerivAt_catenoidF hn hu_gt
    have hdF2 := (hasDerivAt_catenoidF hn hp_gt1).comp u (hasDerivAt_catenoidPartner hn hu_gt hu.2)
    have hdL : HasDerivAt L
        (((n : ℝ) - 1) * u ^ (2 * n - 2) /
          ((u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) +
        (((n : ℝ) - 1) * p ^ (2 * n - 2) /
          ((p ^ (2 * n - 2) - 1) * Real.sqrt (p ^ (2 * n - 2) - 1))) *
          ((((n : ℝ) - u ^ (2 * n - 2)) / u ^ (2 * n + 1)) /
            (((n : ℝ) - p ^ (2 * n - 2)) / p ^ (2 * n + 1)))) u := by
      simpa [L, Function.comp_def, Pi.add_def] using hdF1.add hdF2
    rw [hdL.deriv]
    -- Show L'(u) > 0 via the exact identity from fold_stability.tex:192-193
    have hG_eq : catenoidG n u = catenoidG n p := by
      have hH := (catenoidPartner_spec hn hu_gt hu.2.le).2
      have hsq : (catenoidG n u) ^ 2 = (catenoidG n p) ^ 2 := by
        rw [catenoidG_sq_eq_catenoidH hn hu_gt, catenoidG_sq_eq_catenoidH hn hp_gt1, hH]
      have hGu : 0 ≤ catenoidG n u := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hu_pos.le n)
      have hGp : 0 ≤ catenoidG n p := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hp_pos.le n)
      nlinarith
    have hprod : (n : ℝ) < u ^ (n - 1) * p ^ (n - 1) :=
      asym_product_gt_n hn hu_gt hu.2 hp_gt hG_eq
    set c := catenoidG n u
    have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr (pow_sub_one_pos hn hu_gt)) (pow_pos hu_pos n)
    have hs1 : Real.sqrt (u ^ (2 * n - 2) - 1) = c * u ^ n := by
      dsimp [c, catenoidG]; field_simp [(pow_pos hu_pos n).ne']
    have hs2 : Real.sqrt (p ^ (2 * n - 2) - 1) = c * p ^ n := by
      have : c = catenoidG n p := hG_eq
      rw [this]; unfold catenoidG; field_simp [(pow_pos hp_pos n).ne']
    have hsub1 : u ^ (2 * n - 2) - 1 = c ^ 2 * u ^ (2 * n) := by
      have := congrArg (fun x => x ^ 2) hs1
      rw [Real.sq_sqrt (pow_sub_one_pos hn hu_gt).le, mul_pow, ← pow_mul, mul_comm n 2] at this
      exact this
    have hsub2 : p ^ (2 * n - 2) - 1 = c ^ 2 * p ^ (2 * n) := by
      have := congrArg (fun x => x ^ 2) hs2
      rw [Real.sq_sqrt (pow_sub_one_pos hn hp_gt1).le, mul_pow, ← pow_mul, mul_comm n 2] at this
      exact this
    set y1 := u ^ (n - 1)
    set y2 := p ^ (n - 1)
    have hy1_sq : u ^ (2 * n - 2) = y1 ^ 2 := by
      dsimp [y1]; rw [← pow_mul]; congr 1; omega
    have hy2_sq : p ^ (2 * n - 2) = y2 ^ 2 := by
      dsimp [y2]; rw [← pow_mul]; congr 1; omega
    have hy1_lt : y1 ^ 2 < (n : ℝ) := by
      rw [← hy1_sq, ← catenoidU0_pow_eq hn]
      exact pow_lt_pow_left₀ hu.2 hu_pos.le (by omega)
    have hy2_gt : (n : ℝ) < y2 ^ 2 := by
      rw [← hy2_sq, ← catenoidU0_pow_eq hn]
      exact pow_lt_pow_left₀ hp_gt (catenoidU0_pos hn).le (by omega)
    have hterm1' : ((n : ℝ) - 1) * u ^ (2 * n - 2) /
        ((u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) =
        (((n : ℝ) - 1) / c ^ 3) * (y1 / u ^ (2 * n + 1)) := by
      rw [hs1, hsub1]
      have hexp : u ^ (2 * n - 2) * u ^ (2 * n + 1) = u ^ (2 * n) * u ^ n * y1 := by
        dsimp [y1]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hpos1 : c ^ 2 * u ^ (2 * n) * (c * u ^ n) ≠ 0 := by positivity
      field_simp [hc_pos.ne', (pow_pos hu_pos _).ne', hpos1]
      linear_combination ((n : ℝ) - 1) * hexp
    have hterm2' : ((n : ℝ) - 1) * p ^ (2 * n - 2) /
        ((p ^ (2 * n - 2) - 1) * Real.sqrt (p ^ (2 * n - 2) - 1)) =
        (((n : ℝ) - 1) / c ^ 3) * (y2 / p ^ (2 * n + 1)) := by
      rw [hs2, hsub2]
      have hexp : p ^ (2 * n - 2) * p ^ (2 * n + 1) = p ^ (2 * n) * p ^ n * y2 := by
        dsimp [y2]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hpos2 : c ^ 2 * p ^ (2 * n) * (c * p ^ n) ≠ 0 := by positivity
      field_simp [hc_pos.ne', (pow_pos hp_pos _).ne', hpos2]
      linear_combination ((n : ℝ) - 1) * hexp
    rw [hterm1', hterm2', hy1_sq, hy2_sq]
    have hden1 : (n : ℝ) - y1 ^ 2 > 0 := by linarith
    have hden2 : y2 ^ 2 - (n : ℝ) > 0 := by linarith
    have hden2_ne : (n : ℝ) - y2 ^ 2 ≠ 0 := by linarith
    have hfac : (((n : ℝ) - 1) / c ^ 3) * (y1 / u ^ (2 * n + 1)) +
        (((n : ℝ) - 1) / c ^ 3) * (y2 / p ^ (2 * n + 1)) *
          ((((n : ℝ) - y1 ^ 2) / u ^ (2 * n + 1)) / (((n : ℝ) - y2 ^ 2) / p ^ (2 * n + 1))) =
        (((n : ℝ) - 1) / (c ^ 3 * u ^ (2 * n + 1))) *
          ((y1 + y2) * (y1 * y2 - (n : ℝ)) / (y2 ^ 2 - (n : ℝ))) := by
      field_simp [hc_pos.ne', (pow_pos hu_pos _).ne', (pow_pos hp_pos _).ne', hden2_ne, hden2.ne']
      ring
    rw [hfac]
    have hy1_pos : 0 < y1 := pow_pos hu_pos _
    have hy2_pos : 0 < y2 := pow_pos hp_pos _
    exact mul_pos
      (div_pos (n_sub_one_pos hn) (mul_pos (pow_pos hc_pos 3) (pow_pos hu_pos _)))
      (div_pos (mul_pos (by linarith) (by linarith)) hden2)
  have hlt_L : L u₁ < L (catenoidU0 n) := hmono ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  dsimp [L] at hlt_L
  rw [hu2_eq, catenoidPartner_u0 hn] at hlt_L
  linarith [catenoidF_u0_neg hn]

private lemma no_asymmetric_collar {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : ℝ}
    (hu₁ : 1 < u₁) (hu₂ : 1 < u₂)
    (hg : catenoidG n u₁ = catenoidG n u₂)
    (hF : catenoidF n u₁ + catenoidF n u₂ = 0) : u₁ = u₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- u₁ < u₂ with g(u₁) = g(u₂) forces u₁ < u₀ < u₂
    have hH : catenoidH n (u₁ ^ 2) = catenoidH n (u₂ ^ 2) := by
      rw [← catenoidG_sq_eq_catenoidH hn hu₁, ← catenoidG_sq_eq_catenoidH hn hu₂, hg]
    have hu1_lt : u₁ < catenoidU0 n := by
      by_contra hge; push Not at hge
      have hanti := strictAntiOn_catenoidH_right hn
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hge 2)
        (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hge hlt.le) 2)
        (by nlinarith [lt_trans zero_lt_one hu₁])
      linarith [hanti, hH]
    have hu2_gt : catenoidU0 n < u₂ := by
      by_contra hle; push Not at hle
      have hmono := strictMonoOn_catenoidH_left hn
        ⟨by nlinarith, pow_le_pow_left₀ (by linarith) hu1_lt.le 2⟩
        ⟨by nlinarith, pow_le_pow_left₀ (by linarith) hle 2⟩
        (by nlinarith [lt_trans zero_lt_one hu₁])
      linarith [hmono, hH]
    linarith [asym_collar_F_sum_neg hn hu₁ hu1_lt hu2_gt hg]
  · -- Symmetric case u₂ < u₁
    have hH : catenoidH n (u₂ ^ 2) = catenoidH n (u₁ ^ 2) := by
      rw [← catenoidG_sq_eq_catenoidH hn hu₂, ← catenoidG_sq_eq_catenoidH hn hu₁, hg]
    have hu2_lt : u₂ < catenoidU0 n := by
      by_contra hge; push Not at hge
      have hanti := strictAntiOn_catenoidH_right hn
        (pow_le_pow_left₀ (catenoidU0_pos hn).le hge 2)
        (pow_le_pow_left₀ (catenoidU0_pos hn).le (le_trans hge hgt.le) 2)
        (by nlinarith [lt_trans zero_lt_one hu₂])
      linarith [hanti, hH]
    have hu1_gt : catenoidU0 n < u₁ := by
      by_contra hle; push Not at hle
      have hmono := strictMonoOn_catenoidH_left hn
        ⟨by nlinarith, pow_le_pow_left₀ (by linarith) hu2_lt.le 2⟩
        ⟨by nlinarith, pow_le_pow_left₀ (by linarith) hle 2⟩
        (by nlinarith [lt_trans zero_lt_one hu₂])
      linarith [hmono, hH]
    linarith [asym_collar_F_sum_neg hn hu₂ hu2_lt hu1_gt hg.symm]

/-! ### 5. Profile `catenoidRadius`, ODE, containment, Minkowski identity, and direct MSS instability -/

private lemma catenoidRadius_even (n : ℕ) (t : ℝ) :
    catenoidRadius n (-t) = catenoidRadius n t := by
  unfold catenoidRadius
  rw [abs_neg]

private lemma catenoidRadius_comp_time {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 1 ≤ u) :
    catenoidRadius n (catenoidTime n u) = u := by
  have ht_nn : 0 ≤ catenoidTime n u := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [catenoidTime_one]
    · exact (catenoidTime_pos hn hlt).le
  unfold catenoidRadius
  rw [abs_of_nonneg ht_nn]
  have hmem : catenoidTime n u ∈ catenoidTime n '' Set.Ici 1 := ⟨u, hu, rfl⟩
  exact (strictMonoOn_catenoidTime hn).injOn (Function.invFunOn_mem hmem) hu (Function.invFunOn_eq hmem)

private lemma catenoidRadius_zero {n : ℕ} (hn : 2 ≤ n) : catenoidRadius n 0 = 1 := by
  rw [← catenoidTime_one n]
  exact catenoidRadius_comp_time hn le_rfl

private lemma catenoidTime_surj_Icc {n : ℕ} (_hn : 2 ≤ n) {u_hi t : ℝ}
    (hu : 1 ≤ u_hi) (ht0 : 0 ≤ t) (ht1 : t ≤ catenoidTime n u_hi) :
    ∃ u : ℝ, u ∈ Set.Icc 1 u_hi ∧ catenoidTime n u = t := by
  have hcont : ContinuousOn (catenoidTime n) (Set.Icc 1 u_hi) :=
    (continuous_catenoidTime n).continuousOn
  have hmem : t ∈ Set.Icc (catenoidTime n 1) (catenoidTime n u_hi) := by
    rw [catenoidTime_one]; exact ⟨ht0, ht1⟩
  exact intermediate_value_Icc hu hcont hmem

private lemma catenoidTime_comp_radius {n : ℕ} (hn : 2 ≤ n) {u_hi t : ℝ}
    (hu : 1 ≤ u_hi) (ht0 : 0 ≤ t) (ht1 : t ≤ catenoidTime n u_hi) :
    catenoidTime n (catenoidRadius n t) = t ∧ catenoidRadius n t ∈ Set.Icc 1 u_hi := by
  obtain ⟨v, hvIcc, htv⟩ := catenoidTime_surj_Icc hn hu ht0 ht1
  have hr : catenoidRadius n t = v := by
    rw [← htv]; exact catenoidRadius_comp_time hn hvIcc.1
  rw [hr]
  exact ⟨htv, hvIcc⟩

private lemma catenoidRadius_gt_one {n : ℕ} (hn : 2 ≤ n) {u_hi t : ℝ}
    (hu : 1 ≤ u_hi) (ht0 : 0 < t) (ht1 : t ≤ catenoidTime n u_hi) :
    1 < catenoidRadius n t := by
  have ⟨hteq, hmem⟩ := catenoidTime_comp_radius hn hu ht0.le ht1
  rcases eq_or_lt_of_le hmem.1 with hEq | hLt
  · rw [← hEq, catenoidTime_one] at hteq; linarith
  · exact hLt

private lemma strictMonoOn_catenoidRadius {n : ℕ} (hn : 2 ≤ n) {u_hi : ℝ} (hu : 1 ≤ u_hi) :
    StrictMonoOn (catenoidRadius n) (Set.Icc 0 (catenoidTime n u_hi)) := by
  intro a ha b hb hab
  have ⟨hta, hma⟩ := catenoidTime_comp_radius hn hu ha.1 ha.2
  have ⟨htb, hmb⟩ := catenoidTime_comp_radius hn hu hb.1 hb.2
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with hEq | hLt
  · rw [← hEq] at hta; linarith
  · have := strictMonoOn_catenoidTime hn hmb.1 hma.1 hLt
    linarith

private lemma continuousOn_catenoidRadius {n : ℕ} (hn : 2 ≤ n) {u_hi : ℝ} (hu : 1 < u_hi) :
    ContinuousOn (catenoidRadius n) (Set.Icc 0 (catenoidTime n u_hi)) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ⟨hteq, hmem⟩ := catenoidTime_comp_radius hn hu.le ht.1 ht.2
  set r := catenoidRadius n t
  set r_lo := max 1 (r - ε / 2)
  set r_hi := min u_hi (r + ε / 2)
  have hrlo_ge : 1 ≤ r_lo := le_max_left _ _
  have hrhi_le : r_hi ≤ u_hi := min_le_left _ _
  by_cases ht0 : t = 0
  · subst ht0
    have hr1 : r = 1 := catenoidRadius_zero hn
    set r1 := min u_hi (1 + ε / 2)
    have hr1_gt : 1 < r1 := lt_min hu (by linarith)
    have hδ : 0 < catenoidTime n r1 := catenoidTime_pos hn hr1_gt
    refine ⟨catenoidTime n r1, hδ, fun s hs hdist => ?_⟩
    have hs_lt : s < catenoidTime n r1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hdist; exact hdist
    have ⟨hseq, hsmem⟩ := catenoidTime_comp_radius hn hu.le hs.1 hs.2
    have hrs_lt : catenoidRadius n s < r1 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with hEq | hLt
      · rw [hEq] at hs_lt; linarith
      · have := strictMonoOn_catenoidTime hn hr1_gt.le hsmem.1 hLt; linarith
    rw [Real.dist_eq, abs_lt]
    have h1 : r1 ≤ 1 + ε / 2 := min_le_right _ _
    constructor <;> linarith [hsmem.1]
  · by_cases ht1 : t = catenoidTime n u_hi
    · subst ht1
      have hru : r = u_hi := catenoidRadius_comp_time hn hu.le
      set r2 := max 1 (u_hi - ε / 2)
      have hr2_lt : r2 < u_hi := max_lt hu (by linarith)
      have hδ : 0 < catenoidTime n u_hi - catenoidTime n r2 :=
        sub_pos.mpr (strictMonoOn_catenoidTime hn (le_max_left _ _) hu.le hr2_lt)
      refine ⟨catenoidTime n u_hi - catenoidTime n r2, hδ, fun s hs hdist => ?_⟩
      have hs_gt : catenoidTime n r2 < s := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
      have ⟨hseq, hsmem⟩ := catenoidTime_comp_radius hn hu.le hs.1 hs.2
      have hrs_gt : r2 < catenoidRadius n s := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hLt
        · rw [hEq] at hseq; linarith
        · have := strictMonoOn_catenoidTime hn hsmem.1 (le_max_left _ _) hLt; linarith
      rw [Real.dist_eq, abs_lt]
      have h2 : u_hi - ε / 2 ≤ r2 := le_max_right _ _
      constructor <;> linarith [hsmem.2]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < catenoidTime n u_hi := lt_of_le_of_ne ht.2 ht1
      have hr_gt1 : 1 < r := catenoidRadius_gt_one hn hu.le ht_pos ht.2
      have hr_lt : r < u_hi := by
        rcases eq_or_lt_of_le hmem.2 with hEq | hLt
        · rw [hEq] at hteq; linarith
        · exact hLt
      have hrlo_lt : r_lo < r := max_lt hr_gt1 (by linarith)
      have hrhi_gt : r < r_hi := lt_min hr_lt (by linarith)
      have ht_lo : catenoidTime n r_lo < t := by
        rw [← hteq]; exact strictMonoOn_catenoidTime hn hrlo_ge hmem.1 hrlo_lt
      have ht_hi : t < catenoidTime n r_hi := by
        rw [← hteq]; exact strictMonoOn_catenoidTime hn hmem.1 (le_trans hmem.1 hrhi_gt.le) hrhi_gt
      set δ := min (t - catenoidTime n r_lo) (catenoidTime n r_hi - t)
      have hδ : 0 < δ := lt_min (sub_pos.mpr ht_lo) (sub_pos.mpr ht_hi)
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hs_gt : catenoidTime n r_lo < s := by
        linarith [min_le_left (t - catenoidTime n r_lo) (catenoidTime n r_hi - t), hdist.1]
      have hs_lt : s < catenoidTime n r_hi := by
        linarith [min_le_right (t - catenoidTime n r_lo) (catenoidTime n r_hi - t), hdist.2]
      have ⟨hseq, hsmem⟩ := catenoidTime_comp_radius hn hu.le hs.1 hs.2
      have hrs_gt : r_lo < catenoidRadius n s := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hLt
        · rw [hEq] at hseq; linarith
        · have := strictMonoOn_catenoidTime hn hsmem.1 hrlo_ge hLt; linarith
      have hrs_lt : catenoidRadius n s < r_hi := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hLt
        · rw [← hEq] at hseq; linarith
        · have := strictMonoOn_catenoidTime hn (le_trans hrlo_ge (le_trans hrlo_lt.le hrhi_gt.le))
            hsmem.1 hLt; linarith
      rw [Real.dist_eq, abs_lt]
      have hlo_sub : r - ε / 2 ≤ r_lo := le_max_right _ _
      have hhi_add : r_hi ≤ r + ε / 2 := min_le_right _ _
      constructor <;> linarith

private lemma hasDerivAt_catenoidRadius {n : ℕ} (hn : 2 ≤ n) {u_hi t : ℝ}
    (hu : 1 < u_hi) (ht : t ∈ Set.Ioo (0 : ℝ) (catenoidTime n u_hi)) :
    HasDerivAt (catenoidRadius n) (Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)) t := by
  have hr_gt : 1 < catenoidRadius n t := catenoidRadius_gt_one hn hu.le ht.1 ht.2.le
  have hcont : ContinuousAt (catenoidRadius n) t :=
    (continuousOn_catenoidRadius hn hu).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hf := hasDerivAt_catenoidTime hn hr_gt
  have hsub : 0 < (catenoidRadius n t) ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hr_gt
  have hf' : (1 / Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)) ≠ 0 :=
    (div_pos one_pos (Real.sqrt_pos.mpr hsub)).ne'
  have hfg : ∀ᶠ s in 𝓝 t, catenoidTime n (catenoidRadius n s) = s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (catenoidTime_comp_radius hn hu.le hs.1.le hs.2.le).1
  have hd := hf.of_local_left_inverse hcont hf' hfg
  simpa using hd

private lemma hasDerivAt_catenoidRadius_deriv {n : ℕ} (hn : 2 ≤ n) {u_hi t : ℝ}
    (hu : 1 < u_hi) (ht : t ∈ Set.Ioo (0 : ℝ) (catenoidTime n u_hi)) :
    HasDerivAt (fun s => Real.sqrt ((catenoidRadius n s) ^ (2 * n - 2) - 1))
      (((n : ℝ) - 1) * (catenoidRadius n t) ^ (2 * n - 3)) t := by
  set r := catenoidRadius n t
  have hr_gt : 1 < r := catenoidRadius_gt_one hn hu.le ht.1 ht.2.le
  have hsub : 0 < r ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hr_gt
  have hsqrt : 0 < Real.sqrt (r ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have hdr := hasDerivAt_catenoidRadius hn hu ht
  have hpow : HasDerivAt (fun s => (catenoidRadius n s) ^ (2 * n - 2) - 1)
      (((2 * n - 2 : ℕ) : ℝ) * r ^ (2 * n - 2 - 1) * Real.sqrt (r ^ (2 * n - 2) - 1)) t := by
    have h := ((hasDerivAt_pow (2 * n - 2) r).comp t hdr).sub_const 1
    simpa [Function.comp_def] using h
  have hcomp : HasDerivAt (fun s => Real.sqrt ((catenoidRadius n s) ^ (2 * n - 2) - 1))
      ((2 * Real.sqrt (r ^ (2 * n - 2) - 1))⁻¹ *
        (((2 * n - 2 : ℕ) : ℝ) * r ^ (2 * n - 2 - 1) * Real.sqrt (r ^ (2 * n - 2) - 1))) t := by
    simpa [Function.comp_def, one_div] using (Real.hasDerivAt_sqrt hsub.ne').comp t hpow
  have heq : (2 * Real.sqrt (r ^ (2 * n - 2) - 1))⁻¹ *
        (((2 * n - 2 : ℕ) : ℝ) * r ^ (2 * n - 2 - 1) * Real.sqrt (r ^ (2 * n - 2) - 1)) =
      ((n : ℝ) - 1) * r ^ (2 * n - 3) := by
    rw [cast_two_mul_sub_two hn]
    have hidx : 2 * n - 2 - 1 = 2 * n - 3 := by omega
    rw [hidx]
    field_simp [hsqrt.ne']
  rwa [heq] at hcomp

private lemma catenoid_minkowski {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : 1 < u) (hF : catenoidF n u = 0) :
    catenoidShiftBdy n u 0 = (n : ℝ) * catenoidShiftVol n u 0 := by
  set T := catenoidTime n u
  set R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
  have hT_pos : 0 < T := catenoidTime_pos hn hu
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  have hsqrt : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hR_pos : 0 < R := div_pos (pow_pos hu0 n) hsqrt
  have hT_eq : T = u / Real.sqrt (u ^ (2 * n - 2) - 1) := by
    unfold catenoidF at hF; linarith
  have hu_hi : 1 < u + 1 := by linarith
  have hT_lt : T < catenoidTime n (u + 1) :=
    strictMonoOn_catenoidTime hn hu.le hu_hi.le (lt_add_one u)
  -- Key 1D integral: n * ∫_0^T r(t)^(2n-2) dt - T = u * √(u^(2n-2) - 1)
  -- Prove for every a ∈ (0, T) by FTC, then take limit a → 0⁺!
  have hcont_r : ContinuousOn (catenoidRadius n) (Set.Icc 0 (catenoidTime n (u + 1))) :=
    continuousOn_catenoidRadius hn hu_hi
  have hcont_pow : ContinuousOn (fun t => (catenoidRadius n t) ^ (2 * n - 2))
      (Set.Icc 0 (catenoidTime n (u + 1))) := hcont_r.pow (2 * n - 2)
  have hFTC_a : ∀ a : ℝ, 0 < a → a < T →
      (n : ℝ) * (∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2)) - (T - a) =
        u * Real.sqrt (u ^ (2 * n - 2) - 1) -
          catenoidRadius n a * Real.sqrt ((catenoidRadius n a) ^ (2 * n - 2) - 1) := by
    intro a ha haT
    set G : ℝ → ℝ := fun t => catenoidRadius n t * Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)
    have hderiv : ∀ t ∈ Set.uIcc a T,
        HasDerivAt G ((n : ℝ) * (catenoidRadius n t) ^ (2 * n - 2) - 1) t := by
      intro t ht
      rw [Set.uIcc_of_le haT.le] at ht
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) :=
        ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hT_lt⟩
      have hd1 := hasDerivAt_catenoidRadius hn hu_hi ht_mem
      have hd2 := hasDerivAt_catenoidRadius_deriv hn hu_hi ht_mem
      have hmul := hd1.mul hd2
      convert hmul using 1
      have hr_gt : 1 < catenoidRadius n t :=
        catenoidRadius_gt_one hn hu_hi.le ht_mem.1 ht_mem.2.le
      have hsq : Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1) *
          Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1) =
          (catenoidRadius n t) ^ (2 * n - 2) - 1 :=
        Real.mul_self_sqrt (pow_sub_one_pos hn hr_gt).le
      have hpow_r : catenoidRadius n t * (catenoidRadius n t) ^ (2 * n - 3) =
          (catenoidRadius n t) ^ (2 * n - 2) := by
        have hk : 1 ≤ 2 * n - 2 := by omega
        have h3 : 2 * n - 2 - 1 = 2 * n - 3 := by omega
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ', h3]
      calc
        (n : ℝ) * (catenoidRadius n t) ^ (2 * n - 2) - 1
          = ((catenoidRadius n t) ^ (2 * n - 2) - 1) +
              ((n : ℝ) - 1) * (catenoidRadius n t) ^ (2 * n - 2) := by ring
        _ = Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1) *
              Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1) +
              catenoidRadius n t * (((n : ℝ) - 1) * (catenoidRadius n t) ^ (2 * n - 3)) := by
            rw [hsq, ← hpow_r]; ring
    have hint : IntervalIntegrable (fun t => (n : ℝ) * (catenoidRadius n t) ^ (2 * n - 2) - 1)
        MeasureTheory.volume a T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le haT.le]
      exact ((continuousOn_const.mul hcont_pow).sub continuousOn_const).mono
        (fun t ht => ⟨le_trans ha.le ht.1, le_trans ht.2 hT_lt.le⟩)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hint_pow : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        MeasureTheory.volume a T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le haT.le]
      exact hcont_pow.mono (fun t ht => ⟨le_trans ha.le ht.1, le_trans ht.2 hT_lt.le⟩)
    rw [intervalIntegral.integral_sub (hint_pow.const_mul (n : ℝ)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hval
    dsimp [G] at hval
    rw [catenoidRadius_comp_time hn hu.le] at hval
    exact hval
  -- Pass to the limit a → 0⁺
  have hI0 : (n : ℝ) * (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2)) - T =
      u * Real.sqrt (u ^ (2 * n - 2) - 1) := by
    have hLHS : Tendsto (fun a : ℝ =>
        (n : ℝ) * (∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2)) - (T - a))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((n : ℝ) * (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2)) - (T - 0))) := by
      have hint_0T : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
          MeasureTheory.volume 0 T :=
        (hcont_pow.mono (fun t ht => by
          rw [Set.uIcc_of_le hT_pos.le] at ht
          exact ⟨ht.1, le_trans ht.2 hT_lt.le⟩)).intervalIntegrable
      have h_int_cont : ContinuousWithinAt
          (fun a => ∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2)) (Set.Icc 0 T) 0 := by
        have hprim : ContinuousOn (fun a => ∫ t in (0 : ℝ)..a, (catenoidRadius n t) ^ (2 * n - 2))
            (Set.Icc 0 T) := by
          intro x hx
          have hsub_int : ∀ a ∈ Set.Icc (0 : ℝ) T, ∀ b ∈ Set.Icc (0 : ℝ) T,
              IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
                MeasureTheory.volume a b := fun a ha b hb =>
            (hcont_pow.mono (fun t ht => by
              have h1 := Set.uIcc_subset_Icc ha hb ht
              exact ⟨h1.1, le_trans h1.2 hT_lt.le⟩)).intervalIntegrable
          -- Show continuity of x ↦ ∫_0^x f via boundedness of f on [0, T]
          have hbound : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
              |(catenoidRadius n t) ^ (2 * n - 2)| ≤ M := by
            refine ⟨u ^ (2 * n - 2), fun t ht => ?_⟩
            have hrm := (catenoidTime_comp_radius hn hu.le ht.1 ht.2).2
            rw [abs_of_nonneg (pow_nonneg (le_trans zero_le_one hrm.1) _)]
            exact pow_le_pow_left₀ (le_trans zero_le_one hrm.1) hrm.2 _
          obtain ⟨M, hM⟩ := hbound
          have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hT_pos.le⟩)
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy hdist => ?_⟩
          rw [Real.dist_eq]
          have hdiff : (∫ t in (0 : ℝ)..y, (catenoidRadius n t) ^ (2 * n - 2)) -
              (∫ t in (0 : ℝ)..x, (catenoidRadius n t) ^ (2 * n - 2)) =
              ∫ t in x..y, (catenoidRadius n t) ^ (2 * n - 2) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hsub_int 0 ⟨le_rfl, hT_pos.le⟩ x hx) (hsub_int x hx y hy)]
            ring
          rw [hdiff]
          have hnorm : |∫ t in x..y, (catenoidRadius n t) ^ (2 * n - 2)| ≤ M * |y - x| := by
            have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
              (f := fun t => (catenoidRadius n t) ^ (2 * n - 2)) (a := x) (b := y)
              (fun t ht => by
                have ht' : t ∈ Set.Icc 0 T := Set.uIcc_subset_Icc hx hy (Set.uIoc_subset_uIcc ht)
                simpa [Real.norm_eq_abs] using hM t ht')
            simpa [Real.norm_eq_abs, abs_sub_comm] using this
          rw [Real.dist_eq] at hdist
          calc
            |∫ t in x..y, (catenoidRadius n t) ^ (2 * n - 2)|
              ≤ M * |y - x| := hnorm
            _ ≤ (M + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
            _ = ε := mul_div_cancel₀ _ (by linarith)
        have heq_on : Set.EqOn (fun a => ∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2))
            (fun a => (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2)) -
              (∫ t in (0 : ℝ)..a, (catenoidRadius n t) ^ (2 * n - 2))) (Set.Icc 0 T) := by
          intro a ha
          have h1 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
              MeasureTheory.volume 0 a :=
            (hcont_pow.mono (fun t ht => by
              rw [Set.uIcc_of_le ha.1] at ht
              exact ⟨ht.1, le_trans ht.2 (le_trans ha.2 hT_lt.le)⟩)).intervalIntegrable
          have h2 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
              MeasureTheory.volume a T :=
            (hcont_pow.mono (fun t ht => by
              rw [Set.uIcc_of_le ha.2] at ht
              exact ⟨le_trans ha.1 ht.1, le_trans ht.2 hT_lt.le⟩)).intervalIntegrable
          have := intervalIntegral.integral_add_adjacent_intervals h1 h2
          linarith
        exact (continuousOn_const.sub hprim).continuousWithinAt ⟨le_rfl, hT_pos.le⟩ |>.congr heq_on
          (heq_on ⟨le_rfl, hT_pos.le⟩)
      have h_int_tend : Tendsto (fun a => ∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2))) := by
        refine h_int_cont.tendsto.mono_left ?_
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos)
          (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      exact (tendsto_const_nhds.mul h_int_tend).sub
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
    have hRHS : Tendsto (fun a : ℝ =>
        u * Real.sqrt (u ^ (2 * n - 2) - 1) -
          catenoidRadius n a * Real.sqrt ((catenoidRadius n a) ^ (2 * n - 2) - 1))
        (𝓝[>] (0 : ℝ))
        (𝓝 (u * Real.sqrt (u ^ (2 * n - 2) - 1) - 0)) := by
      have hr0 : Tendsto (catenoidRadius n) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc0 : ContinuousWithinAt (catenoidRadius n) (Set.Icc 0 (catenoidTime n (u + 1))) 0 :=
          hcont_r 0 ⟨le_rfl, (lt_trans hT_pos hT_lt).le⟩
        have hc0' : Tendsto (catenoidRadius n) (𝓝[Set.Icc 0 (catenoidTime n (u + 1))] 0) (𝓝 1) := by
          simpa [ContinuousWithinAt, catenoidRadius_zero hn] using hc0
        exact hc0'.mono_left (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_trans hT_pos hT_lt))
            (fun x hx => ⟨hx.1.le, hx.2.le⟩)))
      have hprod : Tendsto (fun a =>
          catenoidRadius n a * Real.sqrt ((catenoidRadius n a) ^ (2 * n - 2) - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 * Real.sqrt (1 ^ (2 * n - 2) - 1))) :=
        hr0.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ((hr0.pow (2 * n - 2)).sub tendsto_const_nhds))
      simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero] at hprod
      exact tendsto_const_nhds.sub hprod
    have hev : (fun a : ℝ =>
        (n : ℝ) * (∫ t in a..T, (catenoidRadius n t) ^ (2 * n - 2)) - (T - a)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun a : ℝ =>
          u * Real.sqrt (u ^ (2 * n - 2) - 1) -
            catenoidRadius n a * Real.sqrt ((catenoidRadius n a) ^ (2 * n - 2) - 1)) := by
      filter_upwards [Ioo_mem_nhdsGT hT_pos] with a ha
      exact hFTC_a a ha.1 ha.2
    have hEq := tendsto_nhds_unique (hLHS.congr' hev) hRHS
    simpa using hEq
  -- Now relate ∫_{-T}^T to 2 * ∫_0^T by evenness of catenoidRadius
  have heven_int : ∫ t in (-T)..T, (catenoidRadius n t) ^ (2 * n - 2) =
      2 * ∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2) := by
    have h1 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        MeasureTheory.volume 0 T :=
      (hcont_pow.mono (fun t ht => by
        rw [Set.uIcc_of_le hT_pos.le] at ht
        exact ⟨ht.1, le_trans ht.2 hT_lt.le⟩)).intervalIntegrable
    have hneg : ∫ t in (-T)..(0 : ℝ), (catenoidRadius n t) ^ (2 * n - 2) =
        ∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun t => (catenoidRadius n t) ^ (2 * n - 2)) (a := 0) (b := T)
      simp only [neg_zero, catenoidRadius_even] at hcomp
      exact hcomp.symm
    have h2 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        MeasureTheory.volume (-T) 0 := by
      have hcont_neg : ContinuousOn (fun t => (catenoidRadius n t) ^ (2 * n - 2)) (Set.Icc (-T) 0) := by
        have hc := hcont_pow.comp continuous_neg.continuousOn
          (fun (t : ℝ) (ht : t ∈ Set.Icc (-T) 0) => ⟨by linarith [ht.2], by linarith [ht.1, hT_lt]⟩)
        exact hc.congr (fun t _ => by simp [catenoidRadius_even])
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith : -T ≤ 0)]
      exact hcont_neg
    rw [← intervalIntegral.integral_add_adjacent_intervals h2 h1, hneg]
    ring
  -- Combine with R = u^n / √(u^(2n-2) - 1) and T = u / √(u^(2n-2) - 1)
  unfold catenoidShiftBdy catenoidShiftVol
  simp only [add_zero]
  rw [catenoidRadius_even, catenoidRadius_comp_time hn hu.le, heven_int]
  have hn_int : (n : ℝ) * (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2)) =
      R * u ^ (n - 1) := by
    have h1 : (n : ℝ) * (∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2)) =
        u * Real.sqrt (u ^ (2 * n - 2) - 1) + u / Real.sqrt (u ^ (2 * n - 2) - 1) := by
      linarith [hI0, hT_eq]
    rw [h1]
    dsimp [R]
    have hpow_u : u * u ^ (2 * n - 2) = u ^ n * u ^ (n - 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    field_simp [hsqrt.ne']
    rw [Real.sq_sqrt hsub.le, sub_add_cancel]
    exact hpow_u
  have hR_zpow : R ^ (-((n - 1 : ℕ) : ℤ)) = R ^ (-(n : ℤ)) * R := by
    have h1 : (-((n - 1 : ℕ) : ℤ)) = -(n : ℤ) + 1 := by omega
    rw [h1, zpow_add_one₀ hR_pos.ne']
  rw [hR_zpow]
  calc
    R ^ (-(n : ℤ)) * R * (u ^ (n - 1) + u ^ (n - 1))
      = 2 * (R ^ (-(n : ℤ)) * (R * u ^ (n - 1))) := by ring
    _ = 2 * (R ^ (-(n : ℤ)) * ((n : ℝ) * ∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2))) := by
        rw [← hn_int]
    _ = (n : ℝ) * (R ^ (-(n : ℤ)) * (2 * ∫ t in (0 : ℝ)..T, (catenoidRadius n t) ^ (2 * n - 2))) := by
        ring

private lemma catenoid_strict_mss_instability {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : 1 < u) (hF : catenoidF n u = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      catenoidMSSQuotient n u ε < catenoidMSSQuotient n u 0 := by
  set T := catenoidTime n u
  set R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
  have hu0_lt : catenoidU0 n < u := catenoidU0_lt_of_catenoidF_zero hn hu hF
  have hu_pow_gt : (n : ℝ) < u ^ (2 * n - 2) := by
    rw [← catenoidU0_pow_eq hn]
    exact pow_lt_pow_left₀ hu0_lt (catenoidU0_pos hn).le (by omega)
  have hT_pos : 0 < T := catenoidTime_pos hn hu
  have hu_hi : 1 < u + 1 := by linarith
  have hT_lt : T < catenoidTime n (u + 1) :=
    strictMonoOn_catenoidTime hn hu.le hu_hi.le (lt_add_one u)
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  have hsqrt : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hR_pos : 0 < R := div_pos (pow_pos hu_pos n) hsqrt
  set δ0 := min T (catenoidTime n (u + 1) - T) / 2
  have hδ0 : 0 < δ0 := by
    apply div_pos (lt_min hT_pos (sub_pos.mpr hT_lt)) two_pos
  have h_in_pos : ∀ ε : ℝ, |ε| < δ0 → T + ε ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) := by
    intro ε hε
    have hab := abs_lt.mp hε
    have h1 : δ0 ≤ T / 2 := by dsimp [δ0]; linarith [min_le_left T (catenoidTime n (u + 1) - T)]
    have h2 : δ0 ≤ (catenoidTime n (u + 1) - T) / 2 := by
      dsimp [δ0]; linarith [min_le_right T (catenoidTime n (u + 1) - T)]
    exact ⟨by linarith, by linarith⟩
  have h_in_neg : ∀ ε : ℝ, |ε| < δ0 → T - ε ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) := by
    intro ε hε
    simpa [sub_eq_add_neg] using h_in_pos (-ε) (by rwa [abs_neg])
  -- Define shifted volume V(ε), boundary B(ε), and log-quotient Ψ(ε)
  set V : ℝ → ℝ := catenoidShiftVol n u
  set B : ℝ → ℝ := catenoidShiftBdy n u
  set Ψ : ℝ → ℝ := fun ε => Real.log (B ε) - (((n : ℝ) - 1) / (n : ℝ)) * Real.log (V ε)
  have hB_pos : ∀ ε : ℝ, |ε| < δ0 → 0 < B ε := by
    intro ε hε
    unfold B catenoidShiftBdy
    have h1 := h_in_pos ε hε
    have h2 := h_in_neg ε hε
    have hr1 : 1 < catenoidRadius n (T + ε) := catenoidRadius_gt_one hn hu_hi.le h1.1 h1.2.le
    have hr2 : 1 < catenoidRadius n (-T + ε) := by
      have : -T + ε = -(T - ε) := by ring
      rw [this, catenoidRadius_even]
      exact catenoidRadius_gt_one hn hu_hi.le h2.1 h2.2.le
    exact mul_pos (zpow_pos hR_pos _) (add_pos (pow_pos (lt_trans zero_lt_one hr1) _)
      (pow_pos (lt_trans zero_lt_one hr2) _))
  have hV_pos : ∀ ε : ℝ, |ε| < δ0 → 0 < V ε := by
    intro ε hε
    unfold V catenoidShiftVol
    have hcont_abs : ContinuousOn (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        (Set.Icc (-T + ε) (T + ε)) := by
      intro t ht
      have ht_le : |t| ≤ catenoidTime n (u + 1) := by
        have h1 := h_in_pos ε hε
        have h2 := h_in_neg ε hε
        rw [abs_le]
        exact ⟨by linarith [ht.1, h2.2], by linarith [ht.2, h1.2]⟩
      have hcomp : ContinuousWithinAt (fun s => (catenoidRadius n |s|) ^ (2 * n - 2))
          (Set.Icc (-T + ε) (T + ε)) t := by
        have hcont1 := (continuousOn_catenoidRadius hn hu_hi).pow (2 * n - 2)
        refine hcont1.comp continuous_abs.continuousOn (fun s hs => ?_) t ht
        have h1 := h_in_pos ε hε
        have h2 := h_in_neg ε hε
        exact ⟨abs_nonneg s, abs_le.mpr ⟨by linarith [hs.1, h2.2], by linarith [hs.2, h1.2]⟩⟩
      refine hcomp.congr (fun s _ => ?_) ?_
      · unfold catenoidRadius; rw [abs_abs]
      · unfold catenoidRadius; rw [abs_abs]
    have hlt_end : -T + ε < T + ε := by linarith
    have hint_pos : 0 < ∫ t in (-T + ε)..(T + ε), (catenoidRadius n t) ^ (2 * n - 2) := by
      have hint_abs : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
          MeasureTheory.volume (-T + ε) (T + ε) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hlt_end.le]; exact hcont_abs
      have hge1 : ∫ _t in (-T + ε)..(T + ε), (1 : ℝ) ≤
          ∫ t in (-T + ε)..(T + ε), (catenoidRadius n t) ^ (2 * n - 2) := by
        refine intervalIntegral.integral_mono_on hlt_end.le intervalIntegrable_const
          hint_abs (fun t ht => ?_)
        have ht_le : |t| ≤ catenoidTime n (u + 1) := by
          have h1 := h_in_pos ε hε; have h2 := h_in_neg ε hε
          exact abs_le.mpr ⟨by linarith [ht.1, h2.2], by linarith [ht.2, h1.2]⟩
        have hrm := (catenoidTime_comp_radius hn hu_hi.le (abs_nonneg t) ht_le).2
        have hr_eq : catenoidRadius n t = catenoidRadius n |t| := by
          unfold catenoidRadius; rw [abs_abs]
        rw [hr_eq]
        exact one_le_pow₀ hrm.1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hge1
      linarith
    exact mul_pos (zpow_pos hR_pos _) hint_pos
  -- Derivatives of V and B on (-δ0, δ0)
  set V' : ℝ → ℝ := fun ε =>
    R ^ (-(n : ℤ)) * ((catenoidRadius n (T + ε)) ^ (2 * n - 2) - (catenoidRadius n (T - ε)) ^ (2 * n - 2))
  set B' : ℝ → ℝ := fun ε =>
    R ^ (-((n - 1 : ℕ) : ℤ)) * ((n : ℝ) - 1) *
      ((catenoidRadius n (T + ε)) ^ (n - 2) * Real.sqrt ((catenoidRadius n (T + ε)) ^ (2 * n - 2) - 1) -
       (catenoidRadius n (T - ε)) ^ (n - 2) * Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1))
  have hV_deriv : ∀ ε : ℝ, |ε| < δ0 → HasDerivAt V (V' ε) ε := by
    intro ε hε
    have h1 := h_in_pos ε hε
    have h2 := h_in_neg ε hε
    have hcont_f : ContinuousOn (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        (Set.Icc (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1))) := by
      have hc := ((continuousOn_catenoidRadius hn hu_hi).pow (2 * n - 2)).comp
        continuous_abs.continuousOn (fun s hs => ⟨abs_nonneg s, abs_le.mpr hs⟩)
      refine hc.congr (fun s _ => ?_)
      change (catenoidRadius n s) ^ (2 * n - 2) = (catenoidRadius n |s|) ^ (2 * n - 2)
      unfold catenoidRadius; rw [abs_abs]
    have heq_V : ∀ᶠ x in 𝓝 ε, V x = R ^ (-(n : ℤ)) *
        ((∫ t in (0 : ℝ)..(T + x), (catenoidRadius n t) ^ (2 * n - 2)) -
         (∫ t in (0 : ℝ)..(-T + x), (catenoidRadius n t) ^ (2 * n - 2))) := by
      filter_upwards [Metric.ball_mem_nhds ε (sub_pos.mpr hε)] with x hx
      have hx_lt : |x| < δ0 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith [abs_sub_abs_le_abs_sub x ε]
      have hx1 := h_in_pos x hx_lt
      have hx2 := h_in_neg x hx_lt
      have hint1 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
          MeasureTheory.volume 0 (T + x) :=
        (hcont_f.mono (fun t ht => by
          rw [Set.uIcc_of_le hx1.1.le] at ht
          exact ⟨by linarith [ht.1, hT_pos, hT_lt], le_trans ht.2 hx1.2.le⟩)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t => (catenoidRadius n t) ^ (2 * n - 2))
          MeasureTheory.volume (-T + x) 0 :=
        (hcont_f.mono (fun t ht => by
          rw [Set.uIcc_of_le (by linarith [hx2.1] : -T + x ≤ 0)] at ht
          exact ⟨by linarith [ht.1, hx2.2], by linarith [ht.2, hT_pos, hT_lt]⟩)).intervalIntegrable
      change R ^ (-(n : ℤ)) * (∫ t in (-T + x)..(T + x), (catenoidRadius n t) ^ (2 * n - 2)) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint2 hint1,
          intervalIntegral.integral_symm (-T + x) 0]
      ring
    have hcont_open : ContinuousOn (fun t => (catenoidRadius n t) ^ (2 * n - 2))
        (Set.Ioo (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1))) :=
      hcont_f.mono Ioo_subset_Icc_self
    have hmem_pos : T + ε ∈ Set.Ioo (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1)) :=
      ⟨by linarith [h1.1, hT_pos, hT_lt], h1.2⟩
    have hmem_neg : -T + ε ∈ Set.Ioo (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1)) :=
      ⟨by linarith [h2.2], by linarith [h2.1, hT_pos, hT_lt]⟩
    have hcont_at_pos : ContinuousAt (fun t => (catenoidRadius n t) ^ (2 * n - 2)) (T + ε) :=
      hcont_f.continuousAt (Icc_mem_nhds hmem_pos.1 hmem_pos.2)
    have hcont_at_neg : ContinuousAt (fun t => (catenoidRadius n t) ^ (2 * n - 2)) (-T + ε) :=
      hcont_f.continuousAt (Icc_mem_nhds hmem_neg.1 hmem_neg.2)
    have hd_pos : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(T + x), (catenoidRadius n t) ^ (2 * n - 2))
        ((catenoidRadius n (T + ε)) ^ (2 * n - 2)) ε := by
      have hG := intervalIntegral.integral_hasDerivAt_right
        ((hcont_f.mono (fun t ht => by
          rw [Set.uIcc_of_le h1.1.le] at ht
          exact ⟨by linarith [ht.1, hT_pos, hT_lt], le_trans ht.2 h1.2.le⟩)).intervalIntegrable)
        ⟨Set.Ioo (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1)),
          IsOpen.mem_nhds isOpen_Ioo hmem_pos,
          hcont_open.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
        hcont_at_pos
      simpa [Function.comp_def] using hG.comp ε ((hasDerivAt_id ε).const_add T)
    have hd_neg : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(-T + x), (catenoidRadius n t) ^ (2 * n - 2))
        ((catenoidRadius n (-T + ε)) ^ (2 * n - 2)) ε := by
      have hG := intervalIntegral.integral_hasDerivAt_right
        ((hcont_f.mono (fun t ht => by
          rw [Set.uIcc_of_le (by linarith [h2.1] : -T + ε ≤ 0)] at ht
          exact ⟨by linarith [ht.1, h2.2], by linarith [ht.2, hT_pos, hT_lt]⟩)).intervalIntegrable.symm)
        ⟨Set.Ioo (-(catenoidTime n (u + 1))) (catenoidTime n (u + 1)),
          IsOpen.mem_nhds isOpen_Ioo hmem_neg,
          hcont_open.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
        hcont_at_neg
      simpa [Function.comp_def] using hG.comp ε ((hasDerivAt_id ε).const_add (-T))
    have hd := ((hd_pos.sub hd_neg).const_mul (R ^ (-(n : ℤ)))).congr_of_eventuallyEq heq_V
    have hneg_r : catenoidRadius n (-T + ε) = catenoidRadius n (T - ε) := by
      have : -T + ε = -(T - ε) := by ring
      rw [this, catenoidRadius_even]
    simpa [V', hneg_r] using hd
  have hB_deriv : ∀ ε : ℝ, |ε| < δ0 → HasDerivAt B (B' ε) ε := by
    intro ε hε
    have h1 := h_in_pos ε hε
    have h2 := h_in_neg ε hε
    have hd_pos : HasDerivAt (fun x => (catenoidRadius n (T + x)) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T + ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T + ε)) ^ (2 * n - 2) - 1)) ε := by
      have hr := (hasDerivAt_catenoidRadius hn hu_hi h1).comp ε ((hasDerivAt_id ε).const_add T)
      have h := (hasDerivAt_pow (n - 1) (catenoidRadius n (T + ε))).comp ε hr
      simpa [Function.comp_def] using h
    have hd_neg : HasDerivAt (fun x => (catenoidRadius n (-T + x)) ^ (n - 1))
        (-(((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1))) ε := by
      have heq : (fun x => (catenoidRadius n (-T + x)) ^ (n - 1)) =
          (fun x => (catenoidRadius n (T - x)) ^ (n - 1)) := by
        ext x; have : -T + x = -(T - x) := by ring
        rw [this, catenoidRadius_even]
      rw [heq]
      have hr := (hasDerivAt_catenoidRadius hn hu_hi h2).comp ε ((hasDerivAt_id ε).const_sub T)
      have hp := (hasDerivAt_pow (n - 1) (catenoidRadius n (T - ε))).comp ε hr
      have hp' : HasDerivAt (fun x => (catenoidRadius n (T - x)) ^ (n - 1))
          (((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
            (Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1) * (-1))) ε := by
        simpa [Function.comp_def] using hp
      have hmul_eq : ((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
            (Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1) * (-1)) =
          -(((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
            Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1)) := by ring
      rwa [hmul_eq] at hp'
    have hd : HasDerivAt B (R ^ (-((n - 1 : ℕ) : ℤ)) *
        (((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T + ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T + ε)) ^ (2 * n - 2) - 1) +
         -(((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1)))) ε :=
      (hd_pos.add hd_neg).const_mul (R ^ (-((n - 1 : ℕ) : ℤ)))
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hidx : n - 1 - 1 = n - 2 := by omega
    have heq_B : R ^ (-((n - 1 : ℕ) : ℤ)) *
        (((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T + ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T + ε)) ^ (2 * n - 2) - 1) +
         -(((n - 1 : ℕ) : ℝ) * (catenoidRadius n (T - ε)) ^ (n - 1 - 1) *
          Real.sqrt ((catenoidRadius n (T - ε)) ^ (2 * n - 2) - 1))) = B' ε := by
      rw [hcast, hidx]; dsimp [B']; ring
    rwa [heq_B] at hd
  -- Second derivatives V''(0) and B''(0)
  have hV'_deriv0 : HasDerivAt V'
      (4 * ((n : ℝ) - 1) * R ^ (-(n : ℤ)) * u ^ (2 * n - 3) * Real.sqrt (u ^ (2 * n - 2) - 1)) 0 := by
    have hT_mem : T ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) := ⟨hT_pos, hT_lt⟩
    have hr0 : catenoidRadius n T = u := catenoidRadius_comp_time hn hu.le
    have hdr_pos : HasDerivAt (fun x => catenoidRadius n (T + x))
        (Real.sqrt (u ^ (2 * n - 2) - 1)) 0 := by
      have h := (hasDerivAt_catenoidRadius hn hu_hi (by simpa using hT_mem)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add T)
      simpa [Function.comp_def, hr0] using h
    have hdr_neg : HasDerivAt (fun x => catenoidRadius n (T - x))
        (-Real.sqrt (u ^ (2 * n - 2) - 1)) 0 := by
      have h := (hasDerivAt_catenoidRadius hn hu_hi (by simpa using hT_mem)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_sub T)
      simpa [Function.comp_def, hr0] using h
    have hp1 : HasDerivAt (fun x => (catenoidRadius n (T + x)) ^ (2 * n - 2))
        (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) 0 := by
      have h := (hasDerivAt_pow (2 * n - 2) (catenoidRadius n (T + 0))).comp 0 hdr_pos
      simpa [Function.comp_def, hr0] using h
    have hp2 : HasDerivAt (fun x => (catenoidRadius n (T - x)) ^ (2 * n - 2))
        (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * (-Real.sqrt (u ^ (2 * n - 2) - 1))) 0 := by
      have h := (hasDerivAt_pow (2 * n - 2) (catenoidRadius n (T - 0))).comp 0 hdr_neg
      simpa [Function.comp_def, hr0] using h
    have hsub' : HasDerivAt V' (R ^ (-(n : ℤ)) *
        ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) -
         (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * (-Real.sqrt (u ^ (2 * n - 2) - 1))))) 0 := by
      simpa [V', Pi.sub_def] using (hp1.sub hp2).const_mul (R ^ (-(n : ℤ)))
    have heq_V : R ^ (-(n : ℤ)) *
        ((((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) -
         (((2 * n - 2 : ℕ) : ℝ) * u ^ (2 * n - 2 - 1) * (-Real.sqrt (u ^ (2 * n - 2) - 1)))) =
        4 * ((n : ℝ) - 1) * R ^ (-(n : ℤ)) * u ^ (2 * n - 3) * Real.sqrt (u ^ (2 * n - 2) - 1) := by
      rw [cast_two_mul_sub_two hn]
      have hidx : 2 * n - 2 - 1 = 2 * n - 3 := by omega
      rw [hidx]; ring
    rwa [heq_V] at hsub'
  have hB'_deriv0 : HasDerivAt B'
      (2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) *
        (((n : ℝ) - 2) * u ^ (n - 3) * (u ^ (2 * n - 2) - 1) +
         ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3))) 0 := by
    have hT_mem : T ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) := ⟨hT_pos, hT_lt⟩
    have hr0 : catenoidRadius n T = u := catenoidRadius_comp_time hn hu.le
    set Gfun : ℝ → ℝ := fun t => (catenoidRadius n t) ^ (n - 2) * Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)
    set Gval : ℝ := ((n : ℝ) - 2) * u ^ (n - 3) * (u ^ (2 * n - 2) - 1) +
      ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3)
    have hG_deriv : HasDerivAt Gfun Gval T := by
      have hd1 : HasDerivAt (fun t => (catenoidRadius n t) ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * u ^ (n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) T := by
        have h := (hasDerivAt_pow (n - 2) (catenoidRadius n T)).comp T (hasDerivAt_catenoidRadius hn hu_hi hT_mem)
        simpa [Function.comp_def, hr0] using h
      have hd2 : HasDerivAt (fun t => Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1))
          (((n : ℝ) - 1) * u ^ (2 * n - 3)) T := by
        simpa [hr0] using hasDerivAt_catenoidRadius_deriv hn hu_hi hT_mem
      have hmul : HasDerivAt Gfun
          (((n - 2 : ℕ) : ℝ) * u ^ (n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1) *
            Real.sqrt (u ^ (2 * n - 2) - 1) +
            u ^ (n - 2) * (((n : ℝ) - 1) * u ^ (2 * n - 3))) T := by
        simpa [Gfun, hr0, Pi.mul_def] using hd1.mul hd2
      have heq_G : ((n - 2 : ℕ) : ℝ) * u ^ (n - 2 - 1) * Real.sqrt (u ^ (2 * n - 2) - 1) *
            Real.sqrt (u ^ (2 * n - 2) - 1) +
            u ^ (n - 2) * (((n : ℝ) - 1) * u ^ (2 * n - 3)) = Gval := by
        rw [Nat.cast_sub hn]
        have hidx : n - 2 - 1 = n - 3 := by omega
        rw [hidx]
        have hsq : Real.sqrt (u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1) =
            u ^ (2 * n - 2) - 1 := Real.mul_self_sqrt hsub.le
        push_cast; dsimp [Gval]
        calc
          ((n : ℝ) - 2) * u ^ (n - 3) * Real.sqrt (u ^ (2 * n - 2) - 1) *
              Real.sqrt (u ^ (2 * n - 2) - 1) +
              u ^ (n - 2) * (((n : ℝ) - 1) * u ^ (2 * n - 3))
            = ((n : ℝ) - 2) * u ^ (n - 3) *
                (Real.sqrt (u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1)) +
                ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3) := by ring
          _ = ((n : ℝ) - 2) * u ^ (n - 3) * (u ^ (2 * n - 2) - 1) +
                ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3) := by rw [hsq]
      rwa [heq_G] at hmul
    have hg1 : HasDerivAt (fun x => Gfun (T + x)) Gval 0 := by
      have h := (by simpa using hG_deriv : HasDerivAt Gfun Gval (T + 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add T)
      simpa [Function.comp_def] using h
    have hg2 : HasDerivAt (fun x => Gfun (T - x)) (-Gval) 0 := by
      have h := (by simpa using hG_deriv : HasDerivAt Gfun Gval (T - 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_sub T)
      simpa [Function.comp_def] using h
    have hsub' : HasDerivAt B' (R ^ (-((n - 1 : ℕ) : ℤ)) * ((n : ℝ) - 1) * (Gval - -Gval)) 0 := by
      simpa [B', Gfun, Pi.sub_def] using (hg1.sub hg2).const_mul (R ^ (-((n - 1 : ℕ) : ℤ)) * ((n : ℝ) - 1))
    have heq_B2 : R ^ (-((n - 1 : ℕ) : ℤ)) * ((n : ℝ) - 1) * (Gval - -Gval) =
        2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) * Gval := by ring
    rwa [heq_B2] at hsub'
  -- Now compute Ψ'(ε) and Ψ''(0) < 0!
  set Ψ' : ℝ → ℝ := fun ε => B' ε / B ε - (((n : ℝ) - 1) / (n : ℝ)) * (V' ε / V ε)
  have hΨ_deriv : ∀ ε : ℝ, |ε| < δ0 → HasDerivAt Ψ (Ψ' ε) ε := by
    intro ε hε
    have hdB := (hB_deriv ε hε).log (hB_pos ε hε).ne'
    have hdV := (hV_deriv ε hε).log (hV_pos ε hε).ne'
    exact hdB.sub (hdV.const_mul _)
  have hV'0 : V' 0 = 0 := by simp [V']
  have hB'0 : B' 0 = 0 := by simp [B']
  have hΨ'0 : Ψ' 0 = 0 := by simp [Ψ', hV'0, hB'0]
  have hB0_pos : 0 < B 0 := hB_pos 0 (by simpa using hδ0)
  have hV0_pos : 0 < V 0 := hV_pos 0 (by simpa using hδ0)
  have hmink : B 0 = (n : ℝ) * V 0 := catenoid_minkowski hn hu hF
  -- Derivative of Ψ' at 0:
  set B''0 := 2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) *
    (((n : ℝ) - 2) * u ^ (n - 3) * (u ^ (2 * n - 2) - 1) +
      ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3))
  set V''0 := 4 * ((n : ℝ) - 1) * R ^ (-(n : ℤ)) * u ^ (2 * n - 3) * Real.sqrt (u ^ (2 * n - 2) - 1)
  have hΨ'_deriv0 : HasDerivAt Ψ' ((B''0 - ((n : ℝ) - 1) * V''0) / B 0) 0 := by
    have hd1 : HasDerivAt (fun ε => B' ε / B ε) (B''0 / B 0) 0 := by
      have h := hB'_deriv0.div (hB_deriv 0 (by simpa using hδ0)) hB0_pos.ne'
      have heq : (B''0 * B 0 - B' 0 * B' 0) / (B 0) ^ 2 = B''0 / B 0 := by
        rw [hB'0]; field_simp [hB0_pos.ne']; ring
      simpa [Pi.div_def, heq] using h
    have hd2 : HasDerivAt (fun ε => V' ε / V ε) (V''0 / V 0) 0 := by
      have h := hV'_deriv0.div (hV_deriv 0 (by simpa using hδ0)) hV0_pos.ne'
      have heq : (V''0 * V 0 - V' 0 * V' 0) / (V 0) ^ 2 = V''0 / V 0 := by
        rw [hV'0]; field_simp [hV0_pos.ne']; ring
      simpa [Pi.div_def, heq] using h
    have hsub' : HasDerivAt Ψ' (B''0 / B 0 - (((n : ℝ) - 1) / (n : ℝ)) * (V''0 / V 0)) 0 := by
      simpa [Ψ', Pi.sub_def] using hd1.sub (hd2.const_mul (((n : ℝ) - 1) / (n : ℝ)))
    have heq : B''0 / B 0 - (((n : ℝ) - 1) / (n : ℝ)) * (V''0 / V 0) =
        (B''0 - ((n : ℝ) - 1) * V''0) / B 0 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hmink]
      field_simp [hV0_pos.ne', hn0]
    rwa [heq] at hsub'
  -- Evaluate B''0 - (n - 1) * V''0 < 0!
  have hΨ''_neg : (B''0 - ((n : ℝ) - 1) * V''0) / B 0 < 0 := by
    apply div_neg_of_neg_of_pos _ hB0_pos
    have hR_rel : R ^ (-(n : ℤ)) = R ^ (-((n - 1 : ℕ) : ℤ)) * (Real.sqrt (u ^ (2 * n - 2) - 1) / u ^ n) := by
      have h1 : (-(n : ℤ)) = -((n - 1 : ℕ) : ℤ) + (-1) := by omega
      rw [h1, zpow_add₀ hR_pos.ne', zpow_neg_one]
      congr 1; dsimp [R]; field_simp [hsqrt.ne', (pow_pos hu_pos n).ne']
    have h_identity : u ^ 3 * (B''0 - ((n : ℝ) - 1) * V''0) =
        2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) * u ^ n * ((n : ℝ) - u ^ (2 * n - 2)) := by
      dsimp [B''0, V''0]
      rw [hR_rel]
      have hsq : Real.sqrt (u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1) =
          u ^ (2 * n - 2) - 1 := Real.mul_self_sqrt hsub.le
      have hp1 : u ^ 3 * (u ^ (n - 2) * u ^ (2 * n - 3)) = u ^ n * u ^ (2 * n - 2) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hp2 : u ^ 3 * (u ^ (2 * n - 3) / u ^ n) = u ^ n := by
        field_simp [(pow_pos hu_pos n).ne']
        rw [← pow_add, ← pow_mul]; congr 1; omega
      by_cases hn2 : n = 2
      · subst hn2
        have hpow_a : u ^ (2 * 2 - 3) = u := by norm_num
        have hpow_b : u ^ (2 - 2) = 1 := by norm_num
        have hpow_c : u ^ (2 * 2 - 2) = u ^ 2 := by norm_num
        have hsq2' : Real.sqrt (u ^ 2 - 1) * Real.sqrt (u ^ 2 - 1) = u ^ 2 - 1 :=
          Real.mul_self_sqrt (by simpa [hpow_c] using hsub.le)
        simp only [Nat.cast_ofNat]
        rw [hpow_a, hpow_b, hpow_c]
        have h1 : (2 : ℝ) - 2 = 0 := by norm_num
        rw [h1]
        have h2 : u ^ 3 * (Real.sqrt (u ^ 2 - 1) / u ^ 2) * u * Real.sqrt (u ^ 2 - 1) =
            u ^ 2 * (u ^ 2 - 1) := by
          calc
            u ^ 3 * (Real.sqrt (u ^ 2 - 1) / u ^ 2) * u * Real.sqrt (u ^ 2 - 1)
              = (u ^ 4 / u ^ 2) * (Real.sqrt (u ^ 2 - 1) * Real.sqrt (u ^ 2 - 1)) := by ring
            _ = u ^ 2 * (u ^ 2 - 1) := by rw [hsq2']; field_simp [hu_pos.ne']
        calc
          u ^ 3 * (2 * (2 - 1) * R ^ (-((2 - 1 : ℕ) : ℤ)) * (0 * u ^ (2 - 3) * (u ^ 2 - 1) + (2 - 1) * 1 * u) -
              (2 - 1) * (4 * (2 - 1) * (R ^ (-((2 - 1 : ℕ) : ℤ)) * (Real.sqrt (u ^ 2 - 1) / u ^ 2)) * u *
                Real.sqrt (u ^ 2 - 1)))
            = 2 * R ^ (-((2 - 1 : ℕ) : ℤ)) * u ^ 4 -
                4 * R ^ (-((2 - 1 : ℕ) : ℤ)) * (u ^ 3 * (Real.sqrt (u ^ 2 - 1) / u ^ 2) * u * Real.sqrt (u ^ 2 - 1)) := by ring
          _ = 2 * R ^ (-((2 - 1 : ℕ) : ℤ)) * u ^ 4 -
                4 * R ^ (-((2 - 1 : ℕ) : ℤ)) * (u ^ 2 * (u ^ 2 - 1)) := by rw [h2]
          _ = 2 * (2 - 1) * R ^ (-((2 - 1 : ℕ) : ℤ)) * u ^ 2 * (2 - u ^ 2) := by ring
      · have hn3 : 3 ≤ n := by omega
        have hp3 : u ^ 3 * u ^ (n - 3) = u ^ n := by
          rw [← pow_add]; congr 1; omega
        calc
          u ^ 3 * (2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) *
              (((n : ℝ) - 2) * u ^ (n - 3) * (u ^ (2 * n - 2) - 1) +
                ((n : ℝ) - 1) * u ^ (n - 2) * u ^ (2 * n - 3)) -
              ((n : ℝ) - 1) * (4 * ((n : ℝ) - 1) *
                (R ^ (-((n - 1 : ℕ) : ℤ)) * (Real.sqrt (u ^ (2 * n - 2) - 1) / u ^ n)) *
                u ^ (2 * n - 3) * Real.sqrt (u ^ (2 * n - 2) - 1)))
            = 2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) *
                (((n : ℝ) - 2) * (u ^ 3 * u ^ (n - 3)) * (u ^ (2 * n - 2) - 1) +
                  ((n : ℝ) - 1) * (u ^ 3 * (u ^ (n - 2) * u ^ (2 * n - 3))) -
                  2 * ((n : ℝ) - 1) * (u ^ 3 * (u ^ (2 * n - 3) / u ^ n)) *
                    (Real.sqrt (u ^ (2 * n - 2) - 1) * Real.sqrt (u ^ (2 * n - 2) - 1))) := by ring
          _ = 2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) *
                (((n : ℝ) - 2) * u ^ n * (u ^ (2 * n - 2) - 1) +
                  ((n : ℝ) - 1) * (u ^ n * u ^ (2 * n - 2)) -
                  2 * ((n : ℝ) - 1) * u ^ n * (u ^ (2 * n - 2) - 1)) := by
              rw [hp3, hp1, hp2, hsq]
          _ = 2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) * u ^ n * ((n : ℝ) - u ^ (2 * n - 2)) := by
              ring
    have hrhs_neg : 2 * ((n : ℝ) - 1) * R ^ (-((n - 1 : ℕ) : ℤ)) * u ^ n * ((n : ℝ) - u ^ (2 * n - 2)) < 0 := by
      apply mul_neg_of_pos_of_neg
      · exact mul_pos (mul_pos (mul_pos two_pos (n_sub_one_pos hn)) (zpow_pos hR_pos _)) (pow_pos hu_pos n)
      · linarith
    have hu3 : 0 < u ^ 3 := pow_pos hu_pos 3
    nlinarith
  -- From Ψ'(0) = 0 and Ψ''(0) < 0, get δ ∈ (0, δ0) with Ψ(ε) < Ψ(0) for 0 < |ε| < δ!
  have hslope : Tendsto (fun ε : ℝ => (Ψ' ε - Ψ' 0) / (ε - 0)) (𝓝[≠] 0)
      (𝓝 ((B''0 - ((n : ℝ) - 1) * V''0) / B 0)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hΨ'_deriv0 |> fun h => by
      simpa [sub_zero, div_eq_inv_mul] using h
  have hev_neg : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Ψ' ε / ε < 0 := by
    have hlt := hslope.eventually (gt_mem_nhds hΨ''_neg)
    filter_upwards [hlt] with ε hε
    simpa [hΨ'0, sub_zero] using hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ1, hδ1, hδ1_prop⟩ := hev_neg
  set δ := min δ0 δ1
  refine ⟨δ, lt_min hδ0 hδ1, fun ε hε0 hεδ => ?_⟩
  have hε_lt0 : |ε| < δ0 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε_lt1 : |ε| < δ1 := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hΨ_lt : Ψ ε < Ψ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hε0) with hneg | hpos
    · -- ε < 0: by MVT on [ε, 0], Ψ(0) - Ψ(ε) = Ψ'(c) * (0 - ε) > 0 since Ψ'(c) > 0 for c ∈ (ε, 0)
      have hcont : ContinuousOn Ψ (Set.Icc ε 0) := fun x hx =>
        (hΨ_deriv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp hε_lt0).1, hδ0])).continuousAt.continuousWithinAt
      obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope Ψ Ψ' hneg hcont
        (fun x hx => hΨ_deriv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp hε_lt0).1, hδ0]))
      have hc_dist : dist c 0 < δ1 := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hcIoo.2]; linarith [hcIoo.1, (abs_lt.mp hε_lt1).1]
      have hc_div : Ψ' c / c < 0 := hδ1_prop hc_dist (ne_of_lt hcIoo.2)
      have hΨ'c_pos : 0 < Ψ' c := by
        have := mul_pos_of_neg_of_neg hc_div hcIoo.2
        rwa [div_mul_cancel₀ _ (ne_of_lt hcIoo.2)] at this
      have hslope_pos : 0 < (Ψ 0 - Ψ ε) / (0 - ε) := by rwa [← hc_eq]
      have := mul_pos hslope_pos (by linarith : 0 < 0 - ε)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
    · -- ε > 0: by MVT on [0, ε], Ψ(ε) - Ψ(0) = Ψ'(c) * ε < 0 since Ψ'(c) < 0 for c ∈ (0, ε)
      have hcont : ContinuousOn Ψ (Set.Icc 0 ε) := fun x hx =>
        (hΨ_deriv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp hε_lt0).2, hδ0])).continuousAt.continuousWithinAt
      obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope Ψ Ψ' hpos hcont
        (fun x hx => hΨ_deriv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, (abs_lt.mp hε_lt0).2, hδ0]))
      have hc_dist : dist c 0 < δ1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hcIoo.1]; linarith [hcIoo.2, (abs_lt.mp hε_lt1).2]
      have hc_div : Ψ' c / c < 0 := hδ1_prop hc_dist (ne_of_gt hcIoo.1)
      have hΨ'c_neg : Ψ' c < 0 := by
        have := mul_neg_of_neg_of_pos hc_div hcIoo.1
        rwa [div_mul_cancel₀ _ (ne_of_gt hcIoo.1)] at this
      have hslope_neg : (Ψ ε - Ψ 0) / (ε - 0) < 0 := by rwa [← hc_eq]
      have := mul_neg_of_neg_of_pos hslope_neg (by linarith : 0 < ε - 0)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
  -- Exponentiate Ψ ε < Ψ 0 to obtain catenoidMSSQuotient n u ε < catenoidMSSQuotient n u 0!
  have hexp_eq : ∀ x : ℝ, |x| < δ0 → Real.exp (Ψ x) = catenoidMSSQuotient n u x := by
    intro x hx
    dsimp [Ψ, catenoidMSSQuotient]
    rw [Real.exp_sub, Real.exp_log (hB_pos x hx), mul_comm, Real.exp_mul, Real.exp_log (hV_pos x hx)]
  rw [← hexp_eq ε hε_lt0, ← hexp_eq 0 (by simpa using hδ0)]
  exact Real.exp_lt_exp.mpr hΨ_lt

/-! ### 6. Main Theorem 5.6 Assembly -/

/-- Proof of **Theorem 5.6** (`fs:thm:crit-catenoid`, `fold_stability.tex:183–198`, Order #4). -/
theorem thm_5_6_crit_catenoid_proof (n : ℕ) (hn : 2 ≤ n) :
    (∃! u : ℝ, 1 < u ∧ catenoidF n u = 0) ∧
    (∀ u₁ u₂ : ℝ, 1 < u₁ → 1 < u₂ →
      catenoidG n u₁ = catenoidG n u₂ →
      catenoidF n u₁ + catenoidF n u₂ = 0 →
      u₁ = u₂) ∧
    (∀ u : ℝ, 1 < u → catenoidF n u = 0 →
      let T := catenoidTime n u
      let R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
      catenoidU0 n < u ∧
      ((n : ℝ) - 1) < u ^ (2 * n - 2) - 1 ∧
      catenoidTime n 1 = 0 ∧
      (∀ w : ℝ, 1 < w →
        HasDerivAt (catenoidTime n) (1 / Real.sqrt (w ^ (2 * n - 2) - 1)) w) ∧
      catenoidRadius n 0 = 1 ∧
      catenoidRadius n T = u ∧
      (∀ t : ℝ, t ∈ Set.Icc (-T) T →
        (catenoidRadius n t) ^ 2 + t ^ 2 ≤ R ^ 2) ∧
      (catenoidRadius n T) ^ 2 + T ^ 2 = R ^ 2 ∧
      (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (catenoidTime n (u + 1)) →
        HasDerivAt (catenoidRadius n)
          (Real.sqrt ((catenoidRadius n t) ^ (2 * n - 2) - 1)) t ∧
        HasDerivAt (fun s => Real.sqrt ((catenoidRadius n s) ^ (2 * n - 2) - 1))
          (((n : ℝ) - 1) * (catenoidRadius n t) ^ (2 * n - 3)) t) ∧
      Real.sqrt (u ^ (2 * n - 2) - 1) / u = 1 / T ∧
      catenoidShiftBdy n u 0 = (n : ℝ) * catenoidShiftVol n u 0 ∧
      catenoidBdyIISq n u < (n : ℝ) - 1 ∧
      catenoidConstBdyForm n u 1 (-1) < 0 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
        catenoidMSSQuotient n u ε < catenoidMSSQuotient n u 0)) := by
  refine ⟨exists_unique_catenoidF_zero hn, fun u₁ u₂ hu₁ hu₂ hg hF => no_asymmetric_collar hn hu₁ hu₂ hg hF, ?_⟩
  intro u hu hF
  dsimp only
  set T := catenoidTime n u
  set R := u ^ n / Real.sqrt (u ^ (2 * n - 2) - 1)
  have hu0_lt : catenoidU0 n < u := catenoidU0_lt_of_catenoidF_zero hn hu hF
  have hu_pow_gt : (n : ℝ) < u ^ (2 * n - 2) := by
    rw [← catenoidU0_pow_eq hn]
    exact pow_lt_pow_left₀ hu0_lt (catenoidU0_pos hn).le (by omega)
  have hrp_gt : (n : ℝ) - 1 < u ^ (2 * n - 2) - 1 := by linarith
  have hsub : 0 < u ^ (2 * n - 2) - 1 := pow_sub_one_pos hn hu
  have hsqrt : 0 < Real.sqrt (u ^ (2 * n - 2) - 1) := Real.sqrt_pos.mpr hsub
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hT_pos : 0 < T := catenoidTime_pos hn hu
  have hT_eq : T = u / Real.sqrt (u ^ (2 * n - 2) - 1) := by
    unfold catenoidF at hF; linarith
  have hR_eq : (catenoidRadius n T) ^ 2 + T ^ 2 = R ^ 2 := by
    rw [catenoidRadius_comp_time hn hu.le, hT_eq]
    dsimp [R]
    rw [div_pow, div_pow, Real.sq_sqrt hsub.le]
    have hpow : u ^ 2 * u ^ (2 * n - 2) = (u ^ n) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    field_simp [hsub.ne']
    rw [sub_add_cancel]
    exact hpow
  have hII_lt : catenoidBdyIISq n u < (n : ℝ) - 1 := by
    unfold catenoidBdyIISq
    rw [div_lt_iff₀ hsub]
    nlinarith [n_sub_one_pos hn]
  refine ⟨hu0_lt, hrp_gt, catenoidTime_one n, fun w hw => hasDerivAt_catenoidTime hn hw,
    catenoidRadius_zero hn, catenoidRadius_comp_time hn hu.le, ?_, hR_eq, ?_, ?_,
    catenoid_minkowski hn hu hF, hII_lt, ?_, catenoid_strict_mss_instability hn hu hF⟩
  · -- Containment in B^{n+1}: r(t)^2 + t^2 ≤ r(T)^2 + T^2 = R^2
    intro t ht
    rw [← hR_eq]
    have habs : |t| ≤ T := abs_le.mpr ht
    have hr_le : catenoidRadius n t ≤ catenoidRadius n T := by
      have hreq : catenoidRadius n t = catenoidRadius n |t| := by unfold catenoidRadius; rw [abs_abs]
      rw [hreq]
      rcases eq_or_lt_of_le habs with hEq | hLt
      · rw [hEq]
      · exact (strictMonoOn_catenoidRadius hn hu.le ⟨abs_nonneg t, habs⟩ ⟨hT_pos.le, le_rfl⟩ hLt).le
    have hr_nn : 0 ≤ catenoidRadius n t := by
      have hreq : catenoidRadius n t = catenoidRadius n |t| := by unfold catenoidRadius; rw [abs_abs]
      rw [hreq]
      exact le_trans zero_le_one (catenoidTime_comp_radius hn hu.le (abs_nonneg t) habs).2.1
    have hsq_t : t ^ 2 ≤ T ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_r : (catenoidRadius n t) ^ 2 ≤ (catenoidRadius n T) ^ 2 := by nlinarith
    linarith
  · -- Profile ODE derivatives on (0, t_n(u + 1))
    intro t ht
    exact ⟨hasDerivAt_catenoidRadius hn (by linarith) ht,
      hasDerivAt_catenoidRadius_deriv hn (by linarith) ht⟩
  · -- Free-boundary orthogonality: √(u^(2n-2) - 1) / u = 1 / T
    rw [hT_eq]
    field_simp [hu_pos.ne', hsqrt.ne']
  · -- Boundary form I(1, -1) < 0
    unfold catenoidConstBdyForm
    linarith

end CritCatenoidProof
end MSS251

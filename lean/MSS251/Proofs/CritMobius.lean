/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.CritMobius
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# MSS251.Proofs.CritMobius

Complete, unconditional proof of Theorem 5.7 (`fs:thm:crit-mobius`,
`fold_stability.tex:200–211`, Order #2).
-/

open scoped RealInnerProductSpace BigOperators
open MeasureTheory Set

namespace MSS251.CritMobiusProof

/-! ### Part 0: Elementary hyperbolic & coordinate helpers -/

private lemma my_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hd : HasDerivAt (fun t => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfn : (fun t => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
    funext t; exact (Real.sinh_eq t).symm
  rw [hfn] at hd
  convert hd using 1
  rw [Real.cosh_eq]; ring

private lemma my_hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hd : HasDerivAt (fun t => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfn : (fun t => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
    funext t; exact (Real.cosh_eq t).symm
  rw [hfn] at hd
  convert hd using 1
  rw [Real.sinh_eq]; ring

private lemma cosh_two_mul_cosh (x : ℝ) : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  have h1 := Real.cosh_two_mul x
  have h2 := Real.cosh_sq_sub_sinh_sq x
  linarith

private lemma cosh_two_mul_sinh (x : ℝ) : Real.cosh (2 * x) = 2 * Real.sinh x ^ 2 + 1 := by
  have h1 := Real.cosh_two_mul x
  have h2 := Real.cosh_sq_sub_sinh_sq x
  linarith

private lemma one_le_cosh_my (x : ℝ) : 1 ≤ Real.cosh x := by
  have h1 := Real.cosh_sq_sub_sinh_sq x
  have h2 := Real.cosh_pos x
  nlinarith [sq_nonneg (Real.sinh x)]

private lemma sinh_mono_my {a b : ℝ} (h : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma sinh_sq_mono {x y : ℝ} (h : |x| ≤ y) : Real.sinh x ^ 2 ≤ Real.sinh y ^ 2 := by
  have hle : x ≤ y := (abs_le.mp h).2
  have hge : -y ≤ x := (abs_le.mp h).1
  have h1 : Real.sinh x ≤ Real.sinh y := sinh_mono_my hle
  have h2 : -Real.sinh y ≤ Real.sinh x := by
    rw [← Real.sinh_neg]; exact sinh_mono_my hge
  nlinarith

private lemma cosh_sq_mono {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ^ 2 ≤ Real.cosh y ^ 2 := by
  have h1 := Real.cosh_sq_sub_sinh_sq x
  have h2 := Real.cosh_sq_sub_sinh_sq y
  linarith [sinh_sq_mono h]

private lemma toLp4_0 (a b c d : ℝ) : (WithLp.toLp 2 ![a, b, c, d] : Euc 4) 0 = a := rfl
private lemma toLp4_1 (a b c d : ℝ) : (WithLp.toLp 2 ![a, b, c, d] : Euc 4) 1 = b := rfl
private lemma toLp4_2 (a b c d : ℝ) : (WithLp.toLp 2 ![a, b, c, d] : Euc 4) 2 = c := rfl
private lemma toLp4_3 (a b c d : ℝ) : (WithLp.toLp 2 ![a, b, c, d] : Euc 4) 3 = d := rfl

private lemma inner_euc4 (u v : Euc 4) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_four, mul_comm]

private lemma norm_sq_euc4 (u : Euc 4) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc4]; ring

/-! ### Part 1: Exact algebraic values at `T = (1/2) log(2 + √3)` -/

private lemma two_plus_sqrt3_pos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity

private lemma exp_two_T : Real.exp (2 * mobiusT) = 2 + Real.sqrt 3 := by
  unfold mobiusT
  have h : 2 * (Real.log (2 + Real.sqrt 3) / 2) = Real.log (2 + Real.sqrt 3) := by ring
  rw [h, Real.exp_log two_plus_sqrt3_pos]

private lemma exp_neg_two_T : Real.exp (-(2 * mobiusT)) = 2 - Real.sqrt 3 := by
  rw [Real.exp_neg, exp_two_T]
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact inv_eq_of_mul_eq_one_right hprod

private lemma cosh_two_T : Real.cosh (2 * mobiusT) = 2 := by
  rw [Real.cosh_eq, exp_two_T, exp_neg_two_T]; ring

private lemma sinh_two_T : Real.sinh (2 * mobiusT) = Real.sqrt 3 := by
  rw [Real.sinh_eq, exp_two_T, exp_neg_two_T]; ring

private lemma cosh_four_T : Real.cosh (4 * mobiusT) = 7 := by
  have h : 4 * mobiusT = 2 * (2 * mobiusT) := by ring
  rw [h, cosh_two_mul_cosh, cosh_two_T]; norm_num

private lemma sinh_four_T : Real.sinh (4 * mobiusT) = 4 * Real.sqrt 3 := by
  have h : 4 * mobiusT = 2 * (2 * mobiusT) := by ring
  rw [h, Real.sinh_two_mul, sinh_two_T, cosh_two_T]; ring

private lemma mobiusT_pos : 0 < mobiusT := by
  unfold mobiusT
  have h1 : (1 : ℝ) < 2 + Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith
  exact div_pos (Real.log_pos h1) (by norm_num)

private lemma sinh_T_sq : Real.sinh mobiusT ^ 2 = 1 / 2 := by
  have h := cosh_two_mul_sinh mobiusT
  rw [cosh_two_T] at h
  linarith

private lemma cosh_T_sq : Real.cosh mobiusT ^ 2 = 3 / 2 := by
  have hsq : Real.cosh mobiusT ^ 2 - Real.sinh mobiusT ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq mobiusT
  linarith [sinh_T_sq]

private lemma cosh_T_eq_sqrt3_mul_sinh_T : Real.cosh mobiusT = Real.sqrt 3 * Real.sinh mobiusT := by
  have h1 : 0 < Real.cosh mobiusT := Real.cosh_pos mobiusT
  have h2 : 0 < Real.sinh mobiusT := sinh_pos_of_pos mobiusT_pos
  have h3 : 0 < Real.sqrt 3 * Real.sinh mobiusT := by positivity
  have hsq : Real.cosh mobiusT ^ 2 = (Real.sqrt 3 * Real.sinh mobiusT) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sinh_T_sq, cosh_T_sq]; norm_num
  nlinarith

lemma tanh_mobiusT : Real.tanh mobiusT = 1 / Real.sqrt 3 := by
  rw [Real.tanh_eq_sinh_div_cosh, cosh_T_eq_sqrt3_mul_sinh_T]
  have hs : Real.sinh mobiusT ≠ 0 := ne_of_gt (sinh_pos_of_pos mobiusT_pos)
  field_simp [hs]

lemma mobiusLambda_T : mobiusLambda mobiusT = Real.sqrt 3 := by
  unfold mobiusLambda
  rw [cosh_two_T, cosh_four_T]
  norm_num

/-! ### Part 2: Symmetries, derivatives, conformality, harmonicity, unit ball & free boundary -/

lemma mobiusX_symm (t θ : ℝ) :
    mobiusX (-t) (θ + Real.pi) = mobiusX t θ ∧
    mobiusX t (θ + 2 * Real.pi) = mobiusX t θ := by
  have h2t : 2 * (-t) = -(2 * t) := by ring
  have h2p : 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi := by ring
  have h4p : 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi := by ring
  constructor
  · ext i
    fin_cases i
    · change (2 * Real.sinh (-t) * Real.cos (θ + Real.pi)) / Real.sqrt 6 =
        (2 * Real.sinh t * Real.cos θ) / Real.sqrt 6
      rw [Real.sinh_neg, Real.cos_add_pi]; ring
    · change (2 * Real.sinh (-t) * Real.sin (θ + Real.pi)) / Real.sqrt 6 =
        (2 * Real.sinh t * Real.sin θ) / Real.sqrt 6
      rw [Real.sinh_neg, Real.sin_add_pi]; ring
    · change (Real.cosh (2 * (-t)) * Real.cos (2 * (θ + Real.pi))) / Real.sqrt 6 = _
      rw [h2t, Real.cosh_neg, h2p, Real.cos_add_two_pi]; rfl
    · change (Real.cosh (2 * (-t)) * Real.sin (2 * (θ + Real.pi))) / Real.sqrt 6 = _
      rw [h2t, Real.cosh_neg, h2p, Real.sin_add_two_pi]; rfl
  · ext i
    fin_cases i
    · change (2 * Real.sinh t * Real.cos (θ + 2 * Real.pi)) / Real.sqrt 6 = _
      rw [Real.cos_add_two_pi]; rfl
    · change (2 * Real.sinh t * Real.sin (θ + 2 * Real.pi)) / Real.sqrt 6 = _
      rw [Real.sin_add_two_pi]; rfl
    · change (Real.cosh (2 * t) * Real.cos (2 * (θ + 2 * Real.pi))) / Real.sqrt 6 = _
      rw [h4p, Real.cos_add_two_pi, Real.cos_add_two_pi]; rfl
    · change (Real.cosh (2 * t) * Real.sin (2 * (θ + 2 * Real.pi))) / Real.sqrt 6 = _
      rw [h4p, Real.sin_add_two_pi, Real.sin_add_two_pi]; rfl

private lemma hasDerivAt_euc4 {f : ℝ → Euc 4} {v : Euc 4} {x : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s => f s i) (v i) x) :
    HasDerivAt f v x := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] Euc 4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => fun i : Fin 4 => f s i) (fun i : Fin 4 => v i) x := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun s => fun i : Fin 4 => f s i)
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v i)) x :=
      hasFDerivAt_pi.mpr fun i => (hasDerivAt_iff_hasFDerivAt.mp (h i))
    convert hfd using 1
    ext i; simp
  have hcomp : HasDerivAt (fun s => e (fun i => f s i)) (e (fun i => v i)) x :=
    e.hasFDerivAt.comp_hasDerivAt x hpi
  simpa [e] using hcomp

lemma mobiusX_hasDerivAt_t (t θ : ℝ) :
    HasDerivAt (fun s => mobiusX s θ) (mobiusXt t θ) t := by
  apply hasDerivAt_euc4
  intro i
  fin_cases i
  · change HasDerivAt (fun s => (2 * Real.sinh s * Real.cos θ) / Real.sqrt 6)
      ((2 * Real.cosh t * Real.cos θ) / Real.sqrt 6) t
    exact (((my_hasDerivAt_sinh t).const_mul 2).mul_const (Real.cos θ)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun s => (2 * Real.sinh s * Real.sin θ) / Real.sqrt 6)
      ((2 * Real.cosh t * Real.sin θ) / Real.sqrt 6) t
    exact (((my_hasDerivAt_sinh t).const_mul 2).mul_const (Real.sin θ)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun s => (Real.cosh (2 * s) * Real.cos (2 * θ)) / Real.sqrt 6)
      ((2 * Real.sinh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6) t
    have h2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h := (((my_hasDerivAt_cosh (2 * t)).comp t h2).mul_const (Real.cos (2 * θ))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun s => (Real.cosh (2 * s) * Real.sin (2 * θ)) / Real.sqrt 6)
      ((2 * Real.sinh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6) t
    have h2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h := (((my_hasDerivAt_cosh (2 * t)).comp t h2).mul_const (Real.sin (2 * θ))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)

lemma mobiusX_hasDerivAt_θ (t θ : ℝ) :
    HasDerivAt (fun φ => mobiusX t φ) (mobiusXθ t θ) θ := by
  apply hasDerivAt_euc4
  intro i
  fin_cases i
  · change HasDerivAt (fun φ => (2 * Real.sinh t * Real.cos φ) / Real.sqrt 6)
      ((-2 * Real.sinh t * Real.sin θ) / Real.sqrt 6) θ
    exact (((Real.hasDerivAt_cos θ).const_mul (2 * Real.sinh t)).div_const (Real.sqrt 6)).congr_deriv (by ring)
  · change HasDerivAt (fun φ => (2 * Real.sinh t * Real.sin φ) / Real.sqrt 6)
      ((2 * Real.sinh t * Real.cos θ) / Real.sqrt 6) θ
    exact ((Real.hasDerivAt_sin θ).const_mul (2 * Real.sinh t)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun φ => (Real.cosh (2 * t) * Real.cos (2 * φ)) / Real.sqrt 6)
      ((-2 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6) θ
    have h2 : HasDerivAt (fun φ => 2 * φ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have h := (((Real.hasDerivAt_cos (2 * θ)).comp θ h2).const_mul (Real.cosh (2 * t))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun φ => (Real.cosh (2 * t) * Real.sin (2 * φ)) / Real.sqrt 6)
      ((2 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6) θ
    have h2 : HasDerivAt (fun φ => 2 * φ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have h := (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (Real.cosh (2 * t))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)

lemma mobiusXt_hasDerivAt_t (t θ : ℝ) :
    HasDerivAt (fun s => mobiusXt s θ) (mobiusXtt t θ) t := by
  apply hasDerivAt_euc4
  intro i
  fin_cases i
  · change HasDerivAt (fun s => (2 * Real.cosh s * Real.cos θ) / Real.sqrt 6)
      ((2 * Real.sinh t * Real.cos θ) / Real.sqrt 6) t
    exact (((my_hasDerivAt_cosh t).const_mul 2).mul_const (Real.cos θ)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun s => (2 * Real.cosh s * Real.sin θ) / Real.sqrt 6)
      ((2 * Real.sinh t * Real.sin θ) / Real.sqrt 6) t
    exact (((my_hasDerivAt_cosh t).const_mul 2).mul_const (Real.sin θ)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun s => (2 * Real.sinh (2 * s) * Real.cos (2 * θ)) / Real.sqrt 6)
      ((4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6) t
    have h2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h := ((((my_hasDerivAt_sinh (2 * t)).comp t h2).const_mul 2).mul_const (Real.cos (2 * θ))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun s => (2 * Real.sinh (2 * s) * Real.sin (2 * θ)) / Real.sqrt 6)
      ((4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6) t
    have h2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h := ((((my_hasDerivAt_sinh (2 * t)).comp t h2).const_mul 2).mul_const (Real.sin (2 * θ))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)

lemma mobiusXθ_hasDerivAt_θ (t θ : ℝ) :
    HasDerivAt (fun φ => mobiusXθ t φ) (mobiusXθθ t θ) θ := by
  apply hasDerivAt_euc4
  intro i
  fin_cases i
  · change HasDerivAt (fun φ => (-2 * Real.sinh t * Real.sin φ) / Real.sqrt 6)
      ((-2 * Real.sinh t * Real.cos θ) / Real.sqrt 6) θ
    exact ((Real.hasDerivAt_sin θ).const_mul (-2 * Real.sinh t)).div_const (Real.sqrt 6)
  · change HasDerivAt (fun φ => (2 * Real.sinh t * Real.cos φ) / Real.sqrt 6)
      ((-2 * Real.sinh t * Real.sin θ) / Real.sqrt 6) θ
    exact (((Real.hasDerivAt_cos θ).const_mul (2 * Real.sinh t)).div_const (Real.sqrt 6)).congr_deriv (by ring)
  · change HasDerivAt (fun φ => (-2 * Real.cosh (2 * t) * Real.sin (2 * φ)) / Real.sqrt 6)
      ((-4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6) θ
    have h2 : HasDerivAt (fun φ => 2 * φ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have h := (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (-2 * Real.cosh (2 * t))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)
  · change HasDerivAt (fun φ => (2 * Real.cosh (2 * t) * Real.cos (2 * φ)) / Real.sqrt 6)
      ((-4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6) θ
    have h2 : HasDerivAt (fun φ => 2 * φ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have h := (((Real.hasDerivAt_cos (2 * θ)).comp θ h2).const_mul (2 * Real.cosh (2 * t))).div_const (Real.sqrt 6)
    exact h.congr_deriv (by ring)

lemma mobiusX_harmonic (t θ : ℝ) : mobiusXtt t θ + mobiusXθθ t θ = 0 := by
  ext i
  fin_cases i
  · change (2 * Real.sinh t * Real.cos θ) / Real.sqrt 6 + (-2 * Real.sinh t * Real.cos θ) / Real.sqrt 6 = 0; ring
  · change (2 * Real.sinh t * Real.sin θ) / Real.sqrt 6 + (-2 * Real.sinh t * Real.sin θ) / Real.sqrt 6 = 0; ring
  · change (4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6 + (-4 * Real.cosh (2 * t) * Real.cos (2 * θ)) / Real.sqrt 6 = 0; ring
  · change (4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6 + (-4 * Real.cosh (2 * t) * Real.sin (2 * θ)) / Real.sqrt 6 = 0; ring

lemma mobiusLambda_pos (t : ℝ) : 0 < mobiusLambda t := by
  unfold mobiusLambda
  apply Real.sqrt_pos.mpr
  have h1 : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  have h2 : 0 < Real.cosh (4 * t) := Real.cosh_pos (4 * t)
  linarith

lemma mobiusLambda_sq (t : ℝ) :
    (mobiusLambda t) ^ 2 = (Real.cosh (2 * t) + Real.cosh (4 * t)) / 3 := by
  unfold mobiusLambda
  apply Real.sq_sqrt
  have h1 : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  have h2 : 0 < Real.cosh (4 * t) := Real.cosh_pos (4 * t)
  linarith

lemma mobiusX_conformal (t θ : ℝ) :
    inner ℝ (mobiusXt t θ) (mobiusXθ t θ) = 0 ∧
    ‖mobiusXt t θ‖ ^ 2 = (mobiusLambda t) ^ 2 ∧
    ‖mobiusXθ t θ‖ ^ 2 = (mobiusLambda t) ^ 2 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc2 : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have hch2 : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := cosh_two_mul_cosh t
  have hsh2 : Real.cosh (2 * t) = 2 * Real.sinh t ^ 2 + 1 := cosh_two_mul_sinh t
  have hch4 : Real.cosh (4 * t) = 2 * Real.cosh (2 * t) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, cosh_two_mul_cosh]
  have hsh4 : Real.cosh (4 * t) = 2 * Real.sinh (2 * t) ^ 2 + 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, cosh_two_mul_sinh]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_euc4]
    simp only [mobiusXt, mobiusXθ, toLp4_0, toLp4_1, toLp4_2, toLp4_3]
    ring
  · rw [norm_sq_euc4, mobiusLambda_sq]
    simp only [mobiusXt, toLp4_0, toLp4_1, toLp4_2, toLp4_3, div_pow, h6]
    have hnum : (2 * Real.cosh t * Real.cos θ) ^ 2 + (2 * Real.cosh t * Real.sin θ) ^ 2 +
        (2 * Real.sinh (2 * t) * Real.cos (2 * θ)) ^ 2 +
        (2 * Real.sinh (2 * t) * Real.sin (2 * θ)) ^ 2 =
        4 * Real.cosh t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
        4 * Real.sinh (2 * t) ^ 2 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
    rw [hc1, hc2, mul_one, mul_one] at hnum
    linarith
  · rw [norm_sq_euc4, mobiusLambda_sq]
    simp only [mobiusXθ, toLp4_0, toLp4_1, toLp4_2, toLp4_3, div_pow, h6]
    have hnum : (-2 * Real.sinh t * Real.sin θ) ^ 2 + (2 * Real.sinh t * Real.cos θ) ^ 2 +
        (-2 * Real.cosh (2 * t) * Real.sin (2 * θ)) ^ 2 +
        (2 * Real.cosh (2 * t) * Real.cos (2 * θ)) ^ 2 =
        4 * Real.sinh t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
        4 * Real.cosh (2 * t) ^ 2 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
    rw [hc1, hc2, mul_one, mul_one] at hnum
    linarith

lemma mobiusX_norm_sq (t θ : ℝ) :
    ‖mobiusX t θ‖ ^ 2 = (4 * Real.sinh t ^ 2 + Real.cosh (2 * t) ^ 2) / 6 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc2 : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  rw [norm_sq_euc4]
  simp only [mobiusX, toLp4_0, toLp4_1, toLp4_2, toLp4_3, div_pow, h6]
  have hnum : (2 * Real.sinh t * Real.cos θ) ^ 2 + (2 * Real.sinh t * Real.sin θ) ^ 2 +
      (Real.cosh (2 * t) * Real.cos (2 * θ)) ^ 2 + (Real.cosh (2 * t) * Real.sin (2 * θ)) ^ 2 =
      4 * Real.sinh t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
      Real.cosh (2 * t) ^ 2 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
  rw [hc1, hc2, mul_one, mul_one] at hnum
  linarith

lemma mobiusX_in_ball (t θ : ℝ) (ht : t ∈ Set.Icc (-mobiusT) mobiusT) :
    ‖mobiusX t θ‖ ≤ 1 := by
  have hsq : ‖mobiusX t θ‖ ^ 2 ≤ 1 := by
    rw [mobiusX_norm_sq]
    have habs : |t| ≤ mobiusT := abs_le.mpr ht
    have hsh : Real.sinh t ^ 2 ≤ Real.sinh mobiusT ^ 2 := sinh_sq_mono habs
    have hch : Real.cosh (2 * t) ^ 2 ≤ Real.cosh (2 * mobiusT) ^ 2 := by
      apply cosh_sq_mono
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [sinh_T_sq] at hsh
    rw [cosh_two_T] at hch
    linarith
  nlinarith [norm_nonneg (mobiusX t θ)]

lemma mobiusX_bdy (θ : ℝ) :
    ‖mobiusX mobiusT θ‖ = 1 ∧
    mobiusXt mobiusT θ = Real.sqrt 3 • mobiusX mobiusT θ := by
  constructor
  · have hsq : ‖mobiusX mobiusT θ‖ ^ 2 = 1 := by
      rw [mobiusX_norm_sq, sinh_T_sq, cosh_two_T]; norm_num
    nlinarith [norm_nonneg (mobiusX mobiusT θ)]
  · ext i
    fin_cases i
    · change (2 * Real.cosh mobiusT * Real.cos θ) / Real.sqrt 6 =
        Real.sqrt 3 * ((2 * Real.sinh mobiusT * Real.cos θ) / Real.sqrt 6)
      rw [cosh_T_eq_sqrt3_mul_sinh_T]; ring
    · change (2 * Real.cosh mobiusT * Real.sin θ) / Real.sqrt 6 =
        Real.sqrt 3 * ((2 * Real.sinh mobiusT * Real.sin θ) / Real.sqrt 6)
      rw [cosh_T_eq_sqrt3_mul_sinh_T]; ring
    · change (2 * Real.sinh (2 * mobiusT) * Real.cos (2 * θ)) / Real.sqrt 6 =
        Real.sqrt 3 * ((Real.cosh (2 * mobiusT) * Real.cos (2 * θ)) / Real.sqrt 6)
      rw [sinh_two_T, cosh_two_T]; ring
    · change (2 * Real.sinh (2 * mobiusT) * Real.sin (2 * θ)) / Real.sqrt 6 =
        Real.sqrt 3 * ((Real.cosh (2 * mobiusT) * Real.sin (2 * θ)) / Real.sqrt 6)
      rw [sinh_two_T, cosh_two_T]; ring

/-! ### Part 3: Boundary normal curvature `‖II(ν, ν)‖² = 2/9` and `I(cos θ) = -(4/9) π √3` -/

lemma mobiusBdyII_norm_sq (θ : ℝ) : ‖mobiusBdyII θ‖ ^ 2 = 2 / 9 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc2 : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have hlam : mobiusLambda mobiusT = Real.sqrt 3 := mobiusLambda_T
  have hXt : mobiusXt mobiusT θ = Real.sqrt 3 • mobiusX mobiusT θ := (mobiusX_bdy θ).2
  have he1 : (mobiusLambda mobiusT)⁻¹ • mobiusXt mobiusT θ = mobiusX mobiusT θ := by
    rw [hlam, hXt, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hacc_e1 : inner ℝ (mobiusXtt mobiusT θ) (mobiusX mobiusT θ) = 3 := by
    rw [inner_euc4]
    simp only [mobiusXtt, mobiusX, toLp4_0, toLp4_1, toLp4_2, toLp4_3]
    have hnum :
        (2 * Real.sinh mobiusT * Real.cos θ) / Real.sqrt 6 * ((2 * Real.sinh mobiusT * Real.cos θ) / Real.sqrt 6) +
        (2 * Real.sinh mobiusT * Real.sin θ) / Real.sqrt 6 * ((2 * Real.sinh mobiusT * Real.sin θ) / Real.sqrt 6) +
        (4 * Real.cosh (2 * mobiusT) * Real.cos (2 * θ)) / Real.sqrt 6 * ((Real.cosh (2 * mobiusT) * Real.cos (2 * θ)) / Real.sqrt 6) +
        (4 * Real.cosh (2 * mobiusT) * Real.sin (2 * θ)) / Real.sqrt 6 * ((Real.cosh (2 * mobiusT) * Real.sin (2 * θ)) / Real.sqrt 6) =
        (4 * Real.sinh mobiusT ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
         4 * Real.cosh (2 * mobiusT) ^ 2 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2)) / Real.sqrt 6 ^ 2 := by
      ring
    rw [hnum, hc1, hc2, h6, sinh_T_sq, cosh_two_T]; norm_num
  have hacc_e2 : inner ℝ (mobiusXtt mobiusT θ) (mobiusXθ mobiusT θ) = 0 := by
    rw [inner_euc4]
    simp only [mobiusXtt, mobiusXθ, toLp4_0, toLp4_1, toLp4_2, toLp4_3]
    ring
  have hXtt_sq : ‖mobiusXtt mobiusT θ‖ ^ 2 = 11 := by
    rw [norm_sq_euc4]
    simp only [mobiusXtt, toLp4_0, toLp4_1, toLp4_2, toLp4_3, div_pow, h6]
    have hnum :
        (2 * Real.sinh mobiusT * Real.cos θ) ^ 2 + (2 * Real.sinh mobiusT * Real.sin θ) ^ 2 +
        (4 * Real.cosh (2 * mobiusT) * Real.cos (2 * θ)) ^ 2 +
        (4 * Real.cosh (2 * mobiusT) * Real.sin (2 * θ)) ^ 2 =
        4 * Real.sinh mobiusT ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
        16 * Real.cosh (2 * mobiusT) ^ 2 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by
      ring
    rw [hc1, hc2, mul_one, mul_one, sinh_T_sq, cosh_two_T] at hnum
    rw [cosh_two_T]
    linarith
  have hX_sq : ‖mobiusX mobiusT θ‖ ^ 2 = 1 := by
    rw [(mobiusX_bdy θ).1]; norm_num
  have hII : mobiusBdyII θ = (1 / 3 : ℝ) • mobiusXtt mobiusT θ - mobiusX mobiusT θ := by
    unfold mobiusBdyII
    dsimp only
    rw [he1, hlam, h3, inner_smul_left, inner_smul_left, inner_smul_right, hacc_e1, hacc_e2]
    simp only [RCLike.conj_to_real, mul_zero, zero_smul, sub_zero]
    have : (3 : ℝ)⁻¹ * 3 = 1 := by norm_num
    rw [this, one_smul, one_div]
  have hacc_e1' : inner ℝ (mobiusX mobiusT θ) (mobiusXtt mobiusT θ) = 3 := by
    rw [real_inner_comm, hacc_e1]
  rw [hII, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hXtt_sq, hX_sq, hacc_e1, hacc_e1']
  norm_num

private lemma integral_const_zero_two_pi (c : ℝ) :
    ∫ _ in (0 : ℝ)..(2 * Real.pi), c = 2 * Real.pi * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

private lemma integral_cos_zero_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
  rw [h, Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma integral_cos_sq_zero_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) (Real.cos x ^ 2) x := by
    intro x _
    have h2 : HasDerivAt (fun t => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h := ((hasDerivAt_id x).div_const 2).add (((Real.hasDerivAt_sin (2 * x)).comp x h2).div_const 4)
    refine h.congr_deriv ?_
    have hc : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
    linarith
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
  rw [h, show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_two_pi, mul_zero, Real.sin_zero]
  ring

private lemma integral_sin_sq_zero_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have hfun : ∀ θ : ℝ, Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := fun θ => by
    linarith [Real.cos_sq_add_sin_sq θ]
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 2).intervalIntegrable _ _),
    integral_const_zero_two_pi, mul_one, integral_cos_sq_zero_two_pi]
  ring

private lemma integral_cos_cube_zero_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin t - Real.sin t ^ 3 / 3) (Real.cos x ^ 3) x := by
    intro x _
    have h1 := Real.hasDerivAt_sin x
    have h2 := ((h1.pow 3).div_const 3)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    have hcs : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
    linear_combination -Real.cos x * hcs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 3).intervalIntegrable _ _)
  rw [h]; simp [Real.sin_two_pi, Real.sin_zero]

lemma mobiusBdyForm_cos : mobiusBdyForm Real.cos = -(4 / 9 : ℝ) * Real.pi * Real.sqrt 3 := by
  unfold mobiusBdyForm
  dsimp only
  have hL : (∫ _ in (0 : ℝ)..(2 * Real.pi), mobiusLambda mobiusT) = 2 * Real.pi * Real.sqrt 3 := by
    rw [mobiusLambda_T, integral_const_zero_two_pi]
  have hmean : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * mobiusLambda mobiusT) = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_cos_zero_two_pi, zero_mul]
  rw [hL, hmean, zero_pow (by norm_num), mul_zero, add_zero]
  have hfun : ∀ θ,
      ((deriv Real.cos θ / mobiusLambda mobiusT) ^ 2 +
        (‖mobiusBdyII θ‖ ^ 2 - 1) * Real.cos θ ^ 2) * mobiusLambda mobiusT =
      (Real.sqrt 3 / 3) * Real.sin θ ^ 2 - (7 * Real.sqrt 3 / 9) * Real.cos θ ^ 2 := by
    intro θ
    rw [Real.deriv_cos, mobiusLambda_T, mobiusBdyII_norm_sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ : ℝ => (Real.sqrt 3 / 3) * Real.sin θ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => (7 * Real.sqrt 3 / 9) * Real.cos θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_zero_two_pi, integral_cos_sq_zero_two_pi]
  ring

/-! ### Part 4: Exact area & length at `ε = 0` and strict MSS instability for `0 < |ε| < 1/20` -/

private noncomputable def areaPrim (u : ℝ) : ℝ :=
  Real.sinh (2 * u) / 6 + Real.sinh (4 * u) / 12

private lemma hasDerivAt_areaPrim (u : ℝ) :
    HasDerivAt areaPrim ((mobiusLambda u) ^ 2) u := by
  unfold areaPrim
  rw [mobiusLambda_sq]
  have h2 : HasDerivAt (fun x => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  have h4 : HasDerivAt (fun x => 4 * x) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
  have ha := ((my_hasDerivAt_sinh (2 * u)).comp u h2).div_const 6
  have hb := ((my_hasDerivAt_sinh (4 * u)).comp u h4).div_const 12
  exact (ha.add hb).congr_deriv (by ring)

private lemma areaPrim_neg (u : ℝ) : areaPrim (-u) = -areaPrim u := by
  unfold areaPrim
  rw [show 2 * (-u) = -(2 * u) by ring, show 4 * (-u) = -(4 * u) by ring,
    Real.sinh_neg, Real.sinh_neg]
  ring

private lemma areaPrim_T : areaPrim mobiusT = Real.sqrt 3 / 2 := by
  unfold areaPrim
  rw [sinh_two_T, sinh_four_T]
  ring

private lemma mobiusDeformedArea_eq (ε : ℝ) :
    mobiusDeformedArea ε =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (areaPrim (mobiusT + ε * Real.cos θ) + areaPrim (mobiusT - ε * Real.cos θ)) := by
  unfold mobiusDeformedArea
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hint : IntervalIntegrable (fun t => (mobiusLambda t) ^ 2) volume
      (-mobiusT + ε * Real.cos θ) (mobiusT + ε * Real.cos θ) := by
    have hcont : Continuous (fun t => (mobiusLambda t) ^ 2) := by
      simp_rw [mobiusLambda_sq]
      exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const 3
    exact hcont.intervalIntegrable _ _
  dsimp only
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_areaPrim x) hint]
  have hneg : -mobiusT + ε * Real.cos θ = -(mobiusT - ε * Real.cos θ) := by ring
  rw [hneg, areaPrim_neg]; ring

lemma mobiusDeformedArea_zero : mobiusDeformedArea 0 = Real.pi * Real.sqrt 3 := by
  rw [mobiusDeformedArea_eq]
  simp only [zero_mul, add_zero, sub_zero, areaPrim_T]
  rw [integral_const_zero_two_pi]
  ring

private lemma mobiusDeformedLength_eq (ε : ℝ) :
    mobiusDeformedLength ε =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        mobiusLambda (mobiusT + ε * Real.cos θ) * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2) := by
  unfold mobiusDeformedLength
  apply intervalIntegral.integral_congr
  intro θ _
  set t := mobiusT + ε * Real.cos θ
  have hconf := mobiusX_conformal t θ
  have hnorm_sq : ‖(-ε * Real.sin θ) • mobiusXt t θ + mobiusXθ t θ‖ ^ 2 =
      (mobiusLambda t * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hconf1' : inner ℝ (mobiusXθ t θ) (mobiusXt t θ) = 0 := by
      rw [real_inner_comm, hconf.1]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hconf.1, hconf1', hconf.2.1, hconf.2.2, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpos : 0 ≤ mobiusLambda t * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2) := by
    have := le_of_lt (mobiusLambda_pos t)
    positivity
  nlinarith [norm_nonneg ((-ε * Real.sin θ) • mobiusXt t θ + mobiusXθ t θ)]

lemma mobiusDeformedLength_zero : mobiusDeformedLength 0 = 2 * Real.pi * Real.sqrt 3 := by
  rw [mobiusDeformedLength_eq]
  simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_one, mul_one,
    mobiusLambda_T]
  rw [integral_const_zero_two_pi]

private lemma cosh_ge_quad (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.sinh y - y := by
    intro y hy
    have hd : ∀ z ∈ Set.Icc (0 : ℝ) y, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh z - 1) z :=
      fun z _ => (my_hasDerivAt_sinh z).sub (hasDerivAt_id z)
    have hmono : MonotoneOn (fun t => Real.sinh t - t) (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        ((Real.continuous_sinh.sub continuous_id).continuousOn)
        (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [(hd z (interior_subset hz)).deriv]
          linarith [one_le_cosh_my z])
    have := hmono ⟨le_refl 0, hy⟩ ⟨hy, le_refl y⟩ hy
    simpa using this
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.cosh y - (1 + y ^ 2 / 2) := by
    intro y hy
    have hd : ∀ z ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt (fun t => Real.cosh t - (1 + t ^ 2 / 2)) (Real.sinh z - z) z := by
      intro z _
      have hsq : HasDerivAt (fun t => 1 + t ^ 2 / 2) z z :=
        ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
      exact (my_hasDerivAt_cosh z).sub hsq
    have hmono : MonotoneOn (fun t => Real.cosh t - (1 + t ^ 2 / 2)) (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        ((Real.continuous_cosh.sub (continuous_const.add ((continuous_id.pow 2).div_const 2))).continuousOn)
        (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [(hd z (interior_subset hz)).deriv]
          exact h1 z (interior_subset hz).1)
    have := hmono ⟨le_refl 0, hy⟩ ⟨hy, le_refl y⟩ hy
    simpa using this
  rcases le_total 0 x with hx | hx
  · linarith [h2 x hx]
  · have := h2 (-x) (by linarith)
    rw [Real.cosh_neg] at this
    linarith

private lemma area_integrand_lower (h : ℝ) :
    Real.sqrt 3 + 6 * Real.sqrt 3 * h ^ 2 ≤
      areaPrim (mobiusT + h) + areaPrim (mobiusT - h) := by
  unfold areaPrim
  have h2 : Real.sinh (2 * (mobiusT + h)) + Real.sinh (2 * (mobiusT - h)) =
      2 * Real.sinh (2 * mobiusT) * Real.cosh (2 * h) := by
    rw [show 2 * (mobiusT + h) = 2 * mobiusT + 2 * h by ring,
      show 2 * (mobiusT - h) = 2 * mobiusT - 2 * h by ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have h4 : Real.sinh (4 * (mobiusT + h)) + Real.sinh (4 * (mobiusT - h)) =
      2 * Real.sinh (4 * mobiusT) * Real.cosh (4 * h) := by
    rw [show 4 * (mobiusT + h) = 4 * mobiusT + 4 * h by ring,
      show 4 * (mobiusT - h) = 4 * mobiusT - 4 * h by ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hsum :
      (Real.sinh (2 * (mobiusT + h)) / 6 + Real.sinh (4 * (mobiusT + h)) / 12) +
      (Real.sinh (2 * (mobiusT - h)) / 6 + Real.sinh (4 * (mobiusT - h)) / 12) =
      (Real.sinh (2 * (mobiusT + h)) + Real.sinh (2 * (mobiusT - h))) / 6 +
      (Real.sinh (4 * (mobiusT + h)) + Real.sinh (4 * (mobiusT - h))) / 12 := by ring
  rw [hsum, h2, h4, sinh_two_T, sinh_four_T]
  have hc2 := cosh_ge_quad (2 * h)
  have hc4 := cosh_ge_quad (4 * h)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  nlinarith

private lemma mobiusDeformedArea_lower (ε : ℝ) :
    Real.pi * Real.sqrt 3 * (1 + 3 * ε ^ 2) ≤ mobiusDeformedArea ε := by
  rw [mobiusDeformedArea_eq]
  have hcont_lhs : Continuous (fun θ : ℝ => Real.sqrt 3 + 6 * Real.sqrt 3 * (ε * Real.cos θ) ^ 2) := by
    fun_prop
  have hcont_rhs : Continuous (fun θ : ℝ =>
      areaPrim (mobiusT + ε * Real.cos θ) + areaPrim (mobiusT - ε * Real.cos θ)) := by
    unfold areaPrim; fun_prop
  have hle :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt 3 + 6 * Real.sqrt 3 * (ε * Real.cos θ) ^ 2)) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (areaPrim (mobiusT + ε * Real.cos θ) + areaPrim (mobiusT - ε * Real.cos θ))) :=
    intervalIntegral.integral_mono_on (by positivity) (hcont_lhs.intervalIntegrable _ _)
      (hcont_rhs.intervalIntegrable _ _) (fun θ _ => area_integrand_lower (ε * Real.cos θ))
  have hlhs :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt 3 + 6 * Real.sqrt 3 * (ε * Real.cos θ) ^ 2)) =
      2 * Real.pi * Real.sqrt 3 * (1 + 3 * ε ^ 2) := by
    have hfun : ∀ θ : ℝ,
        Real.sqrt 3 + 6 * Real.sqrt 3 * (ε * Real.cos θ) ^ 2 =
        Real.sqrt 3 + (6 * Real.sqrt 3 * ε ^ 2) * Real.cos θ ^ 2 := by intro θ; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => (6 * Real.sqrt 3 * ε ^ 2) * Real.cos θ ^ 2).intervalIntegrable _ _),
      integral_const_zero_two_pi, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
    ring
  linarith

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
  linarith

private lemma exp_upper_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have haux : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 12 := by
    intro y hy0 hy1
    have h4 : ∀ z ∈ Set.Icc (0 : ℝ) y, Real.exp z ≤ 2 := fun z hz =>
      le_trans (Real.exp_le_exp.mpr (le_trans hz.2 hy1)) exp_half_le_two
    have h3 : ∀ z ∈ Set.Icc (0 : ℝ) y, Real.exp z ≤ 1 + 2 * z := by
      intro z hz
      have hd : ∀ w ∈ Set.Icc (0 : ℝ) z, HasDerivAt (fun t => 1 + 2 * t - Real.exp t) (2 - Real.exp w) w :=
        fun w _ => ((hasDerivAt_const w (1 : ℝ)).add ((hasDerivAt_id w).const_mul 2) |>.sub (Real.hasDerivAt_exp w)).congr_deriv (by ring)
      have hm : MonotoneOn (fun t => 1 + 2 * t - Real.exp t) (Set.Icc 0 z) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop)
          (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hd w (interior_subset hw)).deriv]
            have hw' : w ∈ Set.Icc 0 y := ⟨(interior_subset hw).1, le_trans (interior_subset hw).2 hz.2⟩
            linarith [h4 w hw'])
      have := hm ⟨le_refl 0, hz.1⟩ ⟨hz.1, le_refl z⟩ hz.1
      simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at this
      linarith
    have h2 : ∀ z ∈ Set.Icc (0 : ℝ) y, Real.exp z ≤ 1 + z + z ^ 2 := by
      intro z hz
      have hd : ∀ w ∈ Set.Icc (0 : ℝ) z,
          HasDerivAt (fun t => 1 + t + t ^ 2 - Real.exp t) (1 + 2 * w - Real.exp w) w :=
        fun w _ => (((hasDerivAt_const w (1 : ℝ)).add (hasDerivAt_id w)).add (hasDerivAt_pow 2 w) |>.sub (Real.hasDerivAt_exp w)).congr_deriv (by ring)
      have hm : MonotoneOn (fun t => 1 + t + t ^ 2 - Real.exp t) (Set.Icc 0 z) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop)
          (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hd w (interior_subset hw)).deriv]
            have hw' : w ∈ Set.Icc 0 y := ⟨(interior_subset hw).1, le_trans (interior_subset hw).2 hz.2⟩
            linarith [h3 w hw'])
      have := hm ⟨le_refl 0, hz.1⟩ ⟨hz.1, le_refl z⟩ hz.1
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, sub_self] at this
      linarith
    have h1 : ∀ z ∈ Set.Icc (0 : ℝ) y, Real.exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 3 := by
      intro z hz
      have hd : ∀ w ∈ Set.Icc (0 : ℝ) z,
          HasDerivAt (fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 3 - Real.exp t)
            (1 + w + w ^ 2 - Real.exp w) w :=
        fun w _ => ((((hasDerivAt_const w (1 : ℝ)).add (hasDerivAt_id w)).add
          ((hasDerivAt_pow 2 w).div_const 2)).add ((hasDerivAt_pow 3 w).div_const 3) |>.sub
          (Real.hasDerivAt_exp w)).congr_deriv (by ring)
      have hm : MonotoneOn (fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 3 - Real.exp t) (Set.Icc 0 z) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop)
          (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hd w (interior_subset hw)).deriv]
            have hw' : w ∈ Set.Icc 0 y := ⟨(interior_subset hw).1, le_trans (interior_subset hw).2 hz.2⟩
            linarith [h2 w hw'])
      have := hm ⟨le_refl 0, hz.1⟩ ⟨hz.1, le_refl z⟩ hz.1
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.exp_zero, sub_self] at this
      linarith
    have hd : ∀ w ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt (fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 - Real.exp t)
          (1 + w + w ^ 2 / 2 + w ^ 3 / 3 - Real.exp w) w :=
      fun w _ => (((((hasDerivAt_const w (1 : ℝ)).add (hasDerivAt_id w)).add
        ((hasDerivAt_pow 2 w).div_const 2)).add ((hasDerivAt_pow 3 w).div_const 6)).add
        ((hasDerivAt_pow 4 w).div_const 12) |>.sub (Real.hasDerivAt_exp w)).congr_deriv (by ring)
    have hm : MonotoneOn (fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 - Real.exp t) (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop)
        (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [(hd w (interior_subset hw)).deriv]
          linarith [h1 w (interior_subset hw)])
    have := hm ⟨le_refl 0, hy0⟩ ⟨hy0, le_refl y⟩ hy0
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, sub_self] at this
    linarith
  have hneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 12 := by
    intro y hy0 hy1
    have h3 : ∀ z ∈ Set.Icc (0 : ℝ) y, 1 - z ≤ Real.exp (-z) := fun z _ => by
      linarith [Real.add_one_le_exp (-z)]
    have h2 : ∀ z ∈ Set.Icc (0 : ℝ) y, Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
      intro z hz
      have hd : ∀ w ∈ Set.Icc (0 : ℝ) z,
          HasDerivAt (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Real.exp (-w) - (1 - w)) w :=
        fun w _ => ((((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).add
          ((hasDerivAt_pow 2 w).div_const 2)).sub ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).congr_deriv (by ring)
      have hm : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Icc 0 z) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop)
          (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hd w (interior_subset hw)).deriv]
            have hw' : w ∈ Set.Icc 0 y := ⟨(interior_subset hw).1, le_trans (interior_subset hw).2 hz.2⟩
            linarith [h3 w hw'])
      have := hm ⟨le_refl 0, hz.1⟩ ⟨hz.1, le_refl z⟩ hz.1
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, neg_zero, Real.exp_zero, sub_self] at this
      linarith
    have h1 : ∀ z ∈ Set.Icc (0 : ℝ) y, 1 - z + z ^ 2 / 2 - z ^ 3 / 6 ≤ Real.exp (-z) := by
      intro z hz
      have hd : ∀ w ∈ Set.Icc (0 : ℝ) z,
          HasDerivAt (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
            ((1 - w + w ^ 2 / 2) - Real.exp (-w)) w :=
        fun w _ => (((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).sub
          ((((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).add
            ((hasDerivAt_pow 2 w).div_const 2)).sub ((hasDerivAt_pow 3 w).div_const 6))).congr_deriv (by ring)
      have hm : MonotoneOn (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (Set.Icc 0 z) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop)
          (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hd w (interior_subset hw)).deriv]
            have hw' : w ∈ Set.Icc 0 y := ⟨(interior_subset hw).1, le_trans (interior_subset hw).2 hz.2⟩
            linarith [h2 w hw'])
      have := hm ⟨le_refl 0, hz.1⟩ ⟨hz.1, le_refl z⟩ hz.1
      simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, add_zero, sub_self] at this
      linarith
    have hd : ∀ w ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt (fun t => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t))
          (Real.exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6)) w :=
      fun w _ => (((((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).add
        ((hasDerivAt_pow 2 w).div_const 2)).sub ((hasDerivAt_pow 3 w).div_const 6)).add
        ((hasDerivAt_pow 4 w).div_const 24) |>.sub ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).congr_deriv (by ring)
    have hm : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t)) (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop)
        (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [(hd w (interior_subset hw)).deriv]
          linarith [h1 w (interior_subset hw)])
    have := hm ⟨le_refl 0, hy0⟩ ⟨hy0, le_refl y⟩ hy0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, neg_zero, Real.exp_zero, sub_self] at this
    have hy4 : 0 ≤ y ^ 4 := by positivity
    linarith
  rcases le_total 0 x with hx0 | hx0
  · exact haux x hx0 (abs_le.mp hx).2
  · have := hneg (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
    rw [neg_neg] at this
    linarith

/-- Denominator-free polynomial identity for `12 * (P^2 - Q)` using `s^2 = 3`. -/
private lemma poly_sq_compare {s h : ℝ} (hs2 : s ^ 2 = 3) (hs_lo : (1.7 : ℝ) < s)
    (hs_hi : s < (1.75 : ℝ)) (hh : |h| ≤ 1 / 20) :
    3 + 6 * s * h + 20 * h ^ 2 + (44 / 3) * s * h ^ 3 + (152 / 3) * h ^ 4 ≤
      (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4) ^ 2 := by
  have hs : 0 < s := by linarith
  have hne : s ≠ 0 := ne_of_gt hs
  have h2sP : 2 * s * (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4) =
      6 + 6 * s * h + 11 * h ^ 2 + (11 / 3) * s * h ^ 3 + 20 * s * h ^ 4 := by
    have h1 : 2 * s * (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4) =
        2 * s ^ 2 + 6 * s * h + 11 * h ^ 2 + (11 / 3) * s * h ^ 3 + 20 * s * h ^ 4 := by
      field_simp [hne]; ring
    rw [h1, hs2]; norm_num
  have hdiff :
      (6 + 6 * s * h + 11 * h ^ 2 + (11 / 3) * s * h ^ 3 + 20 * s * h ^ 4) ^ 2 -
      12 * (3 + 6 * s * h + 20 * h ^ 2 + (44 / 3) * s * h ^ 3 + (152 / 3) * h ^ 4) =
      h ^ 4 * ((240 * s - 355) + (720 + (242 / 3) * s) * h +
        (440 * s + 121 / 3) * h ^ 2 + 440 * h ^ 3 + 1200 * h ^ 4) := by
    linear_combination
      (36 * h ^ 2 + 44 * h ^ 4 + 240 * h ^ 5 + (121 / 9) * h ^ 6 +
        (440 / 3) * h ^ 7 + 400 * h ^ 8) * hs2
  have hh_lo : -(1 / 20 : ℝ) ≤ h := (abs_le.mp hh).1
  have hh_hi : h ≤ 1 / 20 := (abs_le.mp hh).2
  have h_lin : -(45 : ℝ) ≤ (720 + (242 / 3) * s) * h := by nlinarith
  have h_quad : 0 ≤ (440 * s + 121 / 3) * h ^ 2 := by positivity
  have h_cub : -(1 : ℝ) ≤ 440 * h ^ 3 := by
    have : -(1 / 8000 : ℝ) ≤ h ^ 3 := by nlinarith [sq_nonneg h]
    linarith
  have h_q4 : 0 ≤ 1200 * h ^ 4 := by positivity
  have hbr : 0 ≤ (240 * s - 355) + (720 + (242 / 3) * s) * h +
      (440 * s + 121 / 3) * h ^ 2 + 440 * h ^ 3 + 1200 * h ^ 4 := by
    linarith
  have h12 : 12 * (3 + 6 * s * h + 20 * h ^ 2 + (44 / 3) * s * h ^ 3 + (152 / 3) * h ^ 4) ≤
      (2 * s * (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4)) ^ 2 := by
    rw [h2sP]
    have hh4 : 0 ≤ h ^ 4 := by positivity
    linarith [mul_nonneg hh4 hbr]
  have hsq12 : (2 * s * (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4)) ^ 2 =
      12 * (s + 3 * h + (11 / (2 * s)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4) ^ 2 := by
    rw [mul_pow, mul_pow, hs2]; norm_num
  linarith

private lemma mobiusLambda_upper {h : ℝ} (hh : |h| ≤ 1 / 20) :
    mobiusLambda (mobiusT + h) ≤
      Real.sqrt 3 + 3 * h + (11 / (2 * Real.sqrt 3)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4 := by
  have h2 : |2 * h| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h4 : |4 * h| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hn2 : |-(2 * h)| ≤ 1 / 2 := by rwa [abs_neg]
  have hn4 : |-(4 * h)| ≤ 1 / 2 := by rwa [abs_neg]
  have he2p := exp_upper_half h2
  have he2m := exp_upper_half hn2
  have he4p := exp_upper_half h4
  have he4m := exp_upper_half hn4
  have hlam_sq : (mobiusLambda (mobiusT + h)) ^ 2 =
      ((2 + Real.sqrt 3) * Real.exp (2 * h) + (2 - Real.sqrt 3) * Real.exp (-(2 * h)) +
       (7 + 4 * Real.sqrt 3) * Real.exp (4 * h) + (7 - 4 * Real.sqrt 3) * Real.exp (-(4 * h))) / 6 := by
    rw [mobiusLambda_sq,
      show 2 * (mobiusT + h) = 2 * mobiusT + 2 * h by ring,
      show 4 * (mobiusT + h) = 4 * mobiusT + 4 * h by ring,
      Real.cosh_add, Real.cosh_add, cosh_two_T, sinh_two_T, cosh_four_T, sinh_four_T,
      Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq]
    ring
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.7 : ℝ) < Real.sqrt 3 := by nlinarith
  have hs3_hi : Real.sqrt 3 < (1.75 : ℝ) := by nlinarith
  have hc1 : 0 ≤ 2 + Real.sqrt 3 := by linarith
  have hc2 : 0 ≤ 2 - Real.sqrt 3 := by linarith
  have hc3 : 0 ≤ 7 + 4 * Real.sqrt 3 := by linarith
  have hc4 : 0 ≤ 7 - 4 * Real.sqrt 3 := by linarith
  have hupper_sq : (mobiusLambda (mobiusT + h)) ^ 2 ≤
      3 + 6 * Real.sqrt 3 * h + 20 * h ^ 2 + (44 / 3) * Real.sqrt 3 * h ^ 3 + (152 / 3) * h ^ 4 := by
    rw [hlam_sq]
    have h1 := mul_le_mul_of_nonneg_left he2p hc1
    have h2' := mul_le_mul_of_nonneg_left he2m hc2
    have h3 := mul_le_mul_of_nonneg_left he4p hc3
    have h4' := mul_le_mul_of_nonneg_left he4m hc4
    have hcomb :
        ((2 + Real.sqrt 3) * (1 + 2 * h + (2 * h) ^ 2 / 2 + (2 * h) ^ 3 / 6 + (2 * h) ^ 4 / 12) +
         (2 - Real.sqrt 3) * (1 + -(2 * h) + (-(2 * h)) ^ 2 / 2 + (-(2 * h)) ^ 3 / 6 + (-(2 * h)) ^ 4 / 12) +
         (7 + 4 * Real.sqrt 3) * (1 + 4 * h + (4 * h) ^ 2 / 2 + (4 * h) ^ 3 / 6 + (4 * h) ^ 4 / 12) +
         (7 - 4 * Real.sqrt 3) * (1 + -(4 * h) + (-(4 * h)) ^ 2 / 2 + (-(4 * h)) ^ 3 / 6 + (-(4 * h)) ^ 4 / 12)) / 6 =
        3 + 6 * Real.sqrt 3 * h + 20 * h ^ 2 + (44 / 3) * Real.sqrt 3 * h ^ 3 + (152 / 3) * h ^ 4 := by
      ring
    linarith
  have hP_sq := poly_sq_compare hs3_sq hs3_lo hs3_hi hh
  have hP_pos : 0 ≤ Real.sqrt 3 + 3 * h + (11 / (2 * Real.sqrt 3)) * h ^ 2 + (11 / 6) * h ^ 3 + 10 * h ^ 4 := by
    have hh_lo : -(1 / 20 : ℝ) ≤ h := (abs_le.mp hh).1
    have hh_hi : h ≤ 1 / 20 := (abs_le.mp hh).2
    have h_abs3 : -(1 / 8000 : ℝ) ≤ h ^ 3 := by nlinarith [sq_nonneg h]
    have h_quad : 0 ≤ (11 / (2 * Real.sqrt 3)) * h ^ 2 := by positivity
    have h_4 : 0 ≤ 10 * h ^ 4 := by positivity
    linarith
  have hlam_pos : 0 ≤ mobiusLambda (mobiusT + h) := le_of_lt (mobiusLambda_pos _)
  nlinarith

private lemma mobiusDeformedLength_upper {ε : ℝ} (hε : |ε| ≤ 1 / 20) :
    mobiusDeformedLength ε ≤
      2 * Real.pi * Real.sqrt 3 * (1 + (7 / 6 : ℝ) * ε ^ 2 + 2 * |ε| ^ 3) := by
  rw [mobiusDeformedLength_eq]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.7 : ℝ) < Real.sqrt 3 := by nlinarith
  let g : ℝ → ℝ := fun θ =>
    (Real.sqrt 3 + 3 * (ε * Real.cos θ) +
      (11 / (2 * Real.sqrt 3)) * (ε * Real.cos θ) ^ 2 +
      (11 / 6) * (ε * Real.cos θ) ^ 3 + 10 * (ε * Real.cos θ) ^ 4) +
    (Real.sqrt 3 / 2 + 2 * |ε|) * ε ^ 2 * Real.sin θ ^ 2
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      mobiusLambda (mobiusT + ε * Real.cos θ) * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2) ≤ g θ := by
    intro θ _
    set h := ε * Real.cos θ
    have hh : |h| ≤ 1 / 20 := by
      have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      calc |ε * Real.cos θ| = |ε| * |Real.cos θ| := abs_mul _ _
        _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg ε)
        _ ≤ 1 / 20 := by linarith
    have hlam := mobiusLambda_upper hh
    have hsqrt : Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2) ≤ 1 + (1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2 := by
      have hpos : 0 ≤ 1 + (1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2 := by positivity
      have hsq : 1 + ε ^ 2 * Real.sin θ ^ 2 ≤ (1 + (1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (ε ^ 2 * Real.sin θ ^ 2)]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ε ^ 2 * Real.sin θ ^ 2 by positivity),
        Real.sqrt_nonneg (1 + ε ^ 2 * Real.sin θ ^ 2)]
    have hlam_crude : mobiusLambda (mobiusT + h) ≤ Real.sqrt 3 + 4 * |ε| := by
      have habs : |h| ≤ |ε| := by
        calc |ε * Real.cos θ| = |ε| * |Real.cos θ| := abs_mul _ _
          _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ε)
          _ = |ε| := mul_one _
      have hh_hi : h ≤ |ε| := le_trans (le_abs_self h) habs
      have hh2 : h ^ 2 ≤ (1 / 20 : ℝ) * |ε| := by
        have hsqa : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
        have hm := mul_le_mul hh habs (abs_nonneg h) (by norm_num)
        linarith
      have hh3 : h ^ 3 ≤ (1 / 400 : ℝ) * |ε| := by
        have h1 : h ^ 3 ≤ |h| ^ 3 := by
          have := le_abs_self (h ^ 3); rwa [abs_pow] at this
        have h2 : |h| ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_nonneg h]
        have h3 : |h| ^ 3 ≤ (1 / 20 : ℝ) ^ 2 * |h| := by
          have := mul_le_mul_of_nonneg_right h2 (abs_nonneg h)
          linarith [show |h| ^ 3 = |h| ^ 2 * |h| by ring]
        nlinarith
      have hh4 : h ^ 4 ≤ (1 / 8000 : ℝ) * |ε| := by
        have h2 : h ^ 2 ≤ 1 / 400 := by
          have : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
          nlinarith [abs_nonneg h]
        have h3 : h ^ 2 * h ^ 2 ≤ (1 / 400 : ℝ) * ((1 / 20 : ℝ) * |ε|) :=
          mul_le_mul h2 hh2 (sq_nonneg h) (by norm_num)
        linarith [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
      have hcoef : 11 / (2 * Real.sqrt 3) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hterm2 : (11 / (2 * Real.sqrt 3)) * h ^ 2 ≤ 4 * ((1 / 20 : ℝ) * |ε|) :=
        mul_le_mul hcoef hh2 (sq_nonneg h) (by norm_num)
      linarith [abs_nonneg ε]
    have hsin : 0 ≤ (1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2 := by positivity
    have hlam_pos : 0 ≤ mobiusLambda (mobiusT + h) := le_of_lt (mobiusLambda_pos _)
    have h1 : mobiusLambda (mobiusT + h) * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2) ≤
        mobiusLambda (mobiusT + h) * (1 + (1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt hlam_pos
    have h2 : mobiusLambda (mobiusT + h) * ((1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2) ≤
        (Real.sqrt 3 + 4 * |ε|) * ((1 / 2 : ℝ) * ε ^ 2 * Real.sin θ ^ 2) :=
      mul_le_mul_of_nonneg_right hlam_crude hsin
    dsimp only [g]
    linarith
  have hcont_lhs : Continuous (fun θ : ℝ =>
      mobiusLambda (mobiusT + ε * Real.cos θ) * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2)) := by
    unfold mobiusLambda; fun_prop
  have hcont_g : Continuous g := by dsimp only [g]; fun_prop
  have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      mobiusLambda (mobiusT + ε * Real.cos θ) * Real.sqrt (1 + ε ^ 2 * Real.sin θ ^ 2)) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) :=
    intervalIntegral.integral_mono_on (by positivity)
      (hcont_lhs.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcont_g.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) hpt
  have hcos4 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 ≤ 2 * Real.pi := by
    have hle : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 4).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        (continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        (fun θ _ => by
          have hc : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
          nlinarith [sq_nonneg (Real.cos θ)])
    rw [integral_const_zero_two_pi, mul_one] at hle
    exact hle
  have hg_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      2 * Real.pi * Real.sqrt 3 +
      (11 / (2 * Real.sqrt 3) + Real.sqrt 3 / 2) * Real.pi * ε ^ 2 +
      2 * Real.pi * |ε| * ε ^ 2 +
      10 * ε ^ 4 * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4) := by
    have hsplit : ∀ θ : ℝ, g θ =
        ((((Real.sqrt 3 + (3 * ε) * Real.cos θ) +
          ((11 / (2 * Real.sqrt 3)) * ε ^ 2) * Real.cos θ ^ 2) +
          ((11 / 6) * ε ^ 3) * Real.cos θ ^ 3) +
          (10 * ε ^ 4) * Real.cos θ ^ 4) +
        ((Real.sqrt 3 / 2 + 2 * |ε|) * ε ^ 2) * Real.sin θ ^ 2 := by
      intro θ; dsimp only [g]; ring
    simp_rw [hsplit]
    have hadd : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f₁ θ + f₂ θ)) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), f₁ θ) + (∫ θ in (0 : ℝ)..(2 * Real.pi), f₂ θ) :=
      fun f₁ f₂ hf₁ hf₂ =>
        intervalIntegral.integral_add
          (hf₁.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          (hf₂.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    rw [hadd _ _ (by fun_prop) (by fun_prop),
      hadd _ _ (by fun_prop) (by fun_prop),
      hadd _ _ (by fun_prop) (by fun_prop),
      hadd _ _ (by fun_prop) (by fun_prop),
      hadd _ _ (by fun_prop) (by fun_prop),
      integral_const_zero_two_pi,
      intervalIntegral.integral_const_mul, integral_cos_zero_two_pi,
      intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi,
      intervalIntegral.integral_const_mul, integral_cos_cube_zero_two_pi,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin_sq_zero_two_pi]
    ring
  have hcomb : (11 / (2 * Real.sqrt 3) + Real.sqrt 3 / 2) = 7 / Real.sqrt 3 := by
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    field_simp [hne]; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have h7 : (7 / Real.sqrt 3) * Real.pi * ε ^ 2 = 2 * Real.pi * Real.sqrt 3 * ((7 / 6 : ℝ) * ε ^ 2) := by
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    field_simp [hne]; rw [hs3_sq]; ring
  have hrem : 2 * Real.pi * |ε| * ε ^ 2 + 10 * ε ^ 4 * (2 * Real.pi) ≤
      2 * Real.pi * Real.sqrt 3 * (2 * |ε| ^ 3) := by
    have he2 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
    have he4 : ε ^ 4 = |ε| ^ 4 := by
      calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        _ = (|ε| ^ 2) ^ 2 := by rw [he2]
        _ = |ε| ^ 4 := by ring
    rw [he2, he4]
    have h1 : |ε| ^ 4 ≤ (1 / 20 : ℝ) * |ε| ^ 3 := by
      have : 0 ≤ |ε| ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_right hε this
      linarith [show |ε| ^ 4 = |ε| * |ε| ^ 3 by ring]
    have h3 : 3 * Real.pi * |ε| ^ 3 ≤ 4 * Real.pi * Real.sqrt 3 * |ε| ^ 3 := by
      have : 0 ≤ Real.pi * |ε| ^ 3 := by positivity
      nlinarith
    have h4 : 2 * Real.pi * |ε| * |ε| ^ 2 = 2 * Real.pi * |ε| ^ 3 := by ring
    have h10 : 10 * |ε| ^ 4 * (2 * Real.pi) ≤ Real.pi * |ε| ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 20 * Real.pi by positivity)
      linarith
    linarith
  have he4_nonneg : 0 ≤ 10 * ε ^ 4 := by positivity
  have hcos4_mul := mul_le_mul_of_nonneg_left hcos4 he4_nonneg
  rw [hg_eval, hcomb, h7] at hint_le
  linarith

lemma mobiusMSSQuotient_strict_unstable :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      mobiusMSSQuotient ε < mobiusMSSQuotient 0 := by
  refine ⟨1 / 20, by norm_num, fun ε hε0 hε1 => ?_⟩
  have hεle : |ε| ≤ 1 / 20 := le_of_lt hε1
  have hA := mobiusDeformedArea_lower ε
  have hL := mobiusDeformedLength_upper hεle
  have hA0 := mobiusDeformedArea_zero
  have hL0 := mobiusDeformedLength_zero
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hA_pos : 0 < mobiusDeformedArea ε := by
    have : 0 < Real.pi * Real.sqrt 3 * (1 + 3 * ε ^ 2) := by positivity
    linarith
  have hL_nonneg : 0 ≤ mobiusDeformedLength ε := by
    rw [mobiusDeformedLength_eq]
    exact intervalIntegral.integral_nonneg (by positivity) (fun θ _ => by
      have := le_of_lt (mobiusLambda_pos (mobiusT + ε * Real.cos θ))
      positivity)
  have hratio : (1 + (7 / 6 : ℝ) * ε ^ 2 + 2 * |ε| ^ 3) ^ 2 < 1 + 3 * ε ^ 2 := by
    have he2 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
    rw [he2]
    have hpos : 0 < |ε| ^ 2 := sq_pos_of_pos hε0
    have h2 : |ε| ^ 2 ≤ (1 / 400 : ℝ) := by nlinarith
    have h3 : |ε| ^ 3 ≤ (1 / 8000 : ℝ) := by
      have hm := mul_le_mul h2 hεle (abs_nonneg ε) (by norm_num)
      linarith [show |ε| ^ 3 = |ε| ^ 2 * |ε| by ring]
    have h4 : |ε| ^ 4 ≤ (1 / 160000 : ℝ) := by
      have hm := mul_le_mul h3 hεle (abs_nonneg ε) (by norm_num)
      linarith [show |ε| ^ 4 = |ε| ^ 3 * |ε| by ring]
    have hinner : -(2 / 3 : ℝ) + 4 * |ε| + (49 / 36 : ℝ) * |ε| ^ 2 +
        (14 / 3 : ℝ) * |ε| ^ 3 + 4 * |ε| ^ 4 < 0 := by
      linarith
    have hfact : (1 + (7 / 6 : ℝ) * |ε| ^ 2 + 2 * |ε| ^ 3) ^ 2 - (1 + 3 * |ε| ^ 2) =
        |ε| ^ 2 * (-(2 / 3 : ℝ) + 4 * |ε| + (49 / 36 : ℝ) * |ε| ^ 2 +
          (14 / 3 : ℝ) * |ε| ^ 3 + 4 * |ε| ^ 4) := by ring
    nlinarith
  have hL_sq : (mobiusDeformedLength ε) ^ 2 ≤
      (2 * Real.pi * Real.sqrt 3) ^ 2 * (1 + (7 / 6 : ℝ) * ε ^ 2 + 2 * |ε| ^ 3) ^ 2 := by
    have h1 : (mobiusDeformedLength ε) ^ 2 ≤
        (2 * Real.pi * Real.sqrt 3 * (1 + (7 / 6 : ℝ) * ε ^ 2 + 2 * |ε| ^ 3)) ^ 2 := by
      nlinarith
    simpa [mul_pow] using h1
  have hstrict : (mobiusDeformedLength ε) ^ 2 < 4 * Real.pi * Real.sqrt 3 * mobiusDeformedArea ε := by
    have h4 : (2 * Real.pi * Real.sqrt 3) ^ 2 = 4 * Real.pi * Real.sqrt 3 * (Real.pi * Real.sqrt 3) := by
      ring
    have h1 : (2 * Real.pi * Real.sqrt 3) ^ 2 * (1 + (7 / 6 : ℝ) * ε ^ 2 + 2 * |ε| ^ 3) ^ 2 <
        4 * Real.pi * Real.sqrt 3 * (Real.pi * Real.sqrt 3 * (1 + 3 * ε ^ 2)) := by
      rw [h4]
      have hpos_m : 0 < 4 * Real.pi * Real.sqrt 3 * (Real.pi * Real.sqrt 3) := by positivity
      nlinarith
    have h2 : 4 * Real.pi * Real.sqrt 3 * (Real.pi * Real.sqrt 3 * (1 + 3 * ε ^ 2)) ≤
        4 * Real.pi * Real.sqrt 3 * mobiusDeformedArea ε :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  unfold mobiusMSSQuotient
  rw [hL0, hA0]
  have hQ0_sq : (2 * Real.pi * Real.sqrt 3 / Real.sqrt (Real.pi * Real.sqrt 3)) ^ 2 =
      4 * Real.pi * Real.sqrt 3 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hne : Real.pi * Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hQε_sq : (mobiusDeformedLength ε / Real.sqrt (mobiusDeformedArea ε)) ^ 2 <
      (2 * Real.pi * Real.sqrt 3 / Real.sqrt (Real.pi * Real.sqrt 3)) ^ 2 := by
    rw [hQ0_sq, div_pow, Real.sq_sqrt (le_of_lt hA_pos), div_lt_iff₀ hA_pos]
    linarith
  have hQ0_pos : 0 ≤ 2 * Real.pi * Real.sqrt 3 / Real.sqrt (Real.pi * Real.sqrt 3) := by positivity
  have hQε_nonneg : 0 ≤ mobiusDeformedLength ε / Real.sqrt (mobiusDeformedArea ε) := by positivity
  nlinarith

theorem thm_5_7_crit_mobius_proof :
    Real.tanh mobiusT = 1 / Real.sqrt 3 ∧
    (∀ t θ : ℝ, mobiusX (-t) (θ + Real.pi) = mobiusX t θ ∧
      mobiusX t (θ + 2 * Real.pi) = mobiusX t θ) ∧
    (∀ t θ : ℝ,
      HasDerivAt (fun s => mobiusX s θ) (mobiusXt t θ) t ∧
      HasDerivAt (fun φ => mobiusX t φ) (mobiusXθ t θ) θ ∧
      HasDerivAt (fun s => mobiusXt s θ) (mobiusXtt t θ) t ∧
      HasDerivAt (fun φ => mobiusXθ t φ) (mobiusXθθ t θ) θ ∧
      mobiusXtt t θ + mobiusXθθ t θ = 0 ∧
      inner ℝ (mobiusXt t θ) (mobiusXθ t θ) = 0 ∧
      ‖mobiusXt t θ‖ ^ 2 = (mobiusLambda t) ^ 2 ∧
      ‖mobiusXθ t θ‖ ^ 2 = (mobiusLambda t) ^ 2 ∧
      0 < mobiusLambda t) ∧
    (∀ t θ : ℝ, t ∈ Set.Icc (-mobiusT) mobiusT → ‖mobiusX t θ‖ ≤ 1) ∧
    (∀ θ : ℝ,
      ‖mobiusX mobiusT θ‖ = 1 ∧
      mobiusXt mobiusT θ = Real.sqrt 3 • mobiusX mobiusT θ ∧
      mobiusLambda mobiusT = Real.sqrt 3 ∧
      ‖mobiusBdyII θ‖ ^ 2 = 2 / 9) ∧
    mobiusDeformedArea 0 = Real.pi * Real.sqrt 3 ∧
    mobiusDeformedLength 0 = 2 * Real.pi * Real.sqrt 3 ∧
    mobiusBdyForm Real.cos = -(4 / 9 : ℝ) * Real.pi * Real.sqrt 3 ∧
    mobiusBdyForm Real.cos < 0 ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      mobiusMSSQuotient ε < mobiusMSSQuotient 0) := by
  refine ⟨tanh_mobiusT, mobiusX_symm, ?_, mobiusX_in_ball, ?_,
    mobiusDeformedArea_zero, mobiusDeformedLength_zero, mobiusBdyForm_cos, ?_,
    mobiusMSSQuotient_strict_unstable⟩
  · intro t θ
    have hc := mobiusX_conformal t θ
    exact ⟨mobiusX_hasDerivAt_t t θ, mobiusX_hasDerivAt_θ t θ,
      mobiusXt_hasDerivAt_t t θ, mobiusXθ_hasDerivAt_θ t θ,
      mobiusX_harmonic t θ, hc.1, hc.2.1, hc.2.2, mobiusLambda_pos t⟩
  · intro θ
    have hb := mobiusX_bdy θ
    exact ⟨hb.1, hb.2, mobiusLambda_T, mobiusBdyII_norm_sq θ⟩
  · rw [mobiusBdyForm_cos]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs3 : 0 < Real.sqrt 3 := by positivity
    nlinarith

end MSS251.CritMobiusProof

/-
Copyright (c) 2026–now the author.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.PointwiseFourier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# MSS251.Proofs.EllipsoidCore

Pointwise core proofs of Theorem 6.1 (`eb:thm:ellipsoid`), Theorem 6.2 (`eb:thm:nonumbilic`),
and Corollary 6.3(b) (`eb:cor:spheres(b)`).
-/

open scoped RealInnerProductSpace BigOperators

namespace MSS251.EllipsoidCore

open scoped ContDiff MeasureTheory Topology
open MeasureTheory Set

section Helpers

/-! ### Limit-elimination arithmetic helpers -/

private lemma nonneg_of_forall_pos_linear_inv_bound {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ L : ℝ, 0 < L → 0 ≤ L * A + (1 / L) * B) : 0 ≤ A := by
  have _ := hB
  by_contra! hA
  have hneg : 0 < -A := neg_pos.mpr hA
  let L : ℝ := max 1 ((B + 1) / (-A))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hL2 : (B + 1) / (-A) ≤ L := le_max_right _ _
  have hmul1 : B + 1 ≤ L * (-A) := by
    have htmp := mul_le_mul_of_nonneg_right hL2 hneg.le
    rwa [div_mul_cancel₀ _ hneg.ne'] at htmp
  have htot : 0 ≤ L * (L * A + (1 / L) * B) :=
    mul_nonneg hLpos.le (h L hLpos)
  have hsimp : L * (L * A + (1 / L) * B) = L ^ 2 * A + B := by
    calc
      L * (L * A + (1 / L) * B) = L ^ 2 * A + (L * L⁻¹) * B := by
        rw [one_div]
        ring
      _ = L ^ 2 * A + 1 * B := by rw [mul_inv_cancel₀ hLpos.ne']
      _ = L ^ 2 * A + B := by ring
  rw [hsimp] at htot
  have hsq : L ^ 2 * A ≤ L * A := by nlinarith
  linarith

private lemma le_of_forall_pos_quad_bound {X Y C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → X ≤ Y + C * δ * (M + δ)) : X ≤ Y := by
  by_contra! hlt
  have hdiff : 0 < X - Y := sub_pos.mpr hlt
  have hden : 0 < 2 * (C * (M + 1) + 1) := by nlinarith
  let δ : ℝ := min 1 ((X - Y) / (2 * (C * (M + 1) + 1)))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hdiff hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (X - Y) / (2 * (C * (M + 1) + 1)) := min_le_right _ _
  have hmul : δ * (2 * (C * (M + 1) + 1)) ≤ X - Y := by
    have htmp := mul_le_mul_of_nonneg_right hδ2 hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at htmp
  have hCδ : 0 ≤ C * δ := mul_nonneg hC hδpos.le
  have hbound : C * δ * (M + δ) ≤ C * δ * (M + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hCδ
  have htot := h δ hδpos
  have hmul' : 2 * (C * δ * (M + 1)) + 2 * δ ≤ X - Y := by
    calc
      2 * (C * δ * (M + 1)) + 2 * δ = δ * (2 * (C * (M + 1) + 1)) := by ring
      _ ≤ X - Y := hmul
  linarith

/-! ### Basic Euclidean, matrix-vector, quadratic form, and Rayleigh quotient helpers -/

noncomputable def unitVec (n : ℕ) [NeZero n] : Euc n :=
  EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℝ)

lemma norm_unitVec (n : ℕ) [NeZero n] : ‖unitVec n‖ = 1 := by
  rw [unitVec, EuclideanSpace.single, PiLp.norm_single, norm_one]

noncomputable def unitSpherePt (n : ℕ) [NeZero n] : Metric.sphere (0 : Euc n) 1 :=
  ⟨unitVec n, by simp [mem_sphere_zero_iff_norm, norm_unitVec]⟩

lemma sphere_val_ne_zero {n : ℕ} (θ : Metric.sphere (0 : Euc n) 1) : θ.1 ≠ 0 := by
  have h : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  intro h0
  rw [h0, norm_zero] at h
  norm_num at h

private lemma matMulEuc_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : matMulEuc M 0 = 0 := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply]

lemma matMulEuc_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v : Euc n) :
    matMulEuc M (u + v) = matMulEuc M u + matMulEuc M v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, mul_add, Finset.sum_add_distrib]

lemma matMulEuc_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v : Euc n) :
    matMulEuc M (u - v) = matMulEuc M u - matMulEuc M v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, mul_sub, Finset.sum_sub_distrib]

lemma matMulEuc_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Euc n) :
    matMulEuc M (c • v) = c • matMulEuc M v := by
  ext i
  simp only [matMulEuc, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma matMulEuc_sum {n : ℕ} {ι : Type*} (M : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset ι) (f : ι → Euc n) :
    matMulEuc M (∑ k ∈ s, f k) = ∑ k ∈ s, matMulEuc M (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matMulEuc_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, matMulEuc_add, ih, Finset.sum_insert ha]

lemma matMulEuc_one {n : ℕ} (v : Euc n) :
    matMulEuc (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, Matrix.one_apply]

private lemma matMulEuc_add_mat {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matMulEuc (M + N) v = matMulEuc M v + matMulEuc N v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, add_mul, Finset.sum_add_distrib]

private lemma matMulEuc_sub_mat {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matMulEuc (M - N) v = matMulEuc M v - matMulEuc N v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, sub_mul, Finset.sum_sub_distrib]

private lemma matMulEuc_smul_mat {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matMulEuc (c • M) v = c • matMulEuc M v := by
  ext i
  simp [matMulEuc, PiLp.toLp_apply, Finset.mul_sum, mul_assoc]

private lemma matMulEuc_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matMulEuc (M * N) v = matMulEuc M (matMulEuc N v) := by
  ext i
  simp only [matMulEuc, PiLp.toLp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

noncomputable def matMulLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Euc n →ₗ[ℝ] Euc n where
  toFun := matMulEuc M
  map_add' := matMulEuc_add M
  map_smul' c v := by simp [matMulEuc_smul]

noncomputable def matMulCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Euc n →L[ℝ] Euc n :=
  (matMulLinear M).toContinuousLinearMap

@[simp]
lemma matMulCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matMulCLM M v = matMulEuc M v :=
  rfl

lemma matQuad_eq_inner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matQuad M v = inner ℝ v (matMulEuc M v) := by
  simp only [matQuad, matMulEuc, PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma inner_matMulEuc_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (u v : Euc n) :
    inner ℝ u (matMulEuc M v) = inner ℝ (matMulEuc M u) v := by
  simp only [PiLp.inner_apply, matMulEuc, PiLp.toLp_apply, Real.inner_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM.apply j i]
  ring

lemma matQuad_one {n : ℕ} (v : Euc n) :
    matQuad (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ ^ 2 := by
  rw [matQuad_eq_inner, matMulEuc_one, real_inner_self_eq_norm_sq]

lemma matQuad_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matQuad (M + N) v = matQuad M v + matQuad N v := by
  rw [matQuad_eq_inner, matMulEuc_add_mat, inner_add_right, ← matQuad_eq_inner,
    ← matQuad_eq_inner]

lemma matQuad_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matQuad (M - N) v = matQuad M v - matQuad N v := by
  rw [matQuad_eq_inner, matMulEuc_sub_mat, inner_sub_right, ← matQuad_eq_inner,
    ← matQuad_eq_inner]

lemma matQuad_smul_mat {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    matQuad (c • M) v = c * matQuad M v := by
  rw [matQuad_eq_inner, matMulEuc_smul_mat, real_inner_smul_right, ← matQuad_eq_inner]

lemma matQuad_smul_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Euc n) :
    matQuad M (c • v) = c ^ 2 * matQuad M v := by
  rw [matQuad_eq_inner, matMulEuc_smul, real_inner_smul_left, real_inner_smul_right,
    ← matQuad_eq_inner]
  ring

lemma contDiff_matQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (matQuad M) := by
  have heq : matQuad M = fun x : Euc n => inner ℝ x (matMulCLM M x) :=
    funext (matQuad_eq_inner M)
  rw [heq]
  exact contDiff_id.inner ℝ (matMulCLM M).contDiff

private lemma coord_abs_le_norm {n : ℕ} (v : Euc n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [sq_abs (v i), abs_nonneg (v i), norm_nonneg v]

private lemma abs_matQuad_le_sum_abs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {v : Euc n}
    (hv : ‖v‖ = 1) : |matQuad M v| ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
  unfold matQuad
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have hi : |v i| ≤ 1 := hv ▸ coord_abs_le_norm v i
  have hj : |v j| ≤ 1 := hv ▸ coord_abs_le_norm v j
  have h1 : |v i| * |M i j| ≤ 1 * |M i j| :=
    mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have h2 : |v i| * |M i j| * |v j| ≤ (1 * |M i j|) * 1 :=
    mul_le_mul h1 hj (abs_nonneg _) (by positivity)
  linarith

private lemma bddBelow_rayleigh {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = matQuad M v} :=
  ⟨-(∑ i : Fin n, ∑ j : Fin n, |M i j|),
    fun _ ⟨v, hv, hr⟩ => hr ▸ (abs_le.mp (abs_matQuad_le_sum_abs M hv)).1⟩

private lemma bddAbove_rayleigh {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = matQuad M v} :=
  ⟨∑ i : Fin n, ∑ j : Fin n, |M i j|,
    fun _ ⟨v, hv, hr⟩ => hr ▸ (abs_le.mp (abs_matQuad_le_sum_abs M hv)).2⟩

private lemma symmLambdaMin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {v : Euc n}
    (hv : ‖v‖ = 1) : symmLambdaMin M ≤ matQuad M v :=
  csInf_le (bddBelow_rayleigh M) ⟨v, hv, rfl⟩

private lemma le_symmLambdaMax {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {v : Euc n}
    (hv : ‖v‖ = 1) : matQuad M v ≤ symmLambdaMax M :=
  le_csSup (bddAbove_rayleigh M) ⟨v, hv, rfl⟩

private lemma symmLambdaMax_le {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hc : ∀ v : Euc n, ‖v‖ = 1 → matQuad M v ≤ c) : symmLambdaMax M ≤ c :=
  csSup_le ⟨matQuad M (unitVec n), unitVec n, norm_unitVec n, rfl⟩
    (fun _ ⟨v, hv, hr⟩ => hr ▸ hc v hv)

private lemma norm_matMulEuc_le_of_norm_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {v : Euc n} (hv : ‖v‖ = 1) :
    ‖matMulEuc M v‖ ≤ Real.sqrt (∑ i : Fin n, (∑ j : Fin n, |M i j|) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  have habs : |matMulEuc M v i| ≤ ∑ j : Fin n, |M i j| := by
    unfold matMulEuc
    rw [PiLp.toLp_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have hj : |v j| ≤ 1 := hv ▸ coord_abs_le_norm v j
    nlinarith [abs_nonneg (M i j), abs_nonneg (v j)]
  have hnonneg : 0 ≤ ∑ j : Fin n, |M i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [sq_abs (matMulEuc M v i), abs_nonneg (matMulEuc M v i)]

private lemma bddAbove_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ v : Euc n, ‖v‖ = 1 ∧ r = ‖matMulEuc M v‖} :=
  ⟨Real.sqrt (∑ i : Fin n, (∑ j : Fin n, |M i j|) ^ 2),
    fun _ ⟨v, hv, hr⟩ => hr ▸ norm_matMulEuc_le_of_norm_eq_one M hv⟩

private lemma matOpNorm_nonneg {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matOpNorm M :=
  le_trans (norm_nonneg _) (le_csSup (bddAbove_opNorm M) ⟨unitVec n, norm_unitVec n, rfl⟩)

private lemma norm_matMulEuc_le_matOpNorm {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    ‖matMulEuc M v‖ ≤ matOpNorm M * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [matMulEuc_zero]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Euc n := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnv.ne']
    have hle : ‖matMulEuc M u‖ ≤ matOpNorm M :=
      le_csSup (bddAbove_opNorm M) ⟨u, hu, rfl⟩
    have hvu : v = ‖v‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    calc
      ‖matMulEuc M v‖ = ‖matMulEuc M (‖v‖ • u)‖ := by rw [← hvu]
      _ = ‖v‖ * ‖matMulEuc M u‖ := by
        rw [matMulEuc_smul, norm_smul, Real.norm_eq_abs, abs_norm]
      _ ≤ matOpNorm M * ‖v‖ := by nlinarith

/-! ### Tangential projection `Π_θ` helpers -/

noncomputable def projVec {n : ℕ} (θ v : Euc n) : Euc n :=
  v - inner ℝ v θ • θ

lemma projVec_self {n : ℕ} {θ : Euc n} (hθ : ‖θ‖ = 1) : projVec θ θ = 0 := by
  simp [projVec, real_inner_self_eq_norm_sq, hθ]

lemma projVec_add {n : ℕ} (θ u v : Euc n) :
    projVec θ (u + v) = projVec θ u + projVec θ v := by
  simp only [projVec, inner_add_left, add_smul]
  abel

lemma projVec_sub {n : ℕ} (θ u v : Euc n) :
    projVec θ (u - v) = projVec θ u - projVec θ v := by
  simp only [projVec, inner_sub_left, sub_smul]
  abel

lemma projVec_smul {n : ℕ} (θ : Euc n) (c : ℝ) (v : Euc n) :
    projVec θ (c • v) = c • projVec θ v := by
  simp only [projVec, real_inner_smul_left, smul_sub, smul_smul]

lemma norm_projVec_sq {n : ℕ} {θ : Euc n} (hθ : ‖θ‖ = 1) (v : Euc n) :
    ‖projVec θ v‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ v θ) ^ 2 := by
  unfold projVec
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hθ]
  ring

private lemma norm_projVec_sq_le {n : ℕ} {θ : Euc n} (hθ : ‖θ‖ = 1) (v : Euc n) :
    ‖projVec θ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_projVec_sq hθ]
  linarith [sq_nonneg (inner ℝ v θ)]

private lemma norm_smul_add_smul_sq {n : ℕ} (α β : ℝ) (u w : Euc n) :
    ‖α • u + β • w‖ ^ 2 =
      α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * inner ℝ u w + β ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-! ### Spherical measure `toSphere` and orthogonal invariance -/

noncomputable abbrev sphereMeas (n : ℕ) : Measure (Metric.sphere (0 : Euc n) 1) :=
  (MeasureTheory.volume : Measure (Euc n)).toSphere

lemma sphere_integrable {n : ℕ} {f : Metric.sphere (0 : Euc n) 1 → ℝ}
    (hf : Continuous f) : Integrable f (sphereMeas n) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

noncomputable def sphereHomeomorph {n : ℕ} (U : Euc n ≃ₗᵢ[ℝ] Euc n) :
    Metric.sphere (0 : Euc n) 1 ≃ₜ Metric.sphere (0 : Euc n) 1 where
  toFun θ := ⟨U θ.1, by
    rw [mem_sphere_zero_iff_norm, U.norm_map]
    exact mem_sphere_zero_iff_norm.mp θ.2⟩
  invFun θ := ⟨U.symm θ.1, by
    rw [mem_sphere_zero_iff_norm, U.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp θ.2⟩
  left_inv θ := by ext; simp
  right_inv θ := by ext; simp
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
lemma sphereHomeomorph_coe {n : ℕ} (U : Euc n ≃ₗᵢ[ℝ] Euc n)
    (θ : Metric.sphere (0 : Euc n) 1) :
    (sphereHomeomorph U θ).1 = U θ.1 :=
  rfl

open scoped Pointwise in
private lemma measurePreserving_sphereHomeomorph {n : ℕ} (U : Euc n ≃ₗᵢ[ℝ] Euc n) :
    MeasurePreserving (sphereHomeomorph U) (sphereMeas n) (sphereMeas n) := by
  let e := (sphereHomeomorph U).toMeasurableEquiv
  have hcoe : (⇑e : Metric.sphere (0 : Euc n) 1 → Metric.sphere (0 : Euc n) 1) =
      ⇑(sphereHomeomorph U) := rfl
  refine ⟨(sphereHomeomorph U).measurable, Measure.ext fun s hs => ?_⟩
  rw [← hcoe, e.map_apply s, Measure.toSphere_apply' _ (e.measurable hs),
    Measure.toSphere_apply' _ hs]
  have hset :
      Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : Euc n) 1 → Euc n) '' (e ⁻¹' s)) =
        (U.toMeasurableEquiv : Euc n → Euc n) ⁻¹'
          (Set.Ioo (0 : ℝ) 1 •
            ((Subtype.val : Metric.sphere (0 : Euc n) 1 → Euc n) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, (e θ).1, ⟨e θ, hθ, rfl⟩, ?_⟩
      exact (U.map_smul r θ.1).symm
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hUx⟩
      let θ : Metric.sphere (0 : Euc n) 1 := (sphereHomeomorph U).symm y
      have hθs : θ ∈ e ⁻¹' s := by
        change sphereHomeomorph U ((sphereHomeomorph U).symm y) ∈ s
        simpa using hy
      have hUx' : r • y.1 = U x := hUx
      refine ⟨r, hr, θ.1, ⟨θ, hθs, rfl⟩, ?_⟩
      calc
        r • U.symm y.1 = U.symm (r • y.1) := (U.symm.map_smul r y.1).symm
        _ = U.symm (U x) := by rw [hUx']
        _ = x := U.symm_apply_apply x
  rw [hset]
  have hvol :
      MeasureTheory.volume
          ((U.toMeasurableEquiv : Euc n → Euc n) ⁻¹'
            (Set.Ioo (0 : ℝ) 1 •
              ((Subtype.val : Metric.sphere (0 : Euc n) 1 → Euc n) '' s))) =
        MeasureTheory.volume
          (Set.Ioo (0 : ℝ) 1 •
            ((Subtype.val : Metric.sphere (0 : Euc n) 1 → Euc n) '' s)) := by
    rw [← U.toMeasurableEquiv.map_apply]
    have hmap : Measure.map U.toMeasurableEquiv (MeasureTheory.volume : Measure (Euc n)) =
        MeasureTheory.volume := U.measurePreserving.map_eq
    rw [hmap]
  rw [hvol]

lemma integral_sphereHomeomorph {n : ℕ} (U : Euc n ≃ₗᵢ[ℝ] Euc n)
    (f : Metric.sphere (0 : Euc n) 1 → ℝ) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, f (sphereHomeomorph U θ) ∂(sphereMeas n) =
      ∫ θ : Metric.sphere (0 : Euc n) 1, f θ ∂(sphereMeas n) :=
  (measurePreserving_sphereHomeomorph U).integral_comp
    (sphereHomeomorph U).measurableEmbedding f

/-! ### Polar-cutoff variational inequality for arbitrary symmetric positive-definite `A` -/

private noncomputable def stdBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def gradEllipsoidWeight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Euc n) : Euc n :=
  (-(((n : ℝ) - 2) / 2) * (matQuad A ξ) ^ (-(((n : ℝ) + 2) / 4))) • matMulEuc A ξ

private noncomputable def testChi {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) (ξ : Euc n) : ℝ :=
  if ξ = 0 then 0
  else ellipsoidWeight A ξ * stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹)

private lemma testChi_eq_zero_of_norm_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {L : ℝ} (hL : 0 < L) {x : Euc n} (hx : ‖x‖ < Real.exp (-2 * L)) :
    testChi A L x = 0 := by
  unfold testChi
  split_ifs with hx0
  · rfl
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlog : Real.log ‖x‖ < -2 * L := by
      have h1 := Real.log_lt_log hnx hx
      rwa [Real.log_exp] at h1
    have h2L : 0 < 2 * L := by linarith
    have harg : Real.log (‖x‖ ^ 2) * (2 * L)⁻¹ < -2 := by
      rw [Real.log_pow, Nat.cast_ofNat]
      have hmul : 2 * Real.log ‖x‖ < (-2) * (2 * L) := by linarith
      have hmul2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr h2L)
      have hrhs : (-2) * (2 * L) * (2 * L)⁻¹ = -2 := by
        rw [mul_assoc, mul_inv_cancel₀ h2L.ne', mul_one]
      rwa [hrhs] at hmul2
    have hdist : stdBump.rOut ≤ dist (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹) 0 := by
      rw [Real.dist_eq, sub_zero]
      have h1 : stdBump.rOut = 2 := rfl
      have h2 := neg_le_abs (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹)
      linarith
    rw [stdBump.zero_of_le_dist hdist, mul_zero]

private lemma testChi_eq_zero_of_exp_lt_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {L : ℝ} (hL : 0 < L) {x : Euc n} (hx : Real.exp (2 * L) < ‖x‖) :
    testChi A L x = 0 := by
  have hnx : 0 < ‖x‖ := (Real.exp_pos _).trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hnx
  rw [testChi, if_neg hx0]
  have hlog : 2 * L < Real.log ‖x‖ := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have h2L : 0 < 2 * L := by linarith
  have harg : 2 < Real.log (‖x‖ ^ 2) * (2 * L)⁻¹ := by
    rw [Real.log_pow, Nat.cast_ofNat]
    have hmul : 2 * (2 * L) < 2 * Real.log ‖x‖ := by linarith
    have hmul2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr h2L)
    rwa [mul_assoc, mul_inv_cancel₀ h2L.ne', mul_one] at hmul2
  have hdist : stdBump.rOut ≤ dist (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹) 0 := by
    rw [Real.dist_eq, sub_zero]
    have h1 : stdBump.rOut = 2 := rfl
    have h2 := le_abs_self (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹)
    linarith
  rw [stdBump.zero_of_le_dist hdist, mul_zero]

private lemma testChi_zero_notMem_tsupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {L : ℝ} (hL : 0 < L) :
    (0 : Euc n) ∉ tsupport (testChi A L) := by
  have hsub : Function.support (testChi A L) ⊆ (Metric.ball (0 : Euc n) (Real.exp (-2 * L)))ᶜ := by
    intro x hx hball
    exact hx (testChi_eq_zero_of_norm_lt A hL (mem_ball_zero_iff.mp hball))
  have hcl : tsupport (testChi A L) ⊆ (Metric.ball (0 : Euc n) (Real.exp (-2 * L)))ᶜ :=
    closure_minimal hsub Metric.isOpen_ball.isClosed_compl
  intro h0
  exact hcl h0 (Metric.mem_ball_self (Real.exp_pos _))

private lemma testChi_compact_tsupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {L : ℝ} (hL : 0 < L) :
    IsCompact (tsupport (testChi A L)) := by
  have hsub : Function.support (testChi A L) ⊆ Metric.closedBall (0 : Euc n) (Real.exp (2 * L)) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    exact hx (testChi_eq_zero_of_exp_lt_norm A hL hgt)
  have hcl : tsupport (testChi A L) ⊆ Metric.closedBall (0 : Euc n) (Real.exp (2 * L)) :=
    closure_minimal hsub Metric.isClosed_closedBall
  exact (isCompact_closedBall (0 : Euc n) (Real.exp (2 * L))).of_isClosed_subset
    (isClosed_tsupport _) hcl

private lemma testChi_contDiff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v) {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (testChi A L) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (0 : Euc n) (Real.exp (-2 * L)),
        Metric.ball_mem_nhds 0 (Real.exp_pos _),
        fun x hx => testChi_eq_zero_of_norm_lt A hL (mem_ball_zero_iff.mp hx)⟩
  · have hq_smooth : ContDiffAt ℝ ∞ (matQuad A) ξ := (contDiff_matQuad A).contDiffAt
    have hH_smooth : ContDiffAt ℝ ∞ (ellipsoidWeight A) ξ :=
      hq_smooth.rpow_const_of_ne (hA_pos ξ hξ).ne'
    have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hξ).ne'
    have hs_smooth : ContDiffAt ℝ ∞ (fun x : Euc n => Real.log (‖x‖ ^ 2) * (2 * L)⁻¹) ξ :=
      (((contDiff_norm_sq ℝ).contDiffAt).log hnorm_ne).mul contDiffAt_const
    have hψ_smooth : ContDiff ℝ ∞ stdBump := stdBump.contDiff (n := (⊤ : ℕ∞))
    have hψs_smooth :
        ContDiffAt ℝ ∞ (fun x : Euc n => stdBump (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹)) ξ :=
      hψ_smooth.contDiffAt.comp ξ hs_smooth
    refine (hH_smooth.mul hψs_smooth).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hξ, fun x hx => if_neg hx⟩

private noncomputable def matQuadDerivCLM {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Euc n) : Euc n →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (ξ, matMulEuc A ξ)).comp
    ((ContinuousLinearMap.id ℝ (Euc n)).prod (matMulCLM A))

private lemma hasFDerivAt_matQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Euc n) :
    HasFDerivAt (matQuad A) (matQuadDerivCLM A ξ) ξ := by
  have heq : matQuad A = fun x : Euc n => inner ℝ x (matMulCLM A x) :=
    funext (matQuad_eq_inner A)
  rw [heq]
  exact (hasFDerivAt_id ξ).inner ℝ (matMulCLM A).hasFDerivAt

private lemma matQuadDerivCLM_single {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) (ξ : Euc n) (i : Fin n) :
    matQuadDerivCLM A ξ (EuclideanSpace.single i 1) = 2 * (matMulEuc A ξ) i := by
  dsimp [matQuadDerivCLM]
  have hsymm := inner_matMulEuc_symm hA_symm ξ (EuclideanSpace.single i (1 : ℝ))
  rw [hsymm, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  ring

private lemma fderiv_testChi_single {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v)
    {L : ℝ} (hL : 0 < L) {ξ : Euc n} (hξ : ξ ≠ 0) (i : Fin n) :
    fderiv ℝ (testChi A L) ξ (EuclideanSpace.single i 1) =
      stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹) * (gradEllipsoidWeight A ξ) i +
        ellipsoidWeight A ξ * deriv stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹) *
          ((L * ‖ξ‖ ^ 2)⁻¹ * ξ i) := by
  have _ := hL
  let p : ℝ := -(((n : ℝ) - 2) / 4)
  have hH :
      HasFDerivAt (ellipsoidWeight A)
        ((p * (matQuad A ξ) ^ (p - 1)) • matQuadDerivCLM A ξ) ξ :=
    (hasFDerivAt_matQuad A ξ).rpow_const (Or.inl (hA_pos ξ hξ).ne')
  have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hξ).ne'
  have hs :
      HasFDerivAt (fun x : Euc n => Real.log (‖x‖ ^ 2) * (2 * L)⁻¹)
        ((2 * L)⁻¹ • ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ))) ξ :=
    (((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).log hnorm_ne).mul_const (2 * L)⁻¹
  have hψ_diff : Differentiable ℝ stdBump :=
    (stdBump.contDiff (n := 1)).differentiable one_ne_zero
  have hψs :
      HasFDerivAt (fun x : Euc n => stdBump (Real.log (‖x‖ ^ 2) * (2 * L)⁻¹))
        (deriv stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹) •
          ((2 * L)⁻¹ • ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ)))) ξ :=
    (hψ_diff _).hasDerivAt.comp_hasFDerivAt ξ hs
  have hprod :
      HasFDerivAt (testChi A L)
        (ellipsoidWeight A ξ •
            (deriv stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹) •
              ((2 * L)⁻¹ • ((‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ)))) +
          stdBump (Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹) •
            ((p * (matQuad A ξ) ^ (p - 1)) • matQuadDerivCLM A ξ)) ξ :=
    (hH.fun_mul hψs).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hξ, fun x hx => if_neg hx⟩)
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    matQuadDerivCLM_single hA_symm ξ i, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, nsmul_eq_mul, smul_eq_mul]
  have hexp : p - 1 = -(((n : ℝ) + 2) / 4) := by
    dsimp [p]
    ring
  rw [hexp]
  dsimp [gradEllipsoidWeight, p]
  have hinv : (2 * L)⁻¹ * ((‖ξ‖ ^ 2)⁻¹ * (2 * ξ i)) = (L * ‖ξ‖ ^ 2)⁻¹ * ξ i := by
    calc
      (2 * L)⁻¹ * ((‖ξ‖ ^ 2)⁻¹ * (2 * ξ i)) =
          ((2 : ℝ)⁻¹ * 2) * (L⁻¹ * (‖ξ‖ ^ 2)⁻¹) * ξ i := by
        rw [mul_inv]
        ring
      _ = 1 * (L * ‖ξ‖ ^ 2)⁻¹ * ξ i := by
        rw [inv_mul_cancel₀ two_ne_zero, mul_inv]
      _ = (L * ‖ξ‖ ^ 2)⁻¹ * ξ i := by ring
  rw [hinv]
  ring

lemma integral_volumeIoiPow_eq {k : ℕ} (g : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), g r.1 ∂Measure.volumeIoiPow k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * g x := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const k).real_toNNReal),
    MeasureTheory.integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ k) • g a)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx_pos : 0 < x := hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx_pos.le k), smul_eq_mul]

private lemma integral_stdBump_mul_deriv_eq_zero :
    ∫ t : ℝ, stdBump t * deriv stdBump t = 0 := by
  have hψ_diff : Differentiable ℝ stdBump :=
    (stdBump.contDiff (n := 1)).differentiable one_ne_zero
  have hderiv_odd : ∀ t : ℝ, deriv stdBump (-t) = -deriv stdBump t := by
    intro t
    have h1 : HasDerivAt (stdBump ∘ Neg.neg) ((-1 : ℝ) • deriv stdBump (-t)) t :=
      HasDerivAt.scomp t (hψ_diff (-t)).hasDerivAt (hasDerivAt_neg t)
    have hcomp : (stdBump ∘ Neg.neg : ℝ → ℝ) = stdBump :=
      funext (fun x => stdBump.neg x)
    rw [hcomp] at h1
    have h2 := h1.unique (hψ_diff t).hasDerivAt
    simp only [smul_eq_mul] at h2
    linarith
  let k : ℝ → ℝ := fun t => stdBump t * deriv stdBump t
  have hsym : ∫ t : ℝ, k ((-1 : ℝ) * t) = ∫ t : ℝ, k t := by
    rw [Measure.integral_comp_mul_left k (-1 : ℝ)]
    simp
  have hneg : ∫ t : ℝ, k ((-1 : ℝ) * t) = -∫ t : ℝ, k t := by
    have hfun : (fun t : ℝ => k ((-1 : ℝ) * t)) = fun t : ℝ => -k t := by
      ext t
      have hm : (-1 : ℝ) * t = -t := by ring
      dsimp [k]
      rw [hm, stdBump.neg t, hderiv_odd t]
      ring
    rw [hfun, integral_neg]
  linarith

lemma fourier_sphere_ineq_of_posDef
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (φ a : ℝ) (B Bζ : Matrix (Fin n) (Fin n) ℝ)
    (hfourier : SatisfiesPointwiseFourier φ a B Bζ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_symm : A.IsSymm)
    (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v) :
    0 ≤ ∫ θ : Metric.sphere (0 : Euc n) 1,
      (‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight A θ.1))‖ ^ 2 +
        a * (φ - 2 * matQuad (B - Bζ) θ.1) * (ellipsoidWeight A θ.1) ^ 2) ∂(sphereMeas n) := by
  let m := B - Bζ
  let uFn : Metric.sphere (0 : Euc n) 1 → Euc n :=
    fun θ => projVec θ.1 (matMulEuc B (gradEllipsoidWeight A θ.1))
  let wFn : Metric.sphere (0 : Euc n) 1 → Euc n :=
    fun θ => ellipsoidWeight A θ.1 • projVec θ.1 (matMulEuc B θ.1)
  let PFn : Metric.sphere (0 : Euc n) 1 → ℝ :=
    fun θ => ‖uFn θ‖ ^ 2 + a * (φ - 2 * matQuad m θ.1) * (ellipsoidWeight A θ.1) ^ 2
  let QFn : Metric.sphere (0 : Euc n) 1 → ℝ :=
    fun θ => inner ℝ (uFn θ) (wFn θ)
  let RFn : Metric.sphere (0 : Euc n) 1 → ℝ :=
    fun θ => ‖wFn θ‖ ^ 2
  -- Continuity and integrability on the compact unit sphere
  have hq_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => matQuad A θ.1) :=
    (contDiff_matQuad A).continuous.comp continuous_subtype_val
  have hq_ne : ∀ θ : Metric.sphere (0 : Euc n) 1, matQuad A θ.1 ≠ 0 :=
    fun θ => (hA_pos θ.1 (sphere_val_ne_zero θ)).ne'
  have hH_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => ellipsoidWeight A θ.1) :=
    hq_cont.rpow continuous_const (fun θ => Or.inl (hq_ne θ))
  have hgH_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => gradEllipsoidWeight A θ.1) :=
    (continuous_const.mul (hq_cont.rpow continuous_const (fun θ => Or.inl (hq_ne θ)))).smul
      ((matMulCLM A).continuous.comp continuous_subtype_val)
  have hu_cont : Continuous uFn := by
    have hBg : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matMulEuc B (gradEllipsoidWeight A θ.1)) :=
      (matMulCLM B).continuous.comp hgH_cont
    have hinn : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
        inner ℝ (matMulEuc B (gradEllipsoidWeight A θ.1)) θ.1) :=
      Continuous.inner (𝕜 := ℝ) hBg continuous_subtype_val
    exact hBg.sub (hinn.smul continuous_subtype_val)
  have hw_cont : Continuous wFn := by
    have hBθ : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => matMulEuc B θ.1) :=
      (matMulCLM B).continuous.comp continuous_subtype_val
    have hinn : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
        inner ℝ (matMulEuc B θ.1) θ.1) :=
      Continuous.inner (𝕜 := ℝ) hBθ continuous_subtype_val
    exact hH_cont.smul (hBθ.sub (hinn.smul continuous_subtype_val))
  have hP_cont : Continuous PFn :=
    (hu_cont.norm.pow 2).add
      ((continuous_const.mul
        (continuous_const.sub
          (continuous_const.mul ((contDiff_matQuad m).continuous.comp continuous_subtype_val)))).mul
        (hH_cont.pow 2))
  have hR_cont : Continuous RFn := hw_cont.norm.pow 2
  have hP_int : Integrable PFn (sphereMeas n) := sphere_integrable hP_cont
  have hR_int : Integrable RFn (sphereMeas n) := sphere_integrable hR_cont
  -- 1D bump integrals
  have hψ_deriv_cont : Continuous (deriv stdBump) :=
    (stdBump.contDiff (n := 1)).continuous_deriv_one
  have hint_ψ2 : Integrable (fun t : ℝ => (stdBump t) ^ 2) volume := by
    have heq : (fun t : ℝ => (stdBump t) ^ 2) = ((stdBump : ℝ → ℝ) * (stdBump : ℝ → ℝ)) := by
      ext t; exact sq (stdBump t)
    rw [heq]
    exact (stdBump.continuous.mul stdBump.continuous).integrable_of_hasCompactSupport
      stdBump.hasCompactSupport.mul_right
  have hint_ψdψ : Integrable (fun t : ℝ => stdBump t * deriv stdBump t) volume := by
    have heq : (fun t : ℝ => stdBump t * deriv stdBump t) = ((stdBump : ℝ → ℝ) * deriv stdBump) :=
      rfl
    rw [heq]
    exact (stdBump.continuous.mul hψ_deriv_cont).integrable_of_hasCompactSupport
      stdBump.hasCompactSupport.mul_right
  have hint_dψ2 : Integrable (fun t : ℝ => (deriv stdBump t) ^ 2) volume := by
    have heq : (fun t : ℝ => (deriv stdBump t) ^ 2) = (deriv stdBump * deriv stdBump) := by
      ext t; exact sq (deriv stdBump t)
    rw [heq]
    exact (hψ_deriv_cont.mul hψ_deriv_cont).integrable_of_hasCompactSupport
      stdBump.hasCompactSupport.deriv.mul_right
  let Iψ2 : ℝ := ∫ t : ℝ, (stdBump t) ^ 2
  let Idψ2 : ℝ := ∫ t : ℝ, (deriv stdBump t) ^ 2
  have hIψ2_pos : 0 < Iψ2 := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
      (stdBump.continuous.pow 2) hint_ψ2 (fun t => sq_nonneg _) ?_
    have h0 : stdBump 0 = 1 :=
      stdBump.one_of_mem_closedBall (Metric.mem_closedBall_self stdBump.rIn_pos.le)
    rw [h0]
    norm_num
  have hIdψ2_nonneg : 0 ≤ Idψ2 := integral_nonneg (fun t => sq_nonneg _)
  -- Main bound for arbitrary L > 0
  have h_for_L : ∀ L : ℝ, 0 < L →
      0 ≤ L * (Iψ2 * ∫ θ, PFn θ ∂(sphereMeas n)) +
        (1 / L) * (Idψ2 * ∫ θ, RFn θ ∂(sphereMeas n)) := by
    intro L hL
    have ⟨hint, hnonneg⟩ :=
      hfourier (testChi A L) (testChi_contDiff hA_pos hL)
        (testChi_compact_tsupport A hL) (testChi_zero_notMem_tsupport A hL)
    let integrand : Euc n → ℝ := fun ξ =>
      if ξ = 0 then 0
      else
        let θ : Euc n := ‖ξ‖⁻¹ • ξ
        let gradχ : Euc n :=
          WithLp.toLp 2 fun i => fderiv ℝ (testChi A L) ξ (EuclideanSpace.single i 1)
        let Bgrad : Euc n := matMulEuc B gradχ
        let projBgrad : Euc n := Bgrad - inner ℝ Bgrad θ • θ
        ‖projBgrad‖ ^ 2 + a * (φ - 2 * matQuad m θ) * (testChi A L ξ) ^ 2 / ‖ξ‖ ^ 2
    change Integrable integrand volume at hint
    change 0 ≤ ∫ ξ, integrand ξ ∂volume at hnonneg
    let F : Metric.sphere (0 : Euc n) 1 × Set.Ioi (0 : ℝ) → ℝ :=
      fun p => integrand (p.2.1 • p.1.1)
    have hF_comp :
        (fun x : ({0}ᶜ : Set (Euc n)) => integrand x.1) =
          F ∘ homeomorphUnitSphereProd (Euc n) := by
      ext x
      change integrand x.1 =
        integrand (((homeomorphUnitSphereProd (Euc n)).symm
          (homeomorphUnitSphereProd (Euc n) x)).1)
      rw [Homeomorph.symm_apply_apply]
    have hmp := (MeasureTheory.volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
    have hF_int :
        Integrable F
          ((sphereMeas n).prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
      have hint_compl : IntegrableOn integrand ({0}ᶜ : Set (Euc n)) volume := hint.integrableOn
      rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Euc n)).compl]
        at hint_compl
      change Integrable (fun x : ({0}ᶜ : Set (Euc n)) => integrand x.1) (volume.comap Subtype.val)
        at hint_compl
      rw [hF_comp] at hint_compl
      exact (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp hint_compl
    have hpolar :
        ∫ ξ, integrand ξ ∂volume =
          ∫ θ : Metric.sphere (0 : Euc n) 1,
            (∫ r : Set.Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1)) ∂(sphereMeas n) := by
      calc
        ∫ ξ, integrand ξ ∂volume =
            ∫ x : ({0}ᶜ : Set (Euc n)), integrand x.1 ∂(volume.comap Subtype.val) := by
          rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton (0 : Euc n)).compl
            integrand, MeasureTheory.restrict_compl_singleton]
        _ = ∫ p, F p ∂((sphereMeas n).prod
              (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
          rw [hF_comp]
          exact hmp.integral_comp (Homeomorph.measurableEmbedding _) F
        _ = ∫ θ : Metric.sphere (0 : Euc n) 1,
              (∫ r : Set.Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1)) ∂(sphereMeas n) := by
          rw [finrank_euclideanSpace_fin] at hF_int ⊢
          exact integral_prod F hF_int
    -- Pointwise formula for F (θ, r)
    have hF_eval : ∀ (θ : Metric.sphere (0 : Euc n) 1) (y : ℝ), 0 < y →
        integrand (y • θ.1) =
          y ^ (-(n : ℝ)) *
            ((stdBump (Real.log y / L)) ^ 2 * PFn θ +
              (2 / L) * (stdBump (Real.log y / L) * deriv stdBump (Real.log y / L)) * QFn θ +
              (1 / L ^ 2) * (deriv stdBump (Real.log y / L)) ^ 2 * RFn θ) := by
      intro θ y hy
      have hθ_norm : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hθ_ne : θ.1 ≠ 0 := sphere_val_ne_zero θ
      let ξ : Euc n := y • θ.1
      have hξ_norm : ‖ξ‖ = y := by
        simp [ξ, norm_smul, Real.norm_eq_abs, abs_of_pos hy, hθ_norm]
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hξ_norm
        linarith
      have hθ_unit : ‖ξ‖⁻¹ • ξ = θ.1 := by
        rw [hξ_norm, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
      have hlog_arg : Real.log (‖ξ‖ ^ 2) * (2 * L)⁻¹ = Real.log y / L := by
        rw [hξ_norm, Real.log_pow, Nat.cast_ofNat]
        calc
          (2 * Real.log y) * (2 * L)⁻¹ = ((2 : ℝ) * 2⁻¹) * (Real.log y * L⁻¹) := by
            rw [mul_inv]
            ring
          _ = Real.log y / L := by
            rw [mul_inv_cancel₀ two_ne_zero, one_mul, div_eq_mul_inv]
      have hq₀ : 0 < matQuad A θ.1 := hA_pos θ.1 hθ_ne
      have hrpow : ∀ p : ℝ, (matQuad A ξ) ^ p = y ^ (2 * p) * (matQuad A θ.1) ^ p := by
        intro p
        rw [show matQuad A ξ = y ^ 2 * matQuad A θ.1 from matQuad_smul_vec A y θ.1,
          Real.mul_rpow (sq_nonneg y) hq₀.le, ← Real.rpow_natCast y 2,
          ← Real.rpow_mul hy.le ((2 : ℕ) : ℝ) p, Nat.cast_ofNat]
      have hH_scale :
          ellipsoidWeight A ξ = y ^ (-(((n : ℝ) - 2) / 2)) * ellipsoidWeight A θ.1 := by
        unfold ellipsoidWeight
        rw [hrpow]
        congr 2
        ring
      have hgH_scale :
          gradEllipsoidWeight A ξ =
            (y ^ (-((n : ℝ) / 2))) • gradEllipsoidWeight A θ.1 := by
        unfold gradEllipsoidWeight
        rw [hrpow, show matMulEuc A ξ = y • matMulEuc A θ.1 from matMulEuc_smul A y θ.1,
          smul_smul, smul_smul]
        congr 1
        have hexp1 : 2 * (-(((n : ℝ) + 2) / 4)) = -(((n : ℝ) + 2) / 2) := by ring
        have hexp2 : -(((n : ℝ) + 2) / 2) + 1 = -((n : ℝ) / 2) := by ring
        rw [hexp1]
        calc
          -(((n : ℝ) - 2) / 2) * (y ^ (-(((n : ℝ) + 2) / 2)) *
              (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) * y =
            (y ^ (-(((n : ℝ) + 2) / 2)) * y) *
              (-(((n : ℝ) - 2) / 2) * (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) := by ring
          _ = y ^ (-((n : ℝ) / 2)) *
              (-(((n : ℝ) - 2) / 2) * (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) := by
            rw [← Real.rpow_add_one hy.ne', hexp2]
      have hrad_scale :
          (ellipsoidWeight A ξ * deriv stdBump (Real.log y / L) * (L * y ^ 2)⁻¹) • ξ =
            (y ^ (-((n : ℝ) / 2)) * (deriv stdBump (Real.log y / L) / L) *
              ellipsoidWeight A θ.1) • θ.1 := by
        change (ellipsoidWeight A ξ * deriv stdBump (Real.log y / L) * (L * y ^ 2)⁻¹) •
            (y • θ.1) = _
        rw [smul_smul, hH_scale]
        congr 1
        have hexp : -(((n : ℝ) - 2) / 2) - 1 = -((n : ℝ) / 2) := by ring
        calc
          y ^ (-(((n : ℝ) - 2) / 2)) * ellipsoidWeight A θ.1 *
              deriv stdBump (Real.log y / L) * (L * y ^ 2)⁻¹ * y =
            (y ^ (-(((n : ℝ) - 2) / 2)) * (y⁻¹ * (y⁻¹ * y))) *
              (deriv stdBump (Real.log y / L) * L⁻¹) * ellipsoidWeight A θ.1 := by
            rw [mul_inv, sq, mul_inv]
            ring
          _ = (y ^ (-(((n : ℝ) - 2) / 2)) / y) *
              (deriv stdBump (Real.log y / L) / L) * ellipsoidWeight A θ.1 := by
            rw [inv_mul_cancel₀ hy.ne', mul_one, ← div_eq_mul_inv, ← div_eq_mul_inv]
          _ = y ^ (-((n : ℝ) / 2)) *
              (deriv stdBump (Real.log y / L) / L) * ellipsoidWeight A θ.1 := by
            rw [← Real.rpow_sub_one hy.ne', hexp]
      have hgrad_eq :
          (WithLp.toLp 2 fun i => fderiv ℝ (testChi A L) ξ (EuclideanSpace.single i 1)) =
            (y ^ (-((n : ℝ) / 2))) •
              (stdBump (Real.log y / L) • gradEllipsoidWeight A θ.1 +
                (deriv stdBump (Real.log y / L) / L * ellipsoidWeight A θ.1) • θ.1) := by
        ext i
        rw [PiLp.toLp_apply, fderiv_testChi_single hA_symm hA_pos hL hξ_ne i,
          hlog_arg, hξ_norm]
        have hri := congr_arg (fun v : Euc n => v i) hrad_scale
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hri ⊢
        rw [hgH_scale]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hri' :
            ellipsoidWeight A ξ * deriv stdBump (Real.log y / L) * ((L * y ^ 2)⁻¹ * ξ i) =
              y ^ (-((n : ℝ) / 2)) * (deriv stdBump (Real.log y / L) / L) *
                ellipsoidWeight A θ.1 * θ.1 i := by
          rw [← mul_assoc, hri]
        rw [hri']
        ring
      have hproj_eq :
          projVec θ.1 (matMulEuc B
            (WithLp.toLp 2 fun i => fderiv ℝ (testChi A L) ξ (EuclideanSpace.single i 1))) =
            (y ^ (-((n : ℝ) / 2))) •
              (stdBump (Real.log y / L) • uFn θ +
                (deriv stdBump (Real.log y / L) / L) • wFn θ) := by
        rw [hgrad_eq, matMulEuc_smul, projVec_smul, matMulEuc_add, projVec_add,
          matMulEuc_smul, projVec_smul, matMulEuc_smul, projVec_smul]
        congr 1
        dsimp [uFn, wFn]
        rw [smul_smul]
      have hy_sq1 : (y ^ (-((n : ℝ) / 2))) ^ 2 = y ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy.le, Nat.cast_ofNat]
        congr 1
        ring
      have hy_sq2 : (y ^ (-(((n : ℝ) - 2) / 2))) ^ 2 / y ^ 2 = y ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy.le, ← Real.rpow_natCast y 2,
          ← Real.rpow_sub hy, Nat.cast_ofNat]
        congr 1
        ring
      dsimp only [integrand]
      rw [if_neg hξ_ne]
      rw [hθ_unit]
      change ‖projVec θ.1 (matMulEuc B
          (WithLp.toLp 2 fun i => fderiv ℝ (testChi A L) ξ (EuclideanSpace.single i 1)))‖ ^ 2 +
          a * (φ - 2 * matQuad m θ.1) * (testChi A L ξ) ^ 2 / ‖ξ‖ ^ 2 = _
      rw [hproj_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy_sq1,
        norm_smul_add_smul_sq, testChi, if_neg hξ_ne, hlog_arg, hξ_norm, hH_scale]
      have hpot :
          a * (φ - 2 * matQuad m θ.1) *
              (y ^ (-(((n : ℝ) - 2) / 2)) * ellipsoidWeight A θ.1 *
                stdBump (Real.log y / L)) ^ 2 / y ^ 2 =
            y ^ (-(n : ℝ)) * ((stdBump (Real.log y / L)) ^ 2 *
              (a * (φ - 2 * matQuad m θ.1) * (ellipsoidWeight A θ.1) ^ 2)) := by
        calc
          a * (φ - 2 * matQuad m θ.1) *
              (y ^ (-(((n : ℝ) - 2) / 2)) * ellipsoidWeight A θ.1 *
                stdBump (Real.log y / L)) ^ 2 / y ^ 2 =
            ((y ^ (-(((n : ℝ) - 2) / 2))) ^ 2 / y ^ 2) *
              ((stdBump (Real.log y / L)) ^ 2 *
                (a * (φ - 2 * matQuad m θ.1) * (ellipsoidWeight A θ.1) ^ 2)) := by ring
          _ = y ^ (-(n : ℝ)) * ((stdBump (Real.log y / L)) ^ 2 *
                (a * (φ - 2 * matQuad m θ.1) * (ellipsoidWeight A θ.1) ^ 2)) := by
            rw [hy_sq2]
      rw [hpot]
      dsimp [PFn, QFn, RFn]
      ring
    -- Evaluate inner radial integral via log substitution
    have hinner : ∀ θ : Metric.sphere (0 : Euc n) 1,
        ∫ r : Set.Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1) =
          L * Iψ2 * PFn θ + (1 / L) * Idψ2 * RFn θ := by
      intro θ
      rw [integral_volumeIoiPow_eq (fun y => integrand (y • θ.1))]
      let h1D : ℝ → ℝ := fun t =>
        (stdBump t) ^ 2 * PFn θ +
          (2 / L) * (stdBump t * deriv stdBump t) * QFn θ +
          (1 / L ^ 2) * (deriv stdBump t) ^ 2 * RFn θ
      have hcongr :
          ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) * integrand (y • θ.1) =
            ∫ y in Set.Ioi (0 : ℝ), y⁻¹ • h1D (Real.log y / L) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
        have hy_pos : 0 < y := hy
        rw [hF_eval θ y hy_pos, ← mul_assoc]
        have hpow : y ^ (n - 1) * y ^ (-(n : ℝ)) = y⁻¹ := by
          have hn1 : 1 ≤ n := by omega
          rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy_pos,
            Nat.cast_sub hn1, Nat.cast_one,
            show (n : ℝ) - 1 + -(n : ℝ) = -1 by ring, Real.rpow_neg_one]
        rw [hpow, smul_eq_mul]
      rw [hcongr,
        MeasureTheory.integral_comp_log_Ioi_zero (fun s => h1D (s / L)),
        Measure.integral_comp_div h1D L, abs_of_pos hL, smul_eq_mul]
      have hint1 : Integrable (fun t : ℝ => (stdBump t) ^ 2 * PFn θ) volume :=
        hint_ψ2.mul_const (PFn θ)
      have hint2 :
          Integrable (fun t : ℝ => (2 / L) * (stdBump t * deriv stdBump t) * QFn θ) volume :=
        (hint_ψdψ.const_mul (2 / L)).mul_const (QFn θ)
      have hint3 :
          Integrable (fun t : ℝ => (1 / L ^ 2) * (deriv stdBump t) ^ 2 * RFn θ) volume :=
        (hint_dψ2.const_mul (1 / L ^ 2)).mul_const (RFn θ)
      have hsum_int :
          ∫ t : ℝ, h1D t =
            Iψ2 * PFn θ +
              (2 / L) * (∫ t : ℝ, stdBump t * deriv stdBump t) * QFn θ +
              (1 / L ^ 2) * Idψ2 * RFn θ := by
        dsimp [h1D]
        rw [integral_add (hint1.fun_add hint2) hint3, integral_add hint1 hint2,
          integral_mul_const, integral_mul_const, integral_const_mul,
          integral_mul_const, integral_const_mul]
      rw [hsum_int, integral_stdBump_mul_deriv_eq_zero]
      have hLne : L ≠ 0 := hL.ne'
      calc
        L * (Iψ2 * PFn θ + (2 / L) * 0 * QFn θ + (1 / L ^ 2) * Idψ2 * RFn θ) =
            L * Iψ2 * PFn θ + (L * L⁻¹) * (1 / L) * Idψ2 * RFn θ := by
          rw [sq, one_div]
          ring
        _ = L * Iψ2 * PFn θ + (1 / L) * Idψ2 * RFn θ := by
          rw [mul_inv_cancel₀ hLne, one_mul]
    rw [hpolar] at hnonneg
    have houter :
        ∫ θ : Metric.sphere (0 : Euc n) 1,
            (∫ r : Set.Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1)) ∂(sphereMeas n) =
          L * (Iψ2 * ∫ θ, PFn θ ∂(sphereMeas n)) +
            (1 / L) * (Idψ2 * ∫ θ, RFn θ ∂(sphereMeas n)) := by
      simp_rw [hinner]
      rw [integral_add (hP_int.const_mul (L * Iψ2)) (hR_int.const_mul ((1 / L) * Idψ2)),
        integral_const_mul, integral_const_mul]
      ring
    rwa [houter] at hnonneg
  -- Conclude 0 ≤ ∫ PFn ∂σ by sending L → ∞
  have hR_int_nonneg : 0 ≤ Idψ2 * ∫ θ, RFn θ ∂(sphereMeas n) :=
    mul_nonneg hIdψ2_nonneg (integral_nonneg (fun θ => sq_nonneg _))
  have hprod_nonneg : 0 ≤ Iψ2 * ∫ θ, PFn θ ∂(sphereMeas n) :=
    nonneg_of_forall_pos_linear_inv_bound hR_int_nonneg h_for_L
  exact nonneg_of_mul_nonneg_right hprod_nonneg hIψ2_pos

/-! ### Regularized covariance matrix `W_δ` helpers -/

private lemma ellipsoidWeight_sq_cont {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v) :
    Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => (ellipsoidWeight A θ.1) ^ 2) := by
  have hq : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => matQuad A θ.1) :=
    (contDiff_matQuad A).continuous.comp continuous_subtype_val
  exact (hq.rpow continuous_const
    (fun θ => Or.inl (hA_pos θ.1 (sphere_val_ne_zero θ)).ne')).pow 2

private lemma ellipsoidZ_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v) :
    0 < ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) := by
  have hcont := ellipsoidWeight_sq_cont hA_pos
  refine integral_pos_of_integrable_nonneg_nonzero (x := unitSpherePt n)
    hcont (sphere_integrable hcont) (fun θ => sq_nonneg _) ?_
  have hq : 0 < matQuad A (unitSpherePt n).1 :=
    hA_pos _ (sphere_val_ne_zero (unitSpherePt n))
  exact pow_ne_zero 2 (Real.rpow_pos_of_pos hq _).ne'

private lemma trace_ellipsoidCovMatrix_mul {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v)
    (N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (ellipsoidCovMatrix A * N) =
      (∫ θ : Metric.sphere (0 : Euc n) 1,
        matQuad N θ.1 * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)) /
      (∫ θ : Metric.sphere (0 : Euc n) 1,
        (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)) := by
  let Z : ℝ := ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)
  have hH_cont := ellipsoidWeight_sq_cont hA_pos
  have h_entry_int : ∀ i j : Fin n,
      Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        (θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2) * N j i) (sphereMeas n) := by
    intro i j
    have hci : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    have hcj : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    exact sphere_integrable (((hci.mul hcj).mul hH_cont).mul continuous_const)
  unfold ellipsoidCovMatrix Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  change (∑ i : Fin n, ∑ j : Fin n,
      (∫ θ : Metric.sphere (0 : Euc n) 1,
        θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)) / Z * N j i) =
    (∫ θ : Metric.sphere (0 : Euc n) 1,
      matQuad N θ.1 * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)) / Z
  have hpull :
      (∑ i : Fin n, ∑ j : Fin n,
        (∫ θ : Metric.sphere (0 : Euc n) 1,
          θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n)) / Z * N j i) =
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2) * N j i ∂(sphereMeas n)) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    ring
  rw [hpull]
  congr 1
  have hsum1 :
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2) * N j i ∂(sphereMeas n)) =
      ∑ i : Fin n,
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (∑ j : Fin n, (θ.1 i * θ.1 j * (ellipsoidWeight A θ.1) ^ 2) * N j i) ∂(sphereMeas n) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum Finset.univ (fun j _ => h_entry_int i j)).symm
  rw [hsum1,
    ← integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => h_entry_int i j))]
  congr 1 with θ
  unfold matQuad
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Eigenbasis helpers for symmetric matrices -/

lemma matMulEuc_eigenvectorBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (j : Fin n) :
    matMulEuc B (hB.eigenvectorBasis j) = hB.eigenvalues j • hB.eigenvectorBasis j := by
  ext i
  have h := congr_fun (hB.mulVec_eigenvectorBasis j) i
  simpa [matMulEuc, PiLp.toLp_apply, Matrix.mulVec, dotProduct] using h

private lemma matMulEuc_repr_symm_of_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (Euc n)) (d : Fin n → ℝ)
    (hMb : ∀ j : Fin n, matMulEuc M (b j) = d j • b j) (v : Euc n) :
    matMulEuc M (b.repr.symm v) =
      b.repr.symm (WithLp.toLp 2 fun i : Fin n => d i * v i) := by
  rw [← b.sum_repr_symm v, matMulEuc_sum]
  have hterm :
      (∑ i : Fin n, matMulEuc M (v i • b i)) =
        ∑ i : Fin n, ((WithLp.toLp 2 fun k : Fin n => d k * v k) i) • b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matMulEuc_smul, hMb i, smul_smul, PiLp.toLp_apply, mul_comm]
  rw [hterm, b.sum_repr_symm]

private lemma matQuad_repr_symm_of_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (Euc n)) (d : Fin n → ℝ)
    (hMb : ∀ j : Fin n, matMulEuc M (b j) = d j • b j) (v : Euc n) :
    matQuad M (b.repr.symm v) = ∑ i : Fin n, d i * (v i) ^ 2 := by
  rw [matQuad_eq_inner, matMulEuc_repr_symm_of_diag b d hMb v, b.repr.symm.inner_map_map]
  simp only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma norm_matMulEuc_repr_symm_sq_of_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (Euc n)) (d : Fin n → ℝ)
    (hMb : ∀ j : Fin n, matMulEuc M (b j) = d j • b j) (v : Euc n) :
    ‖matMulEuc M (b.repr.symm v)‖ ^ 2 = ∑ i : Fin n, (d i) ^ 2 * (v i) ^ 2 := by
  rw [matMulEuc_repr_symm_of_diag b d hMb v, b.repr.symm.norm_map,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => by
    rw [PiLp.toLp_apply]
    ring

/-! ### Spherical 2nd and 4th moments via orthogonal symmetries -/

noncomputable def signFlipEquiv {n : ℕ} (i : Fin n) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun k : Fin n =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma signFlipEquiv_apply {n : ℕ} (i : Fin n) (v : Euc n) (k : Fin n) :
    signFlipEquiv i v k = if k = i then -v k else v k := by
  simp only [signFlipEquiv, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

private lemma sphere_moment_offdiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, θ.1 i * θ.1 j ∂(sphereMeas n) = 0 := by
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => θ.1 i * θ.1 j
  have hinv := integral_sphereHomeomorph (signFlipEquiv i) f
  have hneg :
      (fun θ : Metric.sphere (0 : Euc n) 1 => f (sphereHomeomorph (signFlipEquiv i) θ)) =
        fun θ => -f θ := by
    ext θ
    dsimp [f]
    rw [signFlipEquiv_apply, signFlipEquiv_apply, if_pos rfl, if_neg hij.symm]
    ring
  rw [hneg, integral_neg] at hinv
  dsimp [f] at hinv
  linarith

private lemma sphere_moment_sq_eq {n : ℕ} (i k : Fin n) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 ∂(sphereMeas n) =
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 k) ^ 2 ∂(sphereMeas n) := by
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
  have hinv :=
    integral_sphereHomeomorph U (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 k) ^ 2)
  rw [← hinv]
  congr 1 with θ
  have hcoord : U θ.1 k = θ.1 i := by
    simp [U, Equiv.piCongrLeft']
  rw [sphereHomeomorph_coe, hcoord]

lemma sphere_moment_sq {n : ℕ} [NeZero n] (i : Fin n) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 ∂(sphereMeas n) =
      (∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)) / (n : ℝ) := by
  let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
  have hsum :
      (∑ k : Fin n, ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 k) ^ 2 ∂(sphereMeas n)) = S := by
    have hint_k : ∀ k : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 k) ^ 2) (sphereMeas n) :=
      fun k => sphere_integrable
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val).pow 2)
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_k k)]
    change _ = ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
    congr 1 with θ
    rw [← EuclideanSpace.real_norm_sq_eq θ.1, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  have hconst :
      (∑ k : Fin n, ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 k) ^ 2 ∂(sphereMeas n)) =
        (n : ℝ) * ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 ∂(sphereMeas n) := by
    calc
      (∑ k : Fin n, ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 k) ^ 2 ∂(sphereMeas n)) =
          ∑ _k : Fin n, ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 ∂(sphereMeas n) :=
        Finset.sum_congr rfl fun k _ => (sphere_moment_sq_eq i k).symm
      _ = (n : ℝ) * ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 ∂(sphereMeas n) := by
        simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eq_div_iff hn0, mul_comm, ← hconst, hsum]

lemma sphere_integral_matQuad {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, matQuad M θ.1 ∂(sphereMeas n) =
      ((∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)) / (n : ℝ)) *
        Matrix.trace M := by
  let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i * M i j * θ.1 j)
        (sphereMeas n) := by
    intro i j
    have hci : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    have hcj : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    exact sphere_integrable ((hci.mul continuous_const).mul hcj)
  unfold matQuad
  rw [integral_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
  have hrow : ∀ i : Fin n,
      (∫ θ : Metric.sphere (0 : Euc n) 1, (∑ j : Fin n, θ.1 i * M i j * θ.1 j) ∂(sphereMeas n)) =
        (S / (n : ℝ)) * M i i := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ => hint_ij i j)]
    have hterm : ∀ j : Fin n,
        (∫ θ : Metric.sphere (0 : Euc n) 1, θ.1 i * M i j * θ.1 j ∂(sphereMeas n)) =
          if j = i then (S / (n : ℝ)) * M i i else 0 := by
      intro j
      have hfactor :
          (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i * M i j * θ.1 j) =
            fun θ => M i j * (θ.1 i * θ.1 j) := by
        ext θ; ring
      rw [hfactor, integral_const_mul]
      by_cases hji : j = i
      · subst hji
        have hsq :
            (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j * θ.1 j) =
              fun θ => (θ.1 j) ^ 2 := by
          ext θ; ring
        rw [if_pos rfl, hsq, sphere_moment_sq j, mul_comm]
      · rw [if_neg hji, sphere_moment_offdiag (Ne.symm hji), mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hrow, ← Finset.mul_sum]
  rfl

private lemma sphere_moment_three_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 3 * θ.1 j ∂(sphereMeas n) = 0 := by
  let f : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (θ.1 i) ^ 3 * θ.1 j
  have hinv := integral_sphereHomeomorph (signFlipEquiv j) f
  have hneg :
      (fun θ : Metric.sphere (0 : Euc n) 1 => f (sphereHomeomorph (signFlipEquiv j) θ)) =
        fun θ => -f θ := by
    ext θ
    dsimp [f]
    rw [signFlipEquiv_apply, signFlipEquiv_apply, if_neg hij, if_pos rfl]
    ring
  rw [hneg, integral_neg] at hinv
  dsimp [f] at hinv
  linarith

private lemma sphere_moment_pow4_eq {n : ℕ} (i k : Fin n) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 4 ∂(sphereMeas n) =
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 k) ^ 4 ∂(sphereMeas n) := by
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
  have hinv :=
    integral_sphereHomeomorph U (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 k) ^ 4)
  rw [← hinv]
  congr 1 with θ
  have hcoord : U θ.1 k = θ.1 i := by
    simp [U, Equiv.piCongrLeft']
  rw [sphereHomeomorph_coe, hcoord]

private lemma sphere_moment_sq_sq_eq {n : ℕ} {i₀ i₁ i j : Fin n}
    (hi₀₁ : i₀ ≠ i₁) (hij : i ≠ j) :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * (θ.1 j) ^ 2 ∂(sphereMeas n) =
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i₀) ^ 2 * (θ.1 i₁) ^ 2 ∂(sphereMeas n) := by
  let e₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let p : Fin n := e₁ i₁
  have hp : p ≠ i := by
    intro hpi
    have h1 : e₁ i₁ = e₁ i₀ := by simp [e₁, p, hpi]
    exact hi₀₁ (e₁.injective h1).symm
  let e₂ : Equiv.Perm (Fin n) := Equiv.swap p j
  let e : Equiv.Perm (Fin n) := e₁.trans e₂
  have hei₀ : e i₀ = i := by
    change e₂ (e₁ i₀) = i
    have h1 : e₁ i₀ = i := Equiv.swap_apply_left i₀ i
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hp.symm hij
  have hei₁ : e i₁ = j := by
    change e₂ p = j
    exact Equiv.swap_apply_left p j
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hinv :=
    integral_sphereHomeomorph U
      (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i) ^ 2 * (θ.1 j) ^ 2)
  rw [← hinv]
  congr 1 with θ
  have hci : U θ.1 i = θ.1 i₀ := by
    change θ.1 (e.symm i) = θ.1 i₀
    rw [← hei₀, Equiv.symm_apply_apply]
  have hcj : U θ.1 j = θ.1 i₁ := by
    change θ.1 (e.symm j) = θ.1 i₁
    rw [← hei₁, Equiv.symm_apply_apply]
  rw [sphereHomeomorph_coe, hci, hcj]

private noncomputable def rot45Fun {n : ℕ} (i₀ i₁ : Fin n) (v : Euc n) : Euc n :=
  WithLp.toLp 2 fun k : Fin n =>
    if k = i₀ then (Real.sqrt 2)⁻¹ * (v i₀ + v i₁)
    else if k = i₁ then (Real.sqrt 2)⁻¹ * (v i₀ - v i₁)
    else v k

private lemma rot45Fun_involutive {n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) (v : Euc n) :
    rot45Fun i₀ i₁ (rot45Fun i₀ i₁ v) = v := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h0 : rot45Fun i₀ i₁ v i₀ = (Real.sqrt 2)⁻¹ * (v i₀ + v i₁) := by
    simp [rot45Fun, PiLp.toLp_apply]
  have h1 : rot45Fun i₀ i₁ v i₁ = (Real.sqrt 2)⁻¹ * (v i₀ - v i₁) := by
    simp [rot45Fun, PiLp.toLp_apply, hi.symm]
  ext k
  change (if k = i₀ then (Real.sqrt 2)⁻¹ * (rot45Fun i₀ i₁ v i₀ + rot45Fun i₀ i₁ v i₁)
    else if k = i₁ then (Real.sqrt 2)⁻¹ * (rot45Fun i₀ i₁ v i₀ - rot45Fun i₀ i₁ v i₁)
    else rot45Fun i₀ i₁ v k) = v k
  by_cases hk0 : k = i₀
  · rw [if_pos hk0, h0, h1, hk0]
    calc
      (Real.sqrt 2)⁻¹ *
          ((Real.sqrt 2)⁻¹ * (v i₀ + v i₁) + (Real.sqrt 2)⁻¹ * (v i₀ - v i₁)) =
        (((Real.sqrt 2)⁻¹) ^ 2 * 2) * v i₀ := by ring
      _ = v i₀ := by
        rw [hs2]
        norm_num
  · rw [if_neg hk0]
    by_cases hk1 : k = i₁
    · rw [if_pos hk1, h0, h1, hk1]
      calc
        (Real.sqrt 2)⁻¹ *
            ((Real.sqrt 2)⁻¹ * (v i₀ + v i₁) - (Real.sqrt 2)⁻¹ * (v i₀ - v i₁)) =
          (((Real.sqrt 2)⁻¹) ^ 2 * 2) * v i₁ := by ring
        _ = v i₁ := by
          rw [hs2]
          norm_num
    · rw [if_neg hk1]
      simp [rot45Fun, PiLp.toLp_apply, hk0, hk1]

private lemma rot45Fun_norm {n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) (v : Euc n) :
    ‖rot45Fun i₀ i₁ v‖ = ‖v‖ := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h0 : rot45Fun i₀ i₁ v i₀ = (Real.sqrt 2)⁻¹ * (v i₀ + v i₁) := by
    simp [rot45Fun, PiLp.toLp_apply]
  have h1 : rot45Fun i₀ i₁ v i₁ = (Real.sqrt 2)⁻¹ * (v i₀ - v i₁) := by
    simp [rot45Fun, PiLp.toLp_apply, hi.symm]
  have hsq : ‖rot45Fun i₀ i₁ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    let d : Fin n → ℝ := fun k => (rot45Fun i₀ i₁ v k) ^ 2 - (v k) ^ 2
    change (∑ k : Fin n, d k) = 0
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n)))]
    · rw [Finset.sum_pair hi]
      change ((rot45Fun i₀ i₁ v i₀) ^ 2 - (v i₀) ^ 2) +
        ((rot45Fun i₀ i₁ v i₁) ^ 2 - (v i₁) ^ 2) = 0
      rw [h0, h1]
      calc
        ((Real.sqrt 2)⁻¹ * (v i₀ + v i₁)) ^ 2 - (v i₀) ^ 2 +
            (((Real.sqrt 2)⁻¹ * (v i₀ - v i₁)) ^ 2 - (v i₁) ^ 2) =
          (((Real.sqrt 2)⁻¹) ^ 2 * 2 - 1) * ((v i₀) ^ 2 + (v i₁) ^ 2) := by ring
        _ = 0 := by
          rw [hs2]
          norm_num
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change (rot45Fun i₀ i₁ v k) ^ 2 - (v k) ^ 2 = 0
      have hk_eq : rot45Fun i₀ i₁ v k = v k := by
        simp [rot45Fun, PiLp.toLp_apply, hk.1, hk.2]
      rw [hk_eq, sub_self]
  nlinarith [norm_nonneg (rot45Fun i₀ i₁ v), norm_nonneg v]

private noncomputable def rot45Equiv {n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) :
    Euc n ≃ₗᵢ[ℝ] Euc n where
  toFun := rot45Fun i₀ i₁
  invFun := rot45Fun i₀ i₁
  left_inv := rot45Fun_involutive hi
  right_inv := rot45Fun_involutive hi
  map_add' u v := by
    ext k
    simp only [rot45Fun, PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    simp only [rot45Fun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' := rot45Fun_norm hi

lemma sphere_fourth_moments {n : ℕ} (hn : 2 ≤ n) :
    let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
    let J : ℝ := S / ((n : ℝ) * ((n : ℝ) + 2))
    (∀ i : Fin n,
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 4 ∂(sphereMeas n) = 3 * J) ∧
    (∀ i j : Fin n, i ≠ j →
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * (θ.1 j) ^ 2 ∂(sphereMeas n) = J) := by
  haveI : NeZero n := ⟨by omega⟩
  let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hval := congr_arg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  let I4 : ℝ := ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i₀) ^ 4 ∂(sphereMeas n)
  let I22 : ℝ := ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i₀) ^ 2 * (θ.1 i₁) ^ 2 ∂(sphereMeas n)
  have hI4_eq : I4 = 3 * I22 := by
    have hinv :=
      integral_sphereHomeomorph (rot45Equiv hi₀₁)
        (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i₀) ^ 4)
    have hs4 : ((Real.sqrt 2)⁻¹) ^ 4 = (1 : ℝ) / 4 := by
      have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        ((Real.sqrt 2)⁻¹) ^ 4 = (((Real.sqrt 2)⁻¹) ^ 2) ^ 2 := by ring
        _ = ((2 : ℝ)⁻¹) ^ 2 := by rw [hs2]
        _ = (1 : ℝ) / 4 := by norm_num
    have hexpand :
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
            ((sphereHomeomorph (rot45Equiv hi₀₁) θ).1 i₀) ^ 4) =
          fun θ =>
            ((1 : ℝ) / 4) *
              ((θ.1 i₀) ^ 4 + 4 * ((θ.1 i₀) ^ 3 * θ.1 i₁) +
                6 * ((θ.1 i₀) ^ 2 * (θ.1 i₁) ^ 2) +
                4 * ((θ.1 i₁) ^ 3 * θ.1 i₀) + (θ.1 i₁) ^ 4) := by
      ext θ
      have h0 : rot45Fun i₀ i₁ θ.1 i₀ = (Real.sqrt 2)⁻¹ * (θ.1 i₀ + θ.1 i₁) := by
        simp [rot45Fun, PiLp.toLp_apply]
      change (rot45Fun i₀ i₁ θ.1 i₀) ^ 4 = _
      rw [h0, mul_pow, hs4]
      ring
    rw [hexpand, integral_const_mul] at hinv
    have hc0 : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.comp continuous_subtype_val
    have hc1 : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i₁) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₁).continuous.comp continuous_subtype_val
    have hi_a : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i₀) ^ 4)
        (sphereMeas n) := sphere_integrable (hc0.pow 4)
    have hi_b : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        4 * ((θ.1 i₀) ^ 3 * θ.1 i₁)) (sphereMeas n) :=
      sphere_integrable (continuous_const.mul ((hc0.pow 3).mul hc1))
    have hi_c : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        6 * ((θ.1 i₀) ^ 2 * (θ.1 i₁) ^ 2)) (sphereMeas n) :=
      sphere_integrable (continuous_const.mul ((hc0.pow 2).mul (hc1.pow 2)))
    have hi_d : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        4 * ((θ.1 i₁) ^ 3 * θ.1 i₀)) (sphereMeas n) :=
      sphere_integrable (continuous_const.mul ((hc1.pow 3).mul hc0))
    have hi_e : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i₁) ^ 4)
        (sphereMeas n) := sphere_integrable (hc1.pow 4)
    rw [integral_add (((hi_a.fun_add hi_b).fun_add hi_c).fun_add hi_d) hi_e,
      integral_add ((hi_a.fun_add hi_b).fun_add hi_c) hi_d,
      integral_add (hi_a.fun_add hi_b) hi_c,
      integral_add hi_a hi_b,
      integral_const_mul, integral_const_mul, integral_const_mul,
      sphere_moment_three_one hi₀₁, sphere_moment_three_one hi₀₁.symm,
      ← sphere_moment_pow4_eq i₀ i₁] at hinv
    change (1 : ℝ) / 4 * (I4 + 4 * 0 + 6 * I22 + 4 * 0 + I4) = I4 at hinv
    linarith
  have hsum_all :
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * (θ.1 j) ^ 2 ∂(sphereMeas n)) = S := by
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i) ^ 2 * (θ.1 j) ^ 2)
          (sphereMeas n) := by
      intro i j
      have hci : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
      have hcj : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
      exact sphere_integrable ((hci.pow 2).mul (hcj.pow 2))
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * (θ.1 j) ^ 2 ∂(sphereMeas n)) =
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          (∑ i : Fin n, ∑ j : Fin n, (θ.1 i) ^ 2 * (θ.1 j) ^ 2) ∂(sphereMeas n) := by
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_finsetSum Finset.univ (fun j _ => hint_ij i j)).symm
    rw [h1]
    change _ = ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
    congr 1 with θ
    have hsq :
        (∑ i : Fin n, ∑ j : Fin n, (θ.1 i) ^ 2 * (θ.1 j) ^ 2) =
          (∑ i : Fin n, (θ.1 i) ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsq, ← EuclideanSpace.real_norm_sq_eq θ.1, mem_sphere_zero_iff_norm.mp θ.2]
    norm_num
  have hterm_val : ∀ i j : Fin n,
      (∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * (θ.1 j) ^ 2 ∂(sphereMeas n)) =
        (if j = i then 2 * I22 else 0) + I22 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      have h4 :
          (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 j) ^ 2 * (θ.1 j) ^ 2) =
            fun θ => (θ.1 j) ^ 4 := by
        ext θ; ring
      rw [if_pos rfl, h4, sphere_moment_pow4_eq j i₀]
      change I4 = 2 * I22 + I22
      linarith
    · rw [if_neg hji, zero_add, sphere_moment_sq_sq_eq hi₀₁ (Ne.symm hji)]
  simp_rw [hterm_val] at hsum_all
  have hsum_eval :
      (∑ i : Fin n, ∑ j : Fin n, ((if j = i then 2 * I22 else 0) + I22)) =
        (n : ℝ) * ((n : ℝ) + 2) * I22 := by
    have hinner_sum : ∀ i : Fin n,
        (∑ j : Fin n, ((if j = i then 2 * I22 else 0) + I22)) = ((n : ℝ) + 2) * I22 := by
      intro i
      rw [Finset.sum_add_distrib]
      simp
      ring
    simp_rw [hinner_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_eval] at hsum_all
  have hden_ne : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hI22_val : I22 = S / ((n : ℝ) * ((n : ℝ) + 2)) := by
    rw [eq_div_iff hden_ne, mul_comm]
    exact hsum_all
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [sphere_moment_pow4_eq i i₀]
    change I4 = 3 * (S / ((n : ℝ) * ((n : ℝ) + 2)))
    rw [hI4_eq, hI22_val]
  · rw [sphere_moment_sq_sq_eq hi₀₁ hij]
    exact hI22_val

private lemma dotProduct_mulVec_eq_matQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    dotProduct (star v.ofLp) (M.mulVec v.ofLp) = matQuad M v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, matQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change v.ofLp i * (M i j * v.ofLp j) = v.ofLp i * M i j * v.ofLp j
  ring

private lemma posDef_of_isSymm_matQuad_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad M v) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM_symm) (fun x hx => ?_)
  let v : Euc n := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv0 =>
    hx (funext fun i => congr_arg (fun u : Euc n => u i) hv0)
  have heq : dotProduct (star x) (M.mulVec x) = matQuad M v :=
    dotProduct_mulVec_eq_matQuad M v
  rw [heq]
  exact hM_pos v hv_ne

private lemma matQuad_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : Euc n} (hv : v ≠ 0) :
    0 < matQuad M v := by
  have hx_ne : v.ofLp ≠ 0 := fun h0 => hv (PiLp.ext fun i => congr_fun h0 i)
  have hpos := hM.dotProduct_mulVec_pos hx_ne
  rwa [dotProduct_mulVec_eq_matQuad M v] at hpos

end Helpers

theorem thm_6_1_ellipsoid_pointwise
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (φ a : ℝ) (hφ : 0 < φ) (ha : 0 < a)
    (B Bζ : Matrix (Fin n) (Fin n) ℝ)
    (hB_symm : B.IsSymm) (hBζ_symm : Bζ.IsSymm)
    (hfourier : SatisfiesPointwiseFourier φ a B Bζ)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hB_semi : ∀ v : Euc n, 0 ≤ ε * matQuad B v) :
    let m := B - Bζ
    (∀ δ : ℝ, 0 < δ →
      let Aδ := (ε • B + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      let Wδ := ellipsoidCovMatrix Aδ
      2 * Matrix.trace (Wδ * m) ≤
        φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (matOpNorm B + δ)) ∧
    symmLambdaMin m ≤ φ / 2 := by
  have _ := hφ
  have _ := hBζ_symm
  let m := B - Bζ
  have hε_sq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  -- Part 1: trace bound for every δ > 0
  have hpart1 : ∀ δ : ℝ, 0 < δ →
      let Aδ := (ε • B + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      let Wδ := ellipsoidCovMatrix Aδ
      2 * Matrix.trace (Wδ * m) ≤
        φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (matOpNorm B + δ) := by
    intro δ hδ
    let E : Matrix (Fin n) (Fin n) ℝ := ε • B
    let Mδ : Matrix (Fin n) (Fin n) ℝ := E + δ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Aδ : Matrix (Fin n) (Fin n) ℝ := Mδ⁻¹
    let Wδ : Matrix (Fin n) (Fin n) ℝ := ellipsoidCovMatrix Aδ
    have hE_symm : E.IsSymm := hB_symm.smul ε
    have hMδ_symm : Mδ.IsSymm := hE_symm.add (Matrix.isSymm_one.smul δ)
    have hMδ_quad : ∀ v : Euc n, δ * ‖v‖ ^ 2 ≤ matQuad Mδ v := by
      intro v
      dsimp [Mδ, E]
      rw [matQuad_add, matQuad_smul_mat, matQuad_smul_mat, matQuad_one]
      linarith [hB_semi v]
    have hMδ_posDef : Mδ.PosDef :=
      posDef_of_isSymm_matQuad_pos hMδ_symm (fun v hv =>
        (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hMδ_quad v))
    have hAδ_posDef : Aδ.PosDef := hMδ_posDef.inv
    have hAδ_symm : Aδ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hAδ_posDef.isHermitian
    have hAδ_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad Aδ v :=
      fun _ hv => matQuad_pos_of_posDef hAδ_posDef hv
    have hMδ_det : IsUnit Mδ.det := (Matrix.isUnit_iff_isUnit_det Mδ).mp hMδ_posDef.isUnit
    have hMA : Mδ * Aδ = 1 := Matrix.mul_nonsing_inv Mδ hMδ_det
    -- Apply master polar-cutoff inequality to Aδ
    have hvar := fourier_sphere_ineq_of_posDef hn φ a B Bζ hfourier Aδ hAδ_symm hAδ_pos
    -- Pointwise gradient estimate on the unit sphere
    let K : ℝ := matOpNorm B
    have hK_nonneg : 0 ≤ K := matOpNorm_nonneg B
    have hE_norm : ∀ u : Euc n, ‖matMulEuc E u‖ ≤ K * ‖u‖ := by
      intro u
      dsimp [E]
      rw [matMulEuc_smul_mat, norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
      exact norm_matMulEuc_le_matOpNorm B u
    have hE_quad_le : ∀ u : Euc n, matQuad E u ≤ K * ‖u‖ ^ 2 := by
      intro u
      rw [matQuad_eq_inner]
      calc
        inner ℝ u (matMulEuc E u) ≤ ‖u‖ * ‖matMulEuc E u‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (K * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hE_norm u) (norm_nonneg u)
        _ = K * ‖u‖ ^ 2 := by ring
    have hE_sq_le_quad : ∀ u : Euc n, ‖matMulEuc E u‖ ^ 2 ≤ K * matQuad E u := by
      intro u
      rcases eq_or_lt_of_le hK_nonneg with hK0 | hKpos
      · have h0 : ‖matMulEuc E u‖ ≤ 0 := by
          have := hE_norm u
          rw [← hK0, zero_mul] at this
          exact this
        have hzero : ‖matMulEuc E u‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hzero, ← hK0]
        norm_num
      · have hsemi : 0 ≤ matQuad E (K • u - matMulEuc E u) := by
          dsimp [E]
          rw [matQuad_smul_mat]
          exact hB_semi _
        have hexp :
            matQuad E (K • u - matMulEuc E u) =
              K ^ 2 * matQuad E u - 2 * K * ‖matMulEuc E u‖ ^ 2 +
                matQuad E (matMulEuc E u) := by
          rw [matQuad_eq_inner, matMulEuc_sub, matMulEuc_smul, inner_sub_left,
            inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_right,
            inner_matMulEuc_symm hE_symm u (matMulEuc E u),
            real_inner_self_eq_norm_sq, ← matQuad_eq_inner, ← matQuad_eq_inner]
          ring
        have hEE : matQuad E (matMulEuc E u) ≤ K * ‖matMulEuc E u‖ ^ 2 :=
          hE_quad_le (matMulEuc E u)
        rw [hexp] at hsemi
        have hprod : 0 ≤ K * (K * matQuad E u - ‖matMulEuc E u‖ ^ 2) := by linarith
        have hsub_nn : 0 ≤ K * matQuad E u - ‖matMulEuc E u‖ ^ 2 :=
          nonneg_of_mul_nonneg_right hprod hKpos
        linarith
    have hgrad_bound : ∀ θ : Metric.sphere (0 : Euc n) 1,
        ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight Aδ θ.1))‖ ^ 2 ≤
          (((n : ℝ) - 2) ^ 2 / 4) * δ * (K + δ) * (ellipsoidWeight Aδ θ.1) ^ 2 := by
      intro θ
      have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      let w : Euc n := matMulEuc Aδ θ.1
      have hMw : matMulEuc Mδ w = θ.1 := by
        dsimp [w]
        rw [← matMulEuc_mul, hMA, matMulEuc_one]
      have hq_eq : matQuad Aδ θ.1 = matQuad E w + δ * ‖w‖ ^ 2 := by
        calc
          matQuad Aδ θ.1 = inner ℝ θ.1 w := matQuad_eq_inner Aδ θ.1
          _ = inner ℝ (matMulEuc Mδ w) w := by rw [hMw]
          _ = inner ℝ w (matMulEuc Mδ w) := real_inner_comm _ _
          _ = matQuad Mδ w := (matQuad_eq_inner Mδ w).symm
          _ = matQuad E w + δ * ‖w‖ ^ 2 := by
            dsimp [Mδ]
            rw [matQuad_add E (δ • 1) w, matQuad_smul_mat δ 1 w, matQuad_one w]
      have hE_nonneg : 0 ≤ matQuad E w := by
        dsimp [E]
        rw [matQuad_smul_mat]
        exact hB_semi w
      have hbound1 : δ * ‖w‖ ^ 2 ≤ matQuad Aδ θ.1 := by linarith
      have hbound2 : 1 ≤ (K + δ) * matQuad Aδ θ.1 := by
        have h1 : 1 = ‖matMulEuc E w + δ • w‖ ^ 2 := by
          have hm : matMulEuc E w + δ • w = θ.1 := by
            calc
              matMulEuc E w + δ • w = matMulEuc (E + δ • 1) w := by
                rw [matMulEuc_add_mat E (δ • 1) w, matMulEuc_smul_mat δ 1 w, matMulEuc_one w]
              _ = θ.1 := hMw
          rw [hm, hθ, one_pow]
        have h2 :
            ‖matMulEuc E w + δ • w‖ ^ 2 =
              ‖matMulEuc E w‖ ^ 2 + 2 * δ * matQuad E w + δ ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w (matMulEuc E w),
            ← matQuad_eq_inner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have hs1 := hE_sq_le_quad w
        have hs2 : δ * matQuad E w ≤ δ * (K * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hE_quad_le w) hδ.le
        calc
          (1 : ℝ) = ‖matMulEuc E w + δ • w‖ ^ 2 := h1
          _ = ‖matMulEuc E w‖ ^ 2 + δ * matQuad E w + δ * matQuad E w + δ ^ 2 * ‖w‖ ^ 2 := by
            rw [h2]
            ring
          _ ≤ K * matQuad E w + δ * (K * ‖w‖ ^ 2) + δ * matQuad E w + δ ^ 2 * ‖w‖ ^ 2 := by
            linarith [hs1, hs2]
          _ = (K + δ) * (matQuad E w + δ * ‖w‖ ^ 2) := by ring
          _ = (K + δ) * matQuad Aδ θ.1 := by rw [hq_eq]
      -- Relate B * Aδ to 1 - δ Aδ
      have hBA_vec : matMulEuc B w = ε • θ.1 - (ε * δ) • w := by
        have hE_eq : E = Mδ - δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          dsimp [Mδ]
          abel
        calc
          matMulEuc B w = matMulEuc ((ε * ε) • B) w := by rw [hε_sq, one_smul]
          _ = ε • matMulEuc E w := by
            dsimp [E]
            rw [← smul_smul, matMulEuc_smul_mat]
          _ = ε • matMulEuc (Mδ - δ • 1) w := by rw [hE_eq]
          _ = ε • (matMulEuc Mδ w - δ • w) := by
            rw [matMulEuc_sub_mat, matMulEuc_smul_mat, matMulEuc_one]
          _ = ε • θ.1 - (ε * δ) • w := by
            rw [hMw, smul_sub, smul_smul]
      let c : ℝ := -(((n : ℝ) - 2) / 2) * (matQuad Aδ θ.1) ^ (-(((n : ℝ) + 2) / 4))
      have hproj_id :
          projVec θ.1 (matMulEuc B (gradEllipsoidWeight Aδ θ.1)) =
            (-(c * ε * δ)) • projVec θ.1 w := by
        change projVec θ.1 (matMulEuc B (c • w)) = _
        rw [matMulEuc_smul, projVec_smul, hBA_vec, projVec_sub, projVec_smul,
          projVec_self hθ, smul_zero, zero_sub, projVec_smul, smul_neg, smul_smul, ← neg_smul]
        congr 1
        ring
      have hq_pos : 0 < matQuad Aδ θ.1 := hAδ_pos θ.1 (sphere_val_ne_zero θ)
      have hc_sq :
          c ^ 2 = (((n : ℝ) - 2) ^ 2 / 4) * (matQuad Aδ θ.1) ^ (-(((n : ℝ) + 2) / 2)) := by
        dsimp [c]
        rw [mul_pow, ← Real.rpow_natCast ((matQuad Aδ θ.1) ^ _) 2,
          ← Real.rpow_mul hq_pos.le, Nat.cast_ofNat]
        congr 1
        · ring
        · congr 1
          ring
      have hq_inv_le : (matQuad Aδ θ.1)⁻¹ ≤ K + δ := by
        have htmp := mul_le_mul_of_nonneg_right hbound2 (inv_nonneg.mpr hq_pos.le)
        rwa [one_mul, mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one] at htmp
      have hq_rpow_eq :
          (matQuad Aδ θ.1) ^ (-(((n : ℝ) + 2) / 2)) * matQuad Aδ θ.1 =
            (ellipsoidWeight Aδ θ.1) ^ 2 * (matQuad Aδ θ.1)⁻¹ := by
        rw [← Real.rpow_add_one hq_pos.ne',
          show -(((n : ℝ) + 2) / 2) + 1 = -(((n : ℝ) - 2) / 2) - 1 by ring,
          Real.rpow_sub_one hq_pos.ne', div_eq_mul_inv]
        congr 1
        unfold ellipsoidWeight
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le, Nat.cast_ofNat]
        congr 1
        ring
      rw [hproj_id, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc
        (-(c * ε * δ)) ^ 2 * ‖projVec θ.1 w‖ ^ 2 =
            c ^ 2 * (ε * ε) * δ * (δ * ‖projVec θ.1 w‖ ^ 2) := by ring
        _ = c ^ 2 * δ * (δ * ‖projVec θ.1 w‖ ^ 2) := by rw [hε_sq, mul_one]
        _ ≤ c ^ 2 * δ * (δ * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_projVec_sq_le hθ w) hδ.le)
            (mul_nonneg (sq_nonneg c) hδ.le)
        _ ≤ c ^ 2 * δ * matQuad Aδ θ.1 :=
          mul_le_mul_of_nonneg_left hbound1 (mul_nonneg (sq_nonneg c) hδ.le)
        _ = (((n : ℝ) - 2) ^ 2 / 4) * δ *
              ((matQuad Aδ θ.1) ^ (-(((n : ℝ) + 2) / 2)) * matQuad Aδ θ.1) := by
          rw [hc_sq]
          ring
        _ = (((n : ℝ) - 2) ^ 2 / 4) * δ * (matQuad Aδ θ.1)⁻¹ *
              (ellipsoidWeight Aδ θ.1) ^ 2 := by
          rw [hq_rpow_eq]
          ring
        _ ≤ (((n : ℝ) - 2) ^ 2 / 4) * δ * (K + δ) * (ellipsoidWeight Aδ θ.1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_inv_le (by positivity))
            (sq_nonneg _)
    -- Integrate pointwise gradient bound over the sphere
    let Z : ℝ :=
      ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)
    have hZ_pos : 0 < Z := ellipsoidZ_pos hAδ_pos
    have hH2_cont := ellipsoidWeight_sq_cont hAδ_pos
    have hH2_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) := sphere_integrable hH2_cont
    have hmH2_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) :=
      sphere_integrable
        (((contDiff_matQuad m).continuous.comp continuous_subtype_val).mul hH2_cont)
    have hlhs_int :
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight Aδ θ.1))‖ ^ 2 +
            a * (φ - 2 * matQuad m θ.1) * (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) := by
      have hq_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => matQuad Aδ θ.1) :=
        (contDiff_matQuad Aδ).continuous.comp continuous_subtype_val
      have hgH_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
          gradEllipsoidWeight Aδ θ.1) :=
        (continuous_const.mul (hq_c.rpow continuous_const
          (fun θ => Or.inl (hAδ_pos θ.1 (sphere_val_ne_zero θ)).ne'))).smul
          ((matMulCLM Aδ).continuous.comp continuous_subtype_val)
      have hBg_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
          matMulEuc B (gradEllipsoidWeight Aδ θ.1)) :=
        (matMulCLM B).continuous.comp hgH_c
      have hinn_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
          inner ℝ (matMulEuc B (gradEllipsoidWeight Aδ θ.1)) θ.1) :=
        Continuous.inner (𝕜 := ℝ) hBg_c continuous_subtype_val
      have hu_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
          projVec θ.1 (matMulEuc B (gradEllipsoidWeight Aδ θ.1))) :=
        hBg_c.sub (hinn_c.smul continuous_subtype_val)
      exact sphere_integrable ((hu_c.norm.pow 2).add
        ((continuous_const.mul (continuous_const.sub
          (continuous_const.mul ((contDiff_matQuad m).continuous.comp continuous_subtype_val)))).mul
          hH2_cont))
    let Cδ : ℝ := (((n : ℝ) - 2) ^ 2 / 4) * δ * (K + δ)
    have hrhs_int :
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          (Cδ + a * φ) * (ellipsoidWeight Aδ θ.1) ^ 2 -
            (2 * a) * (matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2)) (sphereMeas n) :=
      (hH2_int.const_mul (Cδ + a * φ)).sub' (hmH2_int.const_mul (2 * a))
    have hmono :
        0 ≤ ∫ θ : Metric.sphere (0 : Euc n) 1,
          ((Cδ + a * φ) * (ellipsoidWeight Aδ θ.1) ^ 2 -
            (2 * a) * (matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2)) ∂(sphereMeas n) := by
      refine hvar.trans (integral_mono hlhs_int hrhs_int fun θ => ?_)
      have hgb := hgrad_bound θ
      dsimp [Cδ]
      linarith
    rw [integral_sub (hH2_int.const_mul (Cδ + a * φ)) (hmH2_int.const_mul (2 * a)),
      integral_const_mul, integral_const_mul] at hmono
    change 0 ≤ (Cδ + a * φ) * Z - (2 * a) *
      (∫ θ : Metric.sphere (0 : Euc n) 1,
        matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) at hmono
    have htr := trace_ellipsoidCovMatrix_mul hAδ_pos m
    change Matrix.trace (Wδ * m) =
      (∫ θ : Metric.sphere (0 : Euc n) 1,
        matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) / Z at htr
    have hint_eq :
        (∫ θ : Metric.sphere (0 : Euc n) 1,
          matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) =
          Matrix.trace (Wδ * m) * Z := by
      rw [htr, div_mul_cancel₀ _ hZ_pos.ne']
    rw [hint_eq] at hmono
    have haZ_pos : 0 < a * Z := mul_pos ha hZ_pos
    have hdiv :
        (2 * Matrix.trace (Wδ * m) -
          (φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (K + δ))) * (a * Z) ≤ 0 := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hexp :
          (2 * Matrix.trace (Wδ * m) -
              (φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (K + δ))) * (a * Z) =
            (2 * a) * (Matrix.trace (Wδ * m) * Z) - (Cδ + a * φ) * Z := by
        dsimp [Cδ]
        calc
          (2 * Matrix.trace (Wδ * m) -
              (φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (K + δ))) * (a * Z) =
            (2 * a) * (Matrix.trace (Wδ * m) * Z) -
              ((((n : ℝ) - 2) ^ 2 * ((4 * a)⁻¹ * a)) * δ * (K + δ) + a * φ) * Z := by
            rw [div_eq_mul_inv]
            ring
          _ = (2 * a) * (Matrix.trace (Wδ * m) * Z) -
              ((((n : ℝ) - 2) ^ 2 / 4) * δ * (K + δ) + a * φ) * Z := by
            have h4a : (4 * a)⁻¹ * a = (4 : ℝ)⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
            rw [h4a, ← div_eq_mul_inv]
      linarith
    have hsub_le :
        2 * Matrix.trace (Wδ * m) -
          (φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (K + δ)) ≤ 0 := by
      by_contra! hpos
      have := mul_pos hpos haZ_pos
      linarith
    exact sub_nonpos.mp hsub_le
  -- Part 2: symmLambdaMin m ≤ φ / 2 by letting δ → 0⁺
  refine ⟨hpart1, ?_⟩
  have hlmin_for_δ : ∀ δ : ℝ, 0 < δ →
      2 * symmLambdaMin m ≤
        φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (matOpNorm B + δ) := by
    intro δ hδ
    let Mδ : Matrix (Fin n) (Fin n) ℝ := ε • B + δ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Aδ : Matrix (Fin n) (Fin n) ℝ := Mδ⁻¹
    have hMδ_symm : Mδ.IsSymm := (hB_symm.smul ε).add (Matrix.isSymm_one.smul δ)
    have hMδ_posDef : Mδ.PosDef := by
      refine posDef_of_isSymm_matQuad_pos hMδ_symm (fun v hv => ?_)
      dsimp [Mδ]
      rw [matQuad_add, matQuad_smul_mat, matQuad_smul_mat, matQuad_one]
      have hv_pos : 0 < δ * ‖v‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hv))
      linarith [hB_semi v]
    have hAδ_posDef : Aδ.PosDef := hMδ_posDef.inv
    have hAδ_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad Aδ v :=
      fun _ hv => matQuad_pos_of_posDef hAδ_posDef hv
    have hZ_pos :
        0 < ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n) :=
      ellipsoidZ_pos hAδ_pos
    have hH2_cont := ellipsoidWeight_sq_cont hAδ_pos
    have hH2_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) := sphere_integrable hH2_cont
    have hmH2_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) :=
      sphere_integrable
        (((contDiff_matQuad m).continuous.comp continuous_subtype_val).mul hH2_cont)
    have hle_int :
        symmLambdaMin m *
            (∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) ≤
          ∫ θ : Metric.sphere (0 : Euc n) 1,
            matQuad m θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n) := by
      rw [← integral_const_mul]
      refine integral_mono (hH2_int.const_mul _) hmH2_int (fun θ => ?_)
      exact mul_le_mul_of_nonneg_right
        (symmLambdaMin_le m (mem_sphere_zero_iff_norm.mp θ.2))
        (sq_nonneg _)
    have hle_tr : symmLambdaMin m ≤ Matrix.trace (ellipsoidCovMatrix Aδ * m) := by
      rw [trace_ellipsoidCovMatrix_mul hAδ_pos m, le_div_iff₀ hZ_pos]
      exact hle_int
    exact (mul_le_mul_of_nonneg_left hle_tr zero_le_two).trans (hpart1 δ hδ)
  have h2le : 2 * symmLambdaMin (B - Bζ) ≤ φ :=
    le_of_forall_pos_quad_bound (by positivity) (matOpNorm_nonneg B) hlmin_for_δ
  linarith

theorem thm_6_2_nonumbilic_pointwise
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (φ a : ℝ) (hφ : 0 < φ) (ha : 0 < a)
    (B Bζ : Matrix (Fin n) (Fin n) ℝ)
    (hB_symm : B.IsSymm) (hBζ_symm : Bζ.IsSymm)
    (htrB : Matrix.trace B = (n : ℝ) * φ - a)
    (htrBζ : Matrix.trace Bζ = -a)
    (hfourier : SatisfiesPointwiseFourier φ a B Bζ)
    (hB_pos : ∀ v : Euc n, 0 ≤ matQuad B v) :
    φ / 2 ≤ symmLambdaMax Bζ + a / (n : ℝ) := by
  have _ := htrBζ
  have h61 :=
    (thm_6_1_ellipsoid_pointwise hn φ a hφ ha B Bζ hB_symm hBζ_symm hfourier
      1 (Or.inl rfl) (fun v => by simpa using hB_pos v)).1
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  let b : OrthonormalBasis (Fin n) ℝ (Euc n) := hB_herm.eigenvectorBasis
  let ev : Fin n → ℝ := hB_herm.eigenvalues
  have hB_eig : ∀ i : Fin n, matMulEuc B (b i) = ev i • b i :=
    matMulEuc_eigenvectorBasis hB_herm
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := by
    intro i
    have hq := hB_pos (b i)
    rw [matQuad_eq_inner, hB_eig i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow, mul_one] at hq
    exact hq
  have htr_ev : ∑ i : Fin n, ev i = Matrix.trace B :=
    hB_herm.trace_eq_sum_eigenvalues.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  -- Bound for every δ > 0
  have h_for_δ : ∀ δ : ℝ, 0 < δ →
      2 * (φ - a / (n : ℝ) - symmLambdaMax Bζ) ≤
        φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (matOpNorm B + δ) := by
    intro δ hδ
    let Mδ : Matrix (Fin n) (Fin n) ℝ := (1 : ℝ) • B + δ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Aδ : Matrix (Fin n) (Fin n) ℝ := Mδ⁻¹
    let Wδ : Matrix (Fin n) (Fin n) ℝ := ellipsoidCovMatrix Aδ
    have hMδ_symm : Mδ.IsSymm := (hB_symm.smul 1).add (Matrix.isSymm_one.smul δ)
    have hMδ_posDef : Mδ.PosDef := by
      refine posDef_of_isSymm_matQuad_pos hMδ_symm (fun v hv => ?_)
      dsimp [Mδ]
      rw [one_smul, matQuad_add, matQuad_smul_mat, matQuad_one]
      have hv_pos : 0 < δ * ‖v‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hv))
      linarith [hB_pos v]
    have hAδ_posDef : Aδ.PosDef := hMδ_posDef.inv
    have hAδ_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad Aδ v :=
      fun _ hv => matQuad_pos_of_posDef hAδ_posDef hv
    have hZ_pos :
        0 < ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n) :=
      ellipsoidZ_pos hAδ_pos
    have hH2_cont := ellipsoidWeight_sq_cont hAδ_pos
    have hH2_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) := sphere_integrable hH2_cont
    -- Upper bound on tr(Wδ * Bζ)
    have htr_Bζ_le : Matrix.trace (Wδ * Bζ) ≤ symmLambdaMax Bζ := by
      dsimp [Wδ]
      rw [trace_ellipsoidCovMatrix_mul hAδ_pos Bζ, div_le_iff₀ hZ_pos, ← integral_const_mul]
      have hm_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          matQuad Bζ θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2) (sphereMeas n) :=
        sphere_integrable
          (((contDiff_matQuad Bζ).continuous.comp continuous_subtype_val).mul hH2_cont)
      refine integral_mono hm_int (hH2_int.const_mul _) (fun θ => ?_)
      exact mul_le_mul_of_nonneg_right
        (le_symmLambdaMax Bζ (mem_sphere_zero_iff_norm.mp θ.2))
        (sq_nonneg _)
    -- Eigenaction of Aδ on b
    have hAM : Aδ * Mδ = 1 :=
      Matrix.nonsing_inv_mul Mδ ((Matrix.isUnit_iff_isUnit_det Mδ).mp hMδ_posDef.isUnit)
    have hAδ_eig : ∀ j : Fin n, matMulEuc Aδ (b j) = (ev j + δ)⁻¹ • b j := by
      intro j
      have hpos_j : 0 < ev j + δ := by linarith [hev_nonneg j]
      have hMbj : matMulEuc Mδ (b j) = (ev j + δ) • b j := by
        dsimp [Mδ]
        rw [one_smul, matMulEuc_add_mat, hB_eig j,
          matMulEuc_smul_mat, matMulEuc_one, ← add_smul]
      calc
        matMulEuc Aδ (b j) = (ev j + δ)⁻¹ • matMulEuc Aδ ((ev j + δ) • b j) := by
          rw [matMulEuc_smul, smul_smul, inv_mul_cancel₀ hpos_j.ne', one_smul]
        _ = (ev j + δ)⁻¹ • matMulEuc (Aδ * Mδ) (b j) := by
          rw [← hMbj, matMulEuc_mul]
        _ = (ev j + δ)⁻¹ • b j := by rw [hAM, matMulEuc_one]
    -- Chebyshev lower bound on tr(Wδ * B)
    let U : Euc n ≃ₗᵢ[ℝ] Euc n := b.repr.symm
    let Qdiag : Euc n → ℝ := fun v => ∑ k : Fin n, (ev k + δ)⁻¹ * (v k) ^ 2
    let gFn : Euc n → ℝ := fun v => ((Qdiag v) ^ (-(((n : ℝ) - 2) / 4))) ^ 2
    have hQdiag_eq : ∀ v : Euc n, matQuad Aδ (U v) = Qdiag v :=
      matQuad_repr_symm_of_diag b (fun k => (ev k + δ)⁻¹) hAδ_eig
    have hgFn_eq : ∀ v : Euc n, (ellipsoidWeight Aδ (U v)) ^ 2 = gFn v := by
      intro v
      dsimp [ellipsoidWeight, gFn]
      rw [hQdiag_eq]
    have hQdiag_pos : ∀ θ : Metric.sphere (0 : Euc n) 1, 0 < Qdiag θ.1 := by
      intro θ
      rw [← hQdiag_eq θ.1]
      exact hAδ_pos (U θ.1) (sphere_val_ne_zero (sphereHomeomorph U θ))
    have hgFn_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => gFn θ.1) := by
      have heq :
          (fun θ : Metric.sphere (0 : Euc n) 1 => gFn θ.1) =
            (fun θ => (ellipsoidWeight Aδ θ.1) ^ 2) ∘ sphereHomeomorph U := by
        ext θ
        exact (hgFn_eq θ.1).symm
      rw [heq]
      exact hH2_cont.comp (sphereHomeomorph U).continuous
    let w : Fin n → ℝ := fun i =>
      ∫ θ : Metric.sphere (0 : Euc n) 1, (θ.1 i) ^ 2 * gFn θ.1 ∂(sphereMeas n)
    have hw_int : ∀ i : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i) ^ 2 * gFn θ.1)
          (sphereMeas n) := by
      intro i
      exact sphere_integrable
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2).mul
          hgFn_cont)
    have hw_sum :
        ∑ i : Fin n, w i =
          ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n) := by
      dsimp [w]
      rw [← integral_finsetSum Finset.univ (fun i _ => hw_int i)]
      have h1 :
          (fun θ : Metric.sphere (0 : Euc n) 1 => ∑ i : Fin n, (θ.1 i) ^ 2 * gFn θ.1) =
            fun θ => (ellipsoidWeight Aδ ((sphereHomeomorph U θ).1)) ^ 2 := by
        ext θ
        rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq θ.1,
          mem_sphere_zero_iff_norm.mp θ.2, one_pow, one_mul,
          sphereHomeomorph_coe, hgFn_eq]
      rw [h1]
      exact integral_sphereHomeomorph U
        (fun θ : Metric.sphere (0 : Euc n) 1 => (ellipsoidWeight Aδ θ.1) ^ 2)
    have hnum_eq :
        ∫ θ : Metric.sphere (0 : Euc n) 1,
            matQuad B θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n) =
          ∑ i : Fin n, ev i * w i := by
      rw [← integral_sphereHomeomorph U
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
          matQuad B θ.1 * (ellipsoidWeight Aδ θ.1) ^ 2)]
      have hBU_quad : ∀ v : Euc n, matQuad B (U v) = ∑ i : Fin n, ev i * (v i) ^ 2 :=
        matQuad_repr_symm_of_diag b ev hB_eig
      have h1 :
          (fun θ : Metric.sphere (0 : Euc n) 1 =>
              matQuad B (sphereHomeomorph U θ).1 *
                (ellipsoidWeight Aδ (sphereHomeomorph U θ).1) ^ 2) =
            fun θ => ∑ i : Fin n, ev i * ((θ.1 i) ^ 2 * gFn θ.1) := by
        ext θ
        rw [sphereHomeomorph_coe, hBU_quad θ.1, hgFn_eq θ.1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, integral_finsetSum Finset.univ (fun i _ => (hw_int i).const_mul (ev i))]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul (ev i) _
    -- Prove Monovary ev w via coordinate swap
    have hanti_pow : ∀ {x y : ℝ}, 0 < x → x ≤ y →
        (y ^ (-(((n : ℝ) - 2) / 4))) ^ 2 ≤ (x ^ (-(((n : ℝ) - 2) / 4))) ^ 2 := by
      intro x y hx hxy
      let p : ℝ := ((n : ℝ) - 2) / 4
      have hp : 0 ≤ p := by
        dsimp [p]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
      have hle_p : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx.le hxy hp
      have hinv : (y ^ p)⁻¹ ≤ (x ^ p)⁻¹ := inv_anti₀ hxp hle_p
      have hy_pos : 0 < y := hx.trans_le hxy
      change (y ^ (-p)) ^ 2 ≤ (x ^ (-p)) ^ 2
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hx.le]
      have hnn : 0 ≤ (y ^ p)⁻¹ := inv_nonneg.mpr (Real.rpow_pos_of_pos hy_pos p).le
      nlinarith
    have hw_mono : ∀ i j : Fin n, ev j ≤ ev i → w j ≤ w i := by
      intro i j hev_ji
      by_cases hij : i = j
      · subst hij; exact le_rfl
      · let Sij : Euc n ≃ₗᵢ[ℝ] Euc n :=
          LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
        have hSij_apply : ∀ (v : Euc n) (k : Fin n), Sij v k = v (Equiv.swap i j k) := by
          intro v k
          change v ((Equiv.swap i j).symm k) = v (Equiv.swap i j k)
          rw [Equiv.symm_swap]
        have hwi_swap :
            w i = ∫ θ : Metric.sphere (0 : Euc n) 1,
              (θ.1 j) ^ 2 * gFn (Sij θ.1) ∂(sphereMeas n) := by
          have hinv :=
            integral_sphereHomeomorph Sij
              (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i) ^ 2 * gFn θ.1)
          dsimp only [w]
          rw [← hinv]
          congr 1 with θ
          rw [sphereHomeomorph_coe, hSij_apply θ.1 i, Equiv.swap_apply_left]
        have hwj_swap :
            w j = ∫ θ : Metric.sphere (0 : Euc n) 1,
              (θ.1 i) ^ 2 * gFn (Sij θ.1) ∂(sphereMeas n) := by
          have hinv :=
            integral_sphereHomeomorph Sij
              (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 j) ^ 2 * gFn θ.1)
          dsimp only [w]
          rw [← hinv]
          congr 1 with θ
          rw [sphereHomeomorph_coe, hSij_apply θ.1 j, Equiv.swap_apply_right]
        have hgS_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => gFn (Sij θ.1)) := by
          have heq :
              (fun θ : Metric.sphere (0 : Euc n) 1 => gFn (Sij θ.1)) =
                (fun θ => gFn θ.1) ∘ sphereHomeomorph Sij := rfl
          rw [heq]
          exact hgFn_cont.comp (sphereHomeomorph Sij).continuous
        have hi_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 i) ^ 2) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
        have hj_c : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 j) ^ 2) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).pow 2)
        have hint_a : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
            (θ.1 i) ^ 2 * gFn θ.1) (sphereMeas n) := hw_int i
        have hint_b : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
            (θ.1 j) ^ 2 * gFn (Sij θ.1)) (sphereMeas n) :=
          sphere_integrable (hj_c.mul hgS_cont)
        have hint_c : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
            (θ.1 j) ^ 2 * gFn θ.1) (sphereMeas n) := hw_int j
        have hint_d : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
            (θ.1 i) ^ 2 * gFn (Sij θ.1)) (sphereMeas n) :=
          sphere_integrable (hi_c.mul hgS_cont)
        have hdiff_int :
            2 * (w i - w j) =
              ∫ θ : Metric.sphere (0 : Euc n) 1,
                ((θ.1 i) ^ 2 - (θ.1 j) ^ 2) * (gFn θ.1 - gFn (Sij θ.1)) ∂(sphereMeas n) := by
          have hlin : 2 * (w i - w j) = (w i + w i) - (w j + w j) := by ring
          rw [hlin]
          nth_rw 2 [hwi_swap]
          nth_rw 2 [hwj_swap]
          dsimp only [w]
          rw [← integral_add hint_a hint_b, ← integral_add hint_c hint_d,
            ← integral_sub (hint_a.fun_add hint_b) (hint_c.fun_add hint_d)]
          congr 1 with θ
          ring
        have hnn_int :
            0 ≤ ∫ θ : Metric.sphere (0 : Euc n) 1,
              ((θ.1 i) ^ 2 - (θ.1 j) ^ 2) * (gFn θ.1 - gFn (Sij θ.1)) ∂(sphereMeas n) := by
          refine integral_nonneg (fun θ => ?_)
          let v := θ.1
          have hQdiff :
              Qdiag (Sij v) - Qdiag v =
                ((ev j + δ)⁻¹ - (ev i + δ)⁻¹) * ((v i) ^ 2 - (v j) ^ 2) := by
            dsimp [Qdiag]
            rw [← Finset.sum_sub_distrib]
            let d : Fin n → ℝ := fun k =>
              (ev k + δ)⁻¹ * (Sij v k) ^ 2 - (ev k + δ)⁻¹ * (v k) ^ 2
            change (∑ k : Fin n, d k) = _
            rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
            · rw [Finset.sum_pair hij]
              dsimp [d]
              rw [hSij_apply v i, hSij_apply v j,
                Equiv.swap_apply_left, Equiv.swap_apply_right]
              ring
            · intro k _ hk
              rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              dsimp [d]
              rw [hSij_apply v k, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
          have hci_pos : 0 < ev j + δ := by linarith [hev_nonneg j]
          have hcinv_le : (ev i + δ)⁻¹ ≤ (ev j + δ)⁻¹ :=
            inv_anti₀ hci_pos (by linarith)
          have hQv_pos : 0 < Qdiag v := hQdiag_pos θ
          have hQSv_pos : 0 < Qdiag (Sij v) := hQdiag_pos (sphereHomeomorph Sij θ)
          rcases le_total ((v j) ^ 2) ((v i) ^ 2) with hv_ge | hv_le
          · have hQ_le : Qdiag v ≤ Qdiag (Sij v) := by
              have : 0 ≤ ((ev j + δ)⁻¹ - (ev i + δ)⁻¹) * ((v i) ^ 2 - (v j) ^ 2) :=
                mul_nonneg (sub_nonneg.mpr hcinv_le) (sub_nonneg.mpr hv_ge)
              linarith
            have hg_le : gFn (Sij v) ≤ gFn v := hanti_pow hQv_pos hQ_le
            exact mul_nonneg (sub_nonneg.mpr hv_ge) (sub_nonneg.mpr hg_le)
          · have hQ_ge : Qdiag (Sij v) ≤ Qdiag v := by
              have : ((ev j + δ)⁻¹ - (ev i + δ)⁻¹) * ((v i) ^ 2 - (v j) ^ 2) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcinv_le) (sub_nonpos.mpr hv_le)
              linarith
            have hg_ge : gFn v ≤ gFn (Sij v) := hanti_pow hQSv_pos hQ_ge
            exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr hv_le) (sub_nonpos.mpr hg_ge)
        linarith
    have hmonovary : Monovary ev w := by
      intro i j hwij
      by_contra! hev_gt
      have := hw_mono i j hev_gt.le
      linarith
    have hcheb := hmonovary.sum_mul_sum_le_card_mul_sum
    rw [Fintype.card_fin, htr_ev, hw_sum, ← hnum_eq] at hcheb
    have htr_B_ge : φ - a / (n : ℝ) ≤ Matrix.trace (Wδ * B) := by
      dsimp [Wδ]
      rw [trace_ellipsoidCovMatrix_mul hAδ_pos B, le_div_iff₀ hZ_pos]
      have hdiv :
          (φ - a / (n : ℝ)) *
              (∫ θ : Metric.sphere (0 : Euc n) 1,
                (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) =
            (Matrix.trace B *
              (∫ θ : Metric.sphere (0 : Euc n) 1,
                (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n))) / (n : ℝ) := by
        rw [htrB]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        calc
          (φ - a / (n : ℝ)) *
              (∫ θ : Metric.sphere (0 : Euc n) 1,
                (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) =
            (((n : ℝ) * (n : ℝ)⁻¹) * φ - a / (n : ℝ)) *
              (∫ θ : Metric.sphere (0 : Euc n) 1,
                (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n)) := by
            rw [mul_inv_cancel₀ hn_ne, one_mul]
          _ = (((n : ℝ) * φ - a) *
              (∫ θ : Metric.sphere (0 : Euc n) 1,
                (ellipsoidWeight Aδ θ.1) ^ 2 ∂(sphereMeas n))) / (n : ℝ) := by
            simp only [div_eq_mul_inv]
            ring
      rw [hdiv, div_le_iff₀ hn_pos]
      linarith
    have htr_sub :
        Matrix.trace (Wδ * (B - Bζ)) = Matrix.trace (Wδ * B) - Matrix.trace (Wδ * Bζ) := by
      rw [mul_sub, Matrix.trace_sub]
    have hbound := h61 δ hδ
    change 2 * Matrix.trace (Wδ * (B - Bζ)) ≤
      φ + (((n : ℝ) - 2) ^ 2 / (4 * a)) * δ * (matOpNorm B + δ) at hbound
    rw [htr_sub] at hbound
    linarith
  have hlim : 2 * (φ - a / (n : ℝ) - symmLambdaMax Bζ) ≤ φ :=
    le_of_forall_pos_quad_bound (by positivity) (matOpNorm_nonneg B) h_for_δ
  linarith

theorem cor_6_3_part_b_pointwise
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hn5 : n ≤ 5)
    (φ a : ℝ) (hφ : 0 < φ) (ha : 0 < a)
    (B Bζ : Matrix (Fin n) (Fin n) ℝ)
    (hB_symm : B.IsSymm) (hBζ_symm : Bζ.IsSymm)
    (htrB : Matrix.trace B = (n : ℝ) * φ - a)
    (htrBζ : Matrix.trace Bζ = -a)
    (hfourier : SatisfiesPointwiseFourier φ a B Bζ)
    (hB_pos : ∀ v : Euc n, 0 ≤ matQuad B v) :
    ¬ (∀ v : Euc n, matQuad Bζ v ≤ 0) := by
  intro hBζ_neg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  -- Step 1: n * φ ≤ 2 * a and a ≤ n * φ
  have hlmax_le : symmLambdaMax Bζ ≤ 0 :=
    symmLambdaMax_le Bζ (fun v _ => hBζ_neg v)
  have h62 :=
    thm_6_2_nonumbilic_pointwise hn φ a hφ ha B Bζ hB_symm hBζ_symm htrB htrBζ hfourier hB_pos
  have ha_ge : (n : ℝ) * φ ≤ 2 * a := by
    have h1 : φ / 2 ≤ a / (n : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h2
    linarith
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  let b : OrthonormalBasis (Fin n) ℝ (Euc n) := hB_herm.eigenvectorBasis
  let ev : Fin n → ℝ := hB_herm.eigenvalues
  have hB_eig : ∀ i : Fin n, matMulEuc B (b i) = ev i • b i :=
    matMulEuc_eigenvectorBasis hB_herm
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := by
    intro i
    have hq := hB_pos (b i)
    rw [matQuad_eq_inner, hB_eig i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow, mul_one] at hq
    exact hq
  have htr_ev : ∑ i : Fin n, ev i = Matrix.trace B :=
    hB_herm.trace_eq_sum_eigenvalues.symm
  have htrB_nonneg : 0 ≤ Matrix.trace B := by
    rw [← htr_ev]
    exact Finset.sum_nonneg (fun i _ => hev_nonneg i)
  have ha_le : a ≤ (n : ℝ) * φ := by linarith
  -- Step 2: Radial Hardy inequality via A = 1 in fourier_sphere_ineq_of_posDef
  have hone_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad (1 : Matrix (Fin n) (Fin n) ℝ) v := by
    intro v hv
    rw [matQuad_one]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hrad :=
    fourier_sphere_ineq_of_posDef hn φ a B Bζ hfourier
      (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isSymm_one hone_pos
  have hrad_simp :
      (fun θ : Metric.sphere (0 : Euc n) 1 =>
          ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1))‖ ^ 2 +
            a * (φ - 2 * matQuad (B - Bζ) θ.1) *
              (ellipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1) ^ 2) =
        fun θ =>
          (((n : ℝ) - 2) ^ 2 / 4) * (‖matMulEuc B θ.1‖ ^ 2 - (matQuad B θ.1) ^ 2) +
            a * (φ - 2 * matQuad (B - Bζ) θ.1) := by
    ext θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hH1 : ellipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1 = 1 := by
      unfold ellipsoidWeight
      rw [matQuad_one, hθ, one_pow, Real.one_rpow]
    have hgH1 :
        gradEllipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1 =
          (-(((n : ℝ) - 2) / 2)) • θ.1 := by
      unfold gradEllipsoidWeight
      rw [matQuad_one, hθ, one_pow, Real.one_rpow, mul_one, matMulEuc_one]
    have hinner_B : inner ℝ (matMulEuc B θ.1) θ.1 = matQuad B θ.1 := by
      rw [real_inner_comm, ← matQuad_eq_inner]
    rw [hH1, hgH1, matMulEuc_smul, projVec_smul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, norm_projVec_sq hθ, hinner_B]
    ring
  rw [hrad_simp] at hrad
  -- Step 3: Evaluate spherical averages
  let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
  have hS_pos : 0 < S :=
    integral_pos_of_integrable_nonneg_nonzero (x := unitSpherePt n)
      continuous_const (sphere_integrable continuous_const)
      (fun _ => zero_le_one) one_ne_zero
  have hpot_int_eq :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          a * (φ - 2 * matQuad (B - Bζ) θ.1) ∂(sphereMeas n) =
        -(a * φ * S) := by
    have hm_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matQuad (B - Bζ) θ.1) (sphereMeas n) :=
      sphere_integrable ((contDiff_matQuad (B - Bζ)).continuous.comp continuous_subtype_val)
    have h1_int : Integrable (fun _ : Metric.sphere (0 : Euc n) 1 => φ) (sphereMeas n) :=
      sphere_integrable continuous_const
    rw [integral_const_mul, integral_sub h1_int (hm_int.const_mul 2),
      show (∫ _ : Metric.sphere (0 : Euc n) 1, φ ∂(sphereMeas n)) = φ * S by
        have hφ_eq : (fun _ : Metric.sphere (0 : Euc n) 1 => φ) = fun _ => φ * (1 : ℝ) := by
          ext _; ring
        rw [hφ_eq, integral_const_mul],
      integral_const_mul, sphere_integral_matQuad (B - Bζ),
      Matrix.trace_sub, htrB, htrBζ]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    calc
      a * (φ * S - 2 * (S / (n : ℝ) * ((n : ℝ) * φ - a - -a))) =
          a * (φ * S - 2 * ((S * ((n : ℝ)⁻¹ * (n : ℝ))) * φ)) := by
        rw [div_eq_mul_inv]
        ring
      _ = -(a * φ * S) := by
        rw [inv_mul_cancel₀ hn_ne]
        ring
  -- Evaluate ∫ (‖B θ‖² - (matQuad B θ)²) ∂σ in eigenbasis of B
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := b.repr.symm
  have hBnorm_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1, ‖matMulEuc B θ.1‖ ^ 2 ∂(sphereMeas n) =
        (S / (n : ℝ)) * ∑ i : Fin n, (ev i) ^ 2 := by
    rw [← integral_sphereHomeomorph U
      (fun θ : Metric.sphere (0 : Euc n) 1 => ‖matMulEuc B θ.1‖ ^ 2)]
    have h1 :
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
            ‖matMulEuc B (sphereHomeomorph U θ).1‖ ^ 2) =
          fun θ => ∑ i : Fin n, (ev i) ^ 2 * (θ.1 i) ^ 2 := by
      ext θ
      exact norm_matMulEuc_repr_symm_sq_of_diag b ev
        (matMulEuc_eigenvectorBasis hB_herm) θ.1
    have hint_i : ∀ i : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => (ev i) ^ 2 * (θ.1 i) ^ 2)
          (sphereMeas n) :=
      fun i => sphere_integrable (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2))
    rw [h1, integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    simp_rw [integral_const_mul, sphere_moment_sq]
    rw [← Finset.sum_mul, mul_comm]
  have ⟨hmom4, hmom22⟩ := sphere_fourth_moments hn
  let J : ℝ := S / ((n : ℝ) * ((n : ℝ) + 2))
  have hBquad_sq_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1, (matQuad B θ.1) ^ 2 ∂(sphereMeas n) =
        2 * J * (∑ i : Fin n, (ev i) ^ 2) + J * (∑ i : Fin n, ev i) ^ 2 := by
    rw [← integral_sphereHomeomorph U
      (fun θ : Metric.sphere (0 : Euc n) 1 => (matQuad B θ.1) ^ 2)]
    have hBU_quad : ∀ v : Euc n, matQuad B (U v) = ∑ i : Fin n, ev i * (v i) ^ 2 :=
      matQuad_repr_symm_of_diag b ev hB_eig
    have h1 :
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
            (matQuad B (sphereHomeomorph U θ).1) ^ 2) =
          fun θ => ∑ i : Fin n, ∑ j : Fin n,
            (ev i * ev j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2) := by
      ext θ
      rw [sphereHomeomorph_coe, hBU_quad θ.1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          (ev i * ev j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2)) (sphereMeas n) := by
      intro i j
      have hci : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
      have hcj : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
      exact sphere_integrable (continuous_const.mul ((hci.pow 2).mul (hcj.pow 2)))
    rw [h1,
      integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
    have hrow : ∀ i : Fin n,
        (∫ θ : Metric.sphere (0 : Euc n) 1,
            (∑ j : Fin n, (ev i * ev j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2)) ∂(sphereMeas n)) =
          2 * J * (ev i) ^ 2 + J * ev i * ∑ j : Fin n, ev j := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ => hint_ij i j)]
      have hterm : ∀ j : Fin n,
          (∫ θ : Metric.sphere (0 : Euc n) 1,
              (ev i * ev j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2) ∂(sphereMeas n)) =
            (if j = i then 2 * J * (ev i) ^ 2 else 0) + J * ev i * ev j := by
        intro j
        rw [integral_const_mul]
        by_cases hji : j = i
        · subst hji
          have h4 :
              (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 j) ^ 2 * (θ.1 j) ^ 2) =
                fun θ => (θ.1 j) ^ 4 := by
            ext θ; ring
          rw [if_pos rfl, h4, hmom4 j]
          change (ev j * ev j) * (3 * J) = 2 * J * (ev j) ^ 2 + J * ev j * ev j
          ring
        · rw [if_neg hji, zero_add, hmom22 i j (Ne.symm hji)]
          change (ev i * ev j) * J = J * ev i * ev j
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq (∑ i : Fin n, ev i)]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Combine spherical integrals in hrad
  have hBn_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      ‖matMulEuc B θ.1‖ ^ 2) (sphereMeas n) :=
    sphere_integrable ((((matMulCLM B).continuous.comp continuous_subtype_val).norm).pow 2)
  have hBq_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      (matQuad B θ.1) ^ 2) (sphereMeas n) :=
    sphere_integrable (((contDiff_matQuad B).continuous.comp continuous_subtype_val).pow 2)
  have hpot_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      a * (φ - 2 * matQuad (B - Bζ) θ.1)) (sphereMeas n) :=
    sphere_integrable (continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((contDiff_matQuad (B - Bζ)).continuous.comp continuous_subtype_val))))
  rw [integral_add ((hBn_int.sub' hBq_int).const_mul (((n : ℝ) - 2) ^ 2 / 4)) hpot_int,
    integral_const_mul, integral_sub hBn_int hBq_int,
    hBnorm_int, hBquad_sq_int, hpot_int_eq] at hrad
  -- Step 4: Bound ∑ ev_i² ≤ (∑ ev_i)² and deduce polynomial contradiction for 2 ≤ n ≤ 5
  have hsum_sq_le : ∑ i : Fin n, (ev i) ^ 2 ≤ (∑ i : Fin n, ev i) ^ 2 := by
    have hdiff :
        (∑ i : Fin n, ev i) ^ 2 - ∑ i : Fin n, (ev i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else ev i * ev j := by
      have hdiag : ∀ i : Fin n, (ev i) ^ 2 = ∑ j : Fin n, if j = i then ev i * ev j else 0 := by
        intro i
        simp [sq]
      rw [sq (∑ i : Fin n, ev i), Finset.sum_mul]
      simp_rw [Finset.mul_sum, hdiag]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else ev i * ev j := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hev_nonneg i) (hev_nonneg j)
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hcoeff : S / (n : ℝ) - 2 * J = S / ((n : ℝ) + 2) := by
    dsimp [J]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := hn2_pos.ne'
    rw [eq_div_iff hn2_ne]
    calc
      (S / (n : ℝ) - 2 * (S / ((n : ℝ) * ((n : ℝ) + 2)))) * ((n : ℝ) + 2) =
        S * ((n : ℝ)⁻¹ * (n : ℝ)) +
          (S * (n : ℝ)⁻¹ * 2 - 2 * S * (n : ℝ)⁻¹ * (((n : ℝ) + 2)⁻¹ * ((n : ℝ) + 2))) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = S := by
        rw [inv_mul_cancel₀ hn_ne, inv_mul_cancel₀ hn2_ne]
        ring
  have hdiff_eval :
      (S / (n : ℝ)) * (∑ i : Fin n, (ev i) ^ 2) -
          (2 * J * (∑ i : Fin n, (ev i) ^ 2) + J * (∑ i : Fin n, ev i) ^ 2) =
        (S / ((n : ℝ) + 2)) * (∑ i : Fin n, (ev i) ^ 2) - J * (Matrix.trace B) ^ 2 := by
    rw [htr_ev, ← hcoeff]
    ring
  rw [hdiff_eval] at hrad
  have hSn2_pos : 0 < S / ((n : ℝ) + 2) := div_pos hS_pos hn2_pos
  have htraceless_le :
      (S / ((n : ℝ) + 2)) * (∑ i : Fin n, (ev i) ^ 2) - J * (Matrix.trace B) ^ 2 ≤
        J * ((n : ℝ) - 1) * (Matrix.trace B) ^ 2 := by
    have h1 :
        (S / ((n : ℝ) + 2)) * (∑ i : Fin n, (ev i) ^ 2) ≤
          (S / ((n : ℝ) + 2)) * (Matrix.trace B) ^ 2 := by
      rw [← htr_ev]
      exact mul_le_mul_of_nonneg_left hsum_sq_le hSn2_pos.le
    have h2 : S / ((n : ℝ) + 2) = J * (n : ℝ) := by
      dsimp [J]
      rw [div_mul_eq_mul_div, mul_comm S, mul_div_mul_left _ _ hn_pos.ne']
    rw [h2] at h1 ⊢
    linarith
  have hrad2 :
      a * φ * S ≤
        (((n : ℝ) - 2) ^ 2 / 4) * (J * ((n : ℝ) - 1) * (Matrix.trace B) ^ 2) := by
    have hc_nn : 0 ≤ ((n : ℝ) - 2) ^ 2 / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left htraceless_le hc_nn
    linarith
  -- Clear 4 * n * (n + 2) / S > 0
  have htr_sq_le : (Matrix.trace B) ^ 2 ≤ (n : ℝ) ^ 2 * φ ^ 2 / 4 := by
    rw [htrB]
    have h1 : 0 ≤ (n : ℝ) * φ - a := by linarith
    have h2 : (n : ℝ) * φ - a ≤ (n : ℝ) * φ / 2 := by linarith
    have hsq : ((n : ℝ) * φ - a) ^ 2 ≤ ((n : ℝ) * φ / 2) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    linarith [show ((n : ℝ) * φ / 2) ^ 2 = (n : ℝ) ^ 2 * φ ^ 2 / 4 by ring]
  have hJ_mul : J * (4 * (n : ℝ) * ((n : ℝ) + 2)) = 4 * S := by
    dsimp [J]
    have hden_ne : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := (mul_pos hn_pos hn2_pos).ne'
    calc
      S / ((n : ℝ) * ((n : ℝ) + 2)) * (4 * (n : ℝ) * ((n : ℝ) + 2)) =
        4 * (S / ((n : ℝ) * ((n : ℝ) + 2)) * ((n : ℝ) * ((n : ℝ) + 2))) := by ring
      _ = 4 * S := by rw [div_mul_cancel₀ _ hden_ne]
  have hmul_den :
      (a * φ * S) * (4 * (n : ℝ) * ((n : ℝ) + 2)) ≤
        ((((n : ℝ) - 2) ^ 2 / 4) * (J * ((n : ℝ) - 1) * (Matrix.trace B) ^ 2)) *
          (4 * (n : ℝ) * ((n : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_right hrad2 (by positivity)
  have hrhs_simp :
      ((((n : ℝ) - 2) ^ 2 / 4) * (J * ((n : ℝ) - 1) * (Matrix.trace B) ^ 2)) *
          (4 * (n : ℝ) * ((n : ℝ) + 2)) =
        S * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2 := by
    calc
      ((((n : ℝ) - 2) ^ 2 / 4) * (J * ((n : ℝ) - 1) * (Matrix.trace B) ^ 2)) *
          (4 * (n : ℝ) * ((n : ℝ) + 2)) =
        ((J * (4 * (n : ℝ) * ((n : ℝ) + 2))) / 4) *
          ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2 := by ring
      _ = S * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2 := by
        rw [hJ_mul]
        ring
  rw [hrhs_simp] at hmul_den
  have hdiv_S :
      4 * (n : ℝ) * ((n : ℝ) + 2) * a * φ ≤
        ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2 := by
    have h1 :
        S * (4 * (n : ℝ) * ((n : ℝ) + 2) * a * φ) ≤
          S * (((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h1 hS_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpoly_φ :
      2 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) * φ ^ 2 ≤
        ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) ^ 2 * φ ^ 2 / 4) := by
    have hlhs :
        2 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) * φ ^ 2 ≤
          4 * (n : ℝ) * ((n : ℝ) + 2) * a * φ := by
      have hc_pos : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 2) * φ := by positivity
      have := mul_le_mul_of_nonneg_left ha_ge hc_pos
      linarith
    have hrhs :
        ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (Matrix.trace B) ^ 2 ≤
          ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) ^ 2 * φ ^ 2 / 4) := by
      refine mul_le_mul_of_nonneg_left htr_sq_le ?_
      exact mul_nonneg (sub_nonneg.mpr hn_ge1) (sq_nonneg _)
    exact (hlhs.trans hdiv_S).trans hrhs
  have hnφ_pos : 0 < ((n : ℝ) ^ 2 * φ ^ 2) / 4 := by positivity
  have hdim_ineq : 8 * ((n : ℝ) + 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 := by
    have h1 :
        (((n : ℝ) ^ 2 * φ ^ 2) / 4) * (8 * ((n : ℝ) + 2)) ≤
          (((n : ℝ) ^ 2 * φ ^ 2) / 4) * (((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h1 hnφ_pos
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl <;> norm_num at hdim_ineq

end MSS251.EllipsoidCore

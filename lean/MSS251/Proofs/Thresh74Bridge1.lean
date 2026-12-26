/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Thresh74Gauss
import MSS251.Proofs.EllipsoidCore
import MSS251.Proofs.PolarGauss
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# MSS251.Proofs.Thresh74Bridge1

Spectral / Fourier / Gaussian-representation bridge lemmas for `MSS251.Proofs.Thresh74`
(`scalar_stability.tex:233–295`):
1. `exists_normalized_diag` (eigenbasis diagonalization of `B` and `φ = 1` rescaling)
2. `step1_radial_hardy` (eq. (7.10) `(n - 2)² |B_0|² ≥ 4 (n + 2) a'`, already proved for `B` in `EllipsoidCore`)
3. `step2_ellipsoidal_7_11` (eq. (7.11) `u z (2 W : m - 1) ≤ N (s / q)² (E(1/Q_i) / h - 1)`)
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ContDiff
open MeasureTheory Set MSS251.EllipsoidCore

namespace MSS251.Thresh74

private lemma euc_eq_sum_single {n : ℕ} (v : Euc n) :
    v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → Euc n) (i : Fin n),
      (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
    intro s f i
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  ext i
  rw [hsum]
  simp [PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]

private lemma inner_grad_eq_fderiv {n : ℕ} (f : Euc n → ℝ) (ξ v : Euc n) :
    inner ℝ v (WithLp.toLp 2 fun k : Fin n => fderiv ℝ f ξ (EuclideanSpace.single k (1 : ℝ))) =
      fderiv ℝ f ξ v := by
  conv_rhs => rw [euc_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem exists_normalized_diag
    {n : ℕ} (hn : 2 ≤ n)
    (D : PointwiseCriticalData n)
    (hB_pos : ∀ v : Euc n, 0 ≤ matQuad D.B v)
    (hBζ_neg : ∀ v : Euc n, matQuad D.Bζ v ≤ 0) :
    ∃ (b ζ : Fin n → ℝ) (Bζ' : Matrix (Fin n) (Fin n) ℝ),
      let a' := D.a / D.φ
      let Nsq' := D.Nsq / D.φ ^ 2
      (∀ i, 0 ≤ b i) ∧
      (∑ i : Fin n, b i = (n : ℝ) - a') ∧
      (∀ i, ζ i ≤ 0) ∧
      (∑ i : Fin n, ζ i = -a') ∧
      (∀ i, Bζ' i i = ζ i) ∧
      Bζ'.IsSymm ∧
      (∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2 ≤
        (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ)) + ((n : ℝ) - a') + Nsq') ∧
      SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hφ_pos : 0 < D.φ := D.hφ
  have hB_herm : D.B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr D.hB_symm
  let eb : OrthonormalBasis (Fin n) ℝ (Euc n) := hB_herm.eigenvectorBasis
  let ev : Fin n → ℝ := hB_herm.eigenvalues
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := eb.repr.symm
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i => eb i k
  let b : Fin n → ℝ := fun i => ev i / D.φ
  let Bζ' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => inner ℝ (eb i) (matMulEuc D.Bζ (eb j)) / D.φ
  let ζ : Fin n → ℝ := fun i => Bζ' i i
  -- Orthonormality of P
  have hPtP : P.transpose * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, P]
    have hinner : ∑ k : Fin n, eb i k * eb j k = inner ℝ (eb i) (eb j) := by
      simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp eb.orthonormal]
  have hPPt : P * P.transpose = 1 := mul_eq_one_comm.mp hPtP
  have hconj_entry : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (P.transpose * M * P) i j = inner ℝ (eb i) (matMulEuc M (eb j)) := by
    intro M i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P,
      PiLp.inner_apply, matMulEuc, PiLp.toLp_apply, Real.inner_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hB_conj : Matrix.diagonal b = (D.φ)⁻¹ • (P.transpose * D.B * P) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hconj_entry D.B i j, matMulEuc_eigenvectorBasis hB_herm j,
      real_inner_smul_right, orthonormal_iff_ite.mp eb.orthonormal]
    by_cases hij : i = j
    · subst hij; simp [b, ev, div_eq_inv_mul, mul_comm]
    · simp [Matrix.diagonal_apply_ne _ hij, hij]
  have hBζ_conj : Bζ' = (D.φ)⁻¹ • (P.transpose * D.Bζ * P) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hconj_entry D.Bζ i j]
    simp [Bζ', div_eq_inv_mul]
  have htrace_conj : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (P.transpose * M * P) = Matrix.trace M := by
    intro M
    calc Matrix.trace (P.transpose * M * P)
        = Matrix.trace (P * (P.transpose * M)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * P.transpose) * M) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace M := by rw [hPPt, Matrix.one_mul]
  have hfrob_conj : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      matFrobNormSq (P.transpose * M * P) = matFrobNormSq M := by
    intro M
    unfold matFrobNormSq matFrobInner
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Matrix.trace (P.transpose * (M.transpose * P) * (P.transpose * M * P))
        = Matrix.trace ((P.transpose * (M.transpose * P) * (P.transpose * M)) * P) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * (P.transpose * (M.transpose * P) * (P.transpose * M))) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * P.transpose) * M.transpose * (P * P.transpose) * M) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M.transpose * M) := by rw [hPPt]; simp
  have hfrob_smul : ∀ (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      matFrobNormSq (c • M) = c ^ 2 * matFrobNormSq M := by
    intro c M
    unfold matFrobNormSq matFrobInner
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, sq]
  -- Basic properties of b, ζ, Bζ'
  have hb_nn : ∀ i : Fin n, 0 ≤ b i := by
    intro i
    have hq := hB_pos (eb i)
    rw [matQuad_eq_inner, matMulEuc_eigenvectorBasis hB_herm i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, eb.norm_eq_one i, one_pow, mul_one] at hq
    exact div_nonneg hq hφ_pos.le
  have htr_b : ∑ i : Fin n, b i = (n : ℝ) - D.a / D.φ := by
    have h1 : ∑ i : Fin n, ev i = Matrix.trace D.B := hB_herm.trace_eq_sum_eigenvalues.symm
    calc ∑ i : Fin n, b i = (∑ i : Fin n, ev i) / D.φ := by
            simp only [b, Finset.sum_div]
      _ = ((n : ℝ) * D.φ - D.a) / D.φ := by rw [h1, D.htrB]
      _ = (n : ℝ) - D.a / D.φ := by field_simp [hφ_pos.ne']
  have hζ_neg : ∀ i : Fin n, ζ i ≤ 0 := by
    intro i
    have hq := hBζ_neg (eb i)
    rw [matQuad_eq_inner] at hq
    exact div_nonpos_of_nonpos_of_nonneg hq hφ_pos.le
  have htr_ζ : ∑ i : Fin n, ζ i = -(D.a / D.φ) := by
    have h1 : ∑ i : Fin n, ζ i = Matrix.trace Bζ' := rfl
    rw [h1, hBζ_conj, Matrix.trace_smul, smul_eq_mul, htrace_conj, D.htrBζ]
    ring
  have hBζ'_symm : Bζ'.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Bζ']
    rw [inner_matMulEuc_symm D.hBζ_symm, real_inner_comm]
  have hfrob_b : matFrobNormSq (Matrix.diagonal b) = ∑ i : Fin n, b i ^ 2 := by
    unfold matFrobNormSq matFrobInner Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply, sq]
  have hfrob_Bζ'_ge : ∑ i : Fin n, ζ i ^ 2 ≤ matFrobNormSq Bζ' := by
    have heq : matFrobNormSq Bζ' = ∑ i : Fin n, ∑ j : Fin n, Bζ' i j ^ 2 := by
      unfold matFrobNormSq matFrobInner Matrix.trace
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hBζ'_symm.apply j i, sq]
    rw [heq]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg (Bζ' i j)) (Finset.mem_univ i)
  have hζ_frob :
      ∑ i : Fin n, (ζ i + D.a / D.φ / (n : ℝ)) ^ 2 ≤
        (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - D.a / D.φ) ^ 2 / (n : ℝ)) +
          ((n : ℝ) - D.a / D.φ) + D.Nsq / D.φ ^ 2 := by
    set a' : ℝ := D.a / D.φ
    set Nsq' : ℝ := D.Nsq / D.φ ^ 2
    have hsum_exp : ∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2 =
        (∑ i : Fin n, ζ i ^ 2) - a' ^ 2 / (n : ℝ) := by
      calc ∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2
          = ∑ i : Fin n, (ζ i ^ 2 + (2 * a' / (n : ℝ)) * ζ i + (a' / (n : ℝ)) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, ζ i ^ 2) + (2 * a' / (n : ℝ)) * (∑ i : Fin n, ζ i) +
              (n : ℝ) * (a' / (n : ℝ)) ^ 2 := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ i : Fin n, ζ i ^ 2) - a' ^ 2 / (n : ℝ) := by
              rw [htr_ζ]; field_simp [hn_pos.ne']; ring
    have hnorm_rel : matFrobNormSq Bζ' - matFrobNormSq (Matrix.diagonal b) = a' + Nsq' := by
      rw [hBζ_conj, hB_conj, hfrob_smul, hfrob_smul, hfrob_conj, hfrob_conj]
      have h1 : ((D.φ)⁻¹) ^ 2 * matFrobNormSq D.Bζ - ((D.φ)⁻¹) ^ 2 * matFrobNormSq D.B =
          ((D.φ)⁻¹) ^ 2 * (D.a * D.φ + D.Nsq) := by
        rw [← mul_sub, D.hnormal]
      rw [h1]
      simp only [a', Nsq']
      field_simp [hφ_pos.ne']
    have halg : a' - a' ^ 2 / (n : ℝ) = ((n : ℝ) - a') - ((n : ℝ) - a') ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hsum_exp]
    rw [hfrob_b] at hnorm_rel
    linarith [hfrob_Bζ'_ge, hnorm_rel, halg]
  -- Transformation of matMulEuc and matQuad under U
  have hU_single : ∀ i : Fin n, U (EuclideanSpace.single i (1 : ℝ)) = eb i := by
    intro i
    change eb.repr.symm (EuclideanSpace.single i (1 : ℝ)) = eb i
    rw [← eb.repr_self i, LinearIsometryEquiv.symm_apply_apply]
  have hmatMul_conj : ∀ (M M' : Matrix (Fin n) (Fin n) ℝ),
      M' = (D.φ)⁻¹ • (P.transpose * M * P) →
      ∀ w : Euc n, matMulEuc M (U w) = D.φ • U (matMulEuc M' w) := by
    intro M M' hM' w
    apply U.symm.injective
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
    ext i
    have hLHS : U.symm (matMulEuc M (U w)) i = inner ℝ (eb i) (matMulEuc M (U w)) := by
      change eb.repr (matMulEuc M (U w)) i = _
      exact eb.repr_apply_apply _ i
    rw [hLHS]
    have hUw : U w = ∑ j : Fin n, w j • eb j := by
      change eb.repr.symm w = _
      exact (eb.sum_repr_symm w).symm
    rw [hUw]
    have hsum_mul : matMulEuc M (∑ j : Fin n, w j • eb j) =
        ∑ j : Fin n, w j • matMulEuc M (eb j) := by
      change matMulLinear M (∑ j : Fin n, w j • eb j) = ∑ j : Fin n, w j • matMulLinear M (eb j)
      simp only [map_sum, map_smul]
    rw [hsum_mul, inner_sum]
    simp only [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul, matMulEuc, PiLp.toLp_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := congr_fun (congr_fun hM' i) j
    rw [Matrix.smul_apply, smul_eq_mul, hconj_entry M i j] at h1
    rw [h1]
    have hφ_ne : D.φ ≠ 0 := hφ_pos.ne'
    field_simp [hφ_ne]
    rfl
  have hB_U : ∀ w : Euc n, matMulEuc D.B (U w) = D.φ • U (matMulEuc (Matrix.diagonal b) w) :=
    hmatMul_conj D.B (Matrix.diagonal b) hB_conj
  have hBζ_U : ∀ w : Euc n, matMulEuc D.Bζ (U w) = D.φ • U (matMulEuc Bζ' w) :=
    hmatMul_conj D.Bζ Bζ' hBζ_conj
  have hquad_m : ∀ w : Euc n,
      matQuad (D.B - D.Bζ) (U w) = D.φ * matQuad (Matrix.diagonal b - Bζ') w := by
    intro w
    rw [matQuad_sub, matQuad_sub, matQuad_eq_inner, matQuad_eq_inner,
      matQuad_eq_inner, matQuad_eq_inner, hB_U w, hBζ_U w,
      real_inner_smul_right, real_inner_smul_right, U.inner_map_map, U.inner_map_map]
    ring
  -- SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ'
  have hfourier' : SatisfiesPointwiseFourier 1 (D.a / D.φ) (Matrix.diagonal b) Bζ' := by
    intro χ hχ_smooth hχ_comp hχ_zero
    let χ₀ : Euc n → ℝ := fun ξ => χ (U.symm ξ)
    have hχ₀_smooth : ContDiff ℝ ∞ χ₀ := hχ_smooth.comp U.symm.toContinuousLinearEquiv.contDiff
    have htsupp : tsupport χ₀ = U '' tsupport χ := by
      have hsupp : Function.support χ₀ = U '' Function.support χ := by
        ext ξ
        simp only [Function.mem_support, Set.mem_image, χ₀]
        constructor
        · intro h; exact ⟨U.symm ξ, h, U.apply_symm_apply ξ⟩
        · rintro ⟨η, hη, rfl⟩; simpa using hη
      rw [tsupport, tsupport, hsupp]
      exact (U.toHomeomorph.image_closure (Function.support χ)).symm
    have hχ₀_comp : IsCompact (tsupport χ₀) := by
      rw [htsupp]; exact hχ_comp.image U.continuous
    have hχ₀_zero : (0 : Euc n) ∉ tsupport χ₀ := by
      rw [htsupp]
      rintro ⟨η, hη, hUη⟩
      have : η = 0 := U.injective (by simpa using hUη)
      subst this; exact hχ_zero hη
    obtain ⟨hint₀, hnonneg₀⟩ := D.hfourier χ₀ hχ₀_smooth hχ₀_comp hχ₀_zero
    -- Compare integrand₀ (U η) with D.φ^2 * integrand η
    let integrand₀ : Euc n → ℝ := fun ξ =>
      if ξ = 0 then 0
      else
        let θ : Euc n := ‖ξ‖⁻¹ • ξ
        let gradχ : Euc n := WithLp.toLp 2 fun i => fderiv ℝ χ₀ ξ (EuclideanSpace.single i 1)
        let Bgrad : Euc n := matMulEuc D.B gradχ
        let projBgrad : Euc n := Bgrad - inner ℝ Bgrad θ • θ
        ‖projBgrad‖ ^ 2 + D.a * (D.φ - 2 * matQuad (D.B - D.Bζ) θ) * (χ₀ ξ) ^ 2 / ‖ξ‖ ^ 2
    let integrand : Euc n → ℝ := fun η =>
      if η = 0 then 0
      else
        let θ : Euc n := ‖η‖⁻¹ • η
        let gradχ : Euc n := WithLp.toLp 2 fun i => fderiv ℝ χ η (EuclideanSpace.single i 1)
        let Bgrad : Euc n := matMulEuc (Matrix.diagonal b) gradχ
        let projBgrad : Euc n := Bgrad - inner ℝ Bgrad θ • θ
        ‖projBgrad‖ ^ 2 +
          (D.a / D.φ) * (1 - 2 * matQuad (Matrix.diagonal b - Bζ') θ) * (χ η) ^ 2 / ‖η‖ ^ 2
    have hpt : ∀ η : Euc n, integrand₀ (U η) = D.φ ^ 2 * integrand η := by
      intro η
      by_cases hη : η = 0
      · subst hη; simp [integrand₀, integrand]
      · have hUη : U η ≠ 0 := fun h => hη (U.injective (by simpa using h))
        simp only [integrand₀, integrand, if_neg hUη, if_neg hη]
        have hnorm : ‖U η‖ = ‖η‖ := U.norm_map η
        have hθ : ‖U η‖⁻¹ • U η = U (‖η‖⁻¹ • η) := by rw [hnorm, map_smul]
        have hgrad :
            (WithLp.toLp 2 fun i => fderiv ℝ χ₀ (U η) (EuclideanSpace.single i (1 : ℝ))) =
              U (WithLp.toLp 2 fun i => fderiv ℝ χ η (EuclideanSpace.single i (1 : ℝ))) := by
          apply U.symm.injective
          rw [LinearIsometryEquiv.symm_apply_apply]
          ext i
          have hLHS : U.symm (WithLp.toLp 2 fun k =>
              fderiv ℝ χ₀ (U η) (EuclideanSpace.single k (1 : ℝ))) i =
              inner ℝ (eb i) (WithLp.toLp 2 fun k =>
                fderiv ℝ χ₀ (U η) (EuclideanSpace.single k (1 : ℝ))) :=
            eb.repr_apply_apply _ i
          rw [hLHS, inner_grad_eq_fderiv, PiLp.toLp_apply]
          have hcomp : fderiv ℝ χ₀ (U η) =
              (fderiv ℝ χ η).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
            let L : Euc n →L[ℝ] Euc n := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
            have hd1 : DifferentiableAt ℝ χ (L (U η)) :=
              (hχ_smooth.differentiable (by simp)).differentiableAt
            have hd2 : DifferentiableAt ℝ L (U η) := L.differentiableAt
            have hfc : fderiv ℝ (χ ∘ L) (U η) = (fderiv ℝ χ (L (U η))).comp (fderiv ℝ L (U η)) :=
              fderiv_comp (U η) hd1 hd2
            rw [L.fderiv] at hfc
            have hLU : L (U η) = η := U.symm_apply_apply η
            rw [hLU] at hfc
            exact hfc
          rw [hcomp, ContinuousLinearMap.comp_apply, ← hU_single i]
          simp
        rw [hgrad, hB_U, hθ, real_inner_smul_left, U.inner_map_map, ← map_smul, ← map_smul,
          ← map_sub, U.norm_map, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hquad_m, hnorm]
        have hχval : χ₀ (U η) = χ η := by simp [χ₀]
        rw [hχval]
        field_simp [hφ_pos.ne']
    have hmp := U.measurePreserving
    have hint_comp : Integrable (fun η => integrand₀ (U η)) volume :=
      (hmp.integrable_comp_emb U.toHomeomorph.measurableEmbedding).mpr hint₀
    have hint_eq : (fun η => integrand η) = fun η => (D.φ ^ 2)⁻¹ * integrand₀ (U η) := by
      ext η; rw [hpt η]; field_simp [hφ_pos.ne']
    have hint : Integrable integrand volume := by
      rw [show integrand = fun η => (D.φ ^ 2)⁻¹ * integrand₀ (U η) from hint_eq]
      exact hint_comp.const_mul _
    have hnonneg : 0 ≤ ∫ η, integrand η ∂volume := by
      rw [show integrand = fun η => (D.φ ^ 2)⁻¹ * integrand₀ (U η) from hint_eq,
        integral_const_mul, hmp.integral_comp U.toHomeomorph.measurableEmbedding integrand₀]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg D.φ)) hnonneg₀
    exact ⟨hint, hnonneg⟩
  exact ⟨b, ζ, Bζ', hb_nn, htr_b, hζ_neg, htr_ζ, fun _ => rfl, hBζ'_symm, hζ_frob, hfourier'⟩

theorem step1_radial_hardy
    {n : ℕ} (hn : 2 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hBζ_symm : Bζ'.IsSymm)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (htrBζ : ∑ i : Fin n, Bζ' i i = -a')
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ') :
    4 * ((n : ℝ) + 2) * a' ≤
      ((n : ℝ) - 2) ^ 2 * (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ)) := by
  haveI : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal b
  have hone_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad (1 : Matrix (Fin n) (Fin n) ℝ) v := by
    intro v hv; rw [matQuad_one]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hrad :=
    fourier_sphere_ineq_of_posDef hn 1 a' B Bζ' hfourier
      (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isSymm_one hone_pos
  have hrad_simp :
      (fun θ : Metric.sphere (0 : Euc n) 1 =>
          ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1))‖ ^ 2 +
            a' * (1 - 2 * matQuad (B - Bζ') θ.1) *
              (ellipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1) ^ 2) =
        fun θ =>
          (((n : ℝ) - 2) ^ 2 / 4) * (‖matMulEuc B θ.1‖ ^ 2 - (matQuad B θ.1) ^ 2) +
            a' * (1 - 2 * matQuad (B - Bζ') θ.1) := by
    ext θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hH1 : ellipsoidWeight (1 : Matrix (Fin n) (Fin n) ℝ) θ.1 = 1 := by
      unfold ellipsoidWeight; rw [matQuad_one, hθ, one_pow, Real.one_rpow]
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
  let S : ℝ := ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂(sphereMeas n)
  have hS_pos : 0 < S :=
    integral_pos_of_integrable_nonneg_nonzero (x := unitSpherePt n)
      continuous_const (sphere_integrable continuous_const)
      (fun _ => zero_le_one) one_ne_zero
  have htrB_mat : Matrix.trace B = (n : ℝ) - a' := by
    simp [B, Matrix.trace, htrB]
  have htrBζ_mat : Matrix.trace Bζ' = -a' := htrBζ
  have hpot_int_eq :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          a' * (1 - 2 * matQuad (B - Bζ') θ.1) ∂(sphereMeas n) = -(a' * S) := by
    have hm_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matQuad (B - Bζ') θ.1) (sphereMeas n) :=
      sphere_integrable ((contDiff_matQuad (B - Bζ')).continuous.comp continuous_subtype_val)
    have h1_int : Integrable (fun _ : Metric.sphere (0 : Euc n) 1 => (1 : ℝ)) (sphereMeas n) :=
      sphere_integrable continuous_const
    rw [integral_const_mul, integral_sub h1_int (hm_int.const_mul 2),
      integral_const_mul, sphere_integral_matQuad (B - Bζ'),
      Matrix.trace_sub, htrB_mat, htrBζ_mat]
    change a' * (S - 2 * (S / (n : ℝ) * ((n : ℝ) - a' - -a'))) = -(a' * S)
    field_simp [hn_pos.ne']
    ring
  have hBnorm_eq : ∀ v : Euc n, ‖matMulEuc B v‖ ^ 2 = ∑ i : Fin n, b i ^ 2 * (v i) ^ 2 := by
    intro v
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matMulEuc, PiLp.toLp_apply, B, Matrix.diagonal_apply]
    simp [mul_pow]
  have hBquad_eq : ∀ v : Euc n, matQuad B v = ∑ i : Fin n, b i * (v i) ^ 2 := by
    intro v
    unfold matQuad
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [B, Matrix.diagonal_apply, mul_comm, mul_left_comm, sq]
  have hBnorm_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1, ‖matMulEuc B θ.1‖ ^ 2 ∂(sphereMeas n) =
        (S / (n : ℝ)) * ∑ i : Fin n, b i ^ 2 := by
    have hint_i : ∀ i : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 => b i ^ 2 * (θ.1 i) ^ 2)
          (sphereMeas n) :=
      fun i => sphere_integrable (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2))
    simp_rw [hBnorm_eq]
    rw [integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    simp_rw [integral_const_mul, sphere_moment_sq]
    rw [← Finset.sum_mul, mul_comm]
  obtain ⟨hmom4, hmom22⟩ := sphere_fourth_moments hn
  let J : ℝ := S / ((n : ℝ) * ((n : ℝ) + 2))
  have hBquad_sq_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1, (matQuad B θ.1) ^ 2 ∂(sphereMeas n) =
        2 * J * (∑ i : Fin n, b i ^ 2) + J * (∑ i : Fin n, b i) ^ 2 := by
    have h1 :
        (fun θ : Metric.sphere (0 : Euc n) 1 => (matQuad B θ.1) ^ 2) =
          fun θ => ∑ i : Fin n, ∑ j : Fin n, (b i * b j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2) := by
      ext θ
      rw [hBquad_eq θ.1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          (b i * b j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2)) (sphereMeas n) := by
      intro i j
      have hci : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
      have hcj : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => θ.1 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
      exact sphere_integrable (continuous_const.mul ((hci.pow 2).mul (hcj.pow 2)))
    rw [h1, integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
    have hrow : ∀ i : Fin n,
        (∫ θ : Metric.sphere (0 : Euc n) 1,
            (∑ j : Fin n, (b i * b j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2)) ∂(sphereMeas n)) =
          2 * J * b i ^ 2 + J * b i * ∑ j : Fin n, b j := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ => hint_ij i j)]
      have hterm : ∀ j : Fin n,
          (∫ θ : Metric.sphere (0 : Euc n) 1,
              (b i * b j) * ((θ.1 i) ^ 2 * (θ.1 j) ^ 2) ∂(sphereMeas n)) =
            (if j = i then 2 * J * b i ^ 2 else 0) + J * b i * b j := by
        intro j
        rw [integral_const_mul]
        by_cases hji : j = i
        · subst hji
          have h4 :
              (fun θ : Metric.sphere (0 : Euc n) 1 => (θ.1 j) ^ 2 * (θ.1 j) ^ 2) =
                fun θ => (θ.1 j) ^ 4 := by ext θ; ring
          rw [if_pos rfl, h4, hmom4 j]
          change (b j * b j) * (3 * J) = 2 * J * b j ^ 2 + J * b j * b j
          ring
        · rw [if_neg hji, zero_add, hmom22 i j (Ne.symm hji)]
          change (b i * b j) * J = J * b i * b j
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq (∑ i : Fin n, b i)]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hBn_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      ‖matMulEuc B θ.1‖ ^ 2) (sphereMeas n) :=
    sphere_integrable ((((matMulCLM B).continuous.comp continuous_subtype_val).norm).pow 2)
  have hBq_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      (matQuad B θ.1) ^ 2) (sphereMeas n) :=
    sphere_integrable (((contDiff_matQuad B).continuous.comp continuous_subtype_val).pow 2)
  have hpot_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      a' * (1 - 2 * matQuad (B - Bζ') θ.1)) (sphereMeas n) :=
    sphere_integrable (continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((contDiff_matQuad (B - Bζ')).continuous.comp continuous_subtype_val))))
  rw [integral_add ((hBn_int.sub' hBq_int).const_mul (((n : ℝ) - 2) ^ 2 / 4)) hpot_int,
    integral_const_mul, integral_sub hBn_int hBq_int,
    hBnorm_int, hBquad_sq_int, hpot_int_eq, htrB] at hrad
  have hS_fac :
      (((n : ℝ) - 2) ^ 2 / 4) *
          ((S / (n : ℝ)) * (∑ i : Fin n, b i ^ 2) -
            (2 * J * (∑ i : Fin n, b i ^ 2) + J * ((n : ℝ) - a') ^ 2)) - a' * S =
        (S / (4 * ((n : ℝ) + 2))) *
          (((n : ℝ) - 2) ^ 2 * (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ)) -
            4 * ((n : ℝ) + 2) * a') := by
    have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
    simp only [J]
    field_simp [hn_pos.ne', hn2]
    ring
  rw [← sub_eq_add_neg, hS_fac] at hrad
  have hcoeff_pos : 0 < S / (4 * ((n : ℝ) + 2)) := div_pos hS_pos (by linarith)
  have hdiff_nn := nonneg_of_mul_nonneg_right hrad hcoeff_pos
  linarith

theorem step2_ellipsoidal_7_11
    {n : ℕ} (hn : 3 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b ζ : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hBζ_diag : ∀ i, Bζ' i i = ζ i)
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ')
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hd : 0 < (n : ℝ) - a')
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let d := (n : ℝ) - a'
    let z := (n : ℝ) / d
    let u := a' / d
    let T := fun i => z * b i
    let s := 1 - q
    let Q := fun i => s + q * T i
    let N := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
    u * z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) ≤
      N * (s / q) ^ 2 * (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) := by
  intro d z u T s Q N
  letI : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hz_pos : 0 < z := div_pos hn_pos hd
  have hs_pos : 0 < s := by linarith
  have hQ_pos : ∀ i : Fin n, 0 < Q i := fun i => by
    show 0 < (1 - q) + q * (z * b i)
    have : 0 ≤ q * (z * b i) := mul_nonneg hq0.le (mul_nonneg hz_pos.le (hb_nonneg i))
    linarith
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal b
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (Q i)⁻¹)
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_quad : ∀ v : Euc n, matQuad A v = ∑ i : Fin n, (Q i)⁻¹ * (v i) ^ 2 := by
    intro v
    unfold matQuad
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A, Matrix.diagonal_apply, sq]; ring
  have hA_pos : ∀ v : Euc n, v ≠ 0 → 0 < matQuad A v := by
    intro v hv
    rw [hA_quad]
    have hnv : 0 < ∑ i : Fin n, (v i) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => (Q i)⁻¹) Finset.univ_nonempty
    have hge : (Q i0)⁻¹ * ∑ i : Fin n, (v i) ^ 2 ≤ ∑ i : Fin n, (Q i)⁻¹ * (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (sq_nonneg _)
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (hQ_pos i0)) hnv) hge
  have hrad := fourier_sphere_ineq_of_posDef hn2 1 a' B Bζ' hfourier A hA_symm hA_pos
  -- Algebraic simplification of the ellipsoidWeight² and kinetic integrand on S^{n-1}
  have hHsq_eq : ∀ θ : Metric.sphere (0 : Euc n) 1,
      (ellipsoidWeight A θ.1) ^ 2 =
        (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) - 2) / 2)) := by
    intro θ
    unfold ellipsoidWeight
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hA_pos θ.1 (sphere_val_ne_zero θ)).le, hA_quad]
    congr 1; push_cast; ring
  have hBA_vec : ∀ θ : Euc n,
      matMulEuc B (matMulEuc A θ) = (1 / (q * z)) • θ - (s / (q * z)) • matMulEuc A θ := by
    intro θ
    ext i
    simp only [matMulEuc, PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      B, A, Matrix.diagonal_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hQi_ne : Q i ≠ 0 := (hQ_pos i).ne'
    have hqz_ne : q * z ≠ 0 := (mul_pos hq0 hz_pos).ne'
    have hbi : b i = (Q i - s) / (q * z) := by
      simp only [Q, T]; field_simp [hqz_ne]; ring
    rw [hbi]
    field_simp [hQi_ne, hqz_ne]
  have hkin_pt : ∀ θ : Metric.sphere (0 : Euc n) 1,
      ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight A θ.1))‖ ^ 2 =
        (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2) *
          ((∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
            (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) -
            (ellipsoidWeight A θ.1) ^ 2) := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hqA_pos : 0 < matQuad A θ.1 := hA_pos θ.1 (sphere_val_ne_zero θ)
    unfold gradEllipsoidWeight
    rw [matMulEuc_smul, projVec_smul, hBA_vec, projVec_sub, projVec_smul, projVec_smul,
      projVec_self hθ, smul_zero, zero_sub, ← neg_smul, smul_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_projVec_sq hθ]
    have hinner : inner ℝ (matMulEuc A θ.1) θ.1 = matQuad A θ.1 := by
      rw [real_inner_comm, ← matQuad_eq_inner]
    have hAnorm : ‖matMulEuc A θ.1‖ ^ 2 = ∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [matMulEuc, PiLp.toLp_apply, A, Matrix.diagonal_apply]
      simp [mul_pow]
    have hpow2 : ((matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) ^ 2 =
        (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 2)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hqA_pos.le]
      congr 1; push_cast; ring
    have hpow_sub : (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 2)) * (matQuad A θ.1) ^ 2 =
        (ellipsoidWeight A θ.1) ^ 2 := by
      rw [hHsq_eq, ← hA_quad, ← Real.rpow_natCast (matQuad A θ.1) 2, ← Real.rpow_add hqA_pos]
      congr 1; push_cast; ring
    rw [hinner, hAnorm]
    calc (-(((n : ℝ) - 2) / 2) * (matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4)) * -(s / (q * z))) ^ 2 *
            ((∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) - (matQuad A θ.1) ^ 2)
        = (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2) *
            ((∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
              ((matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) ^ 2 -
              ((matQuad A θ.1) ^ (-(((n : ℝ) + 2) / 4))) ^ 2 * (matQuad A θ.1) ^ 2) := by ring
      _ = (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2) *
            ((∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
              (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) -
              (ellipsoidWeight A θ.1) ^ 2) := by
          rw [hpow2, hpow_sub, hA_quad]
  -- Continuity & integrability of sphere integrands
  have hqA_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
      ∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)
  have hHsq_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 => (ellipsoidWeight A θ.1) ^ 2) := by
    have heq : (fun θ : Metric.sphere (0 : Euc n) 1 => (ellipsoidWeight A θ.1) ^ 2) =
        fun θ => (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) - 2) / 2)) := funext hHsq_eq
    rw [heq]
    exact hqA_cont.rpow continuous_const fun θ =>
      Or.inl (by rw [← hA_quad]; exact (hA_pos θ.1 (sphere_val_ne_zero θ)).ne')
  have hdir_cont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 =>
      (∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
        (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2))) := by
    refine Continuous.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).pow 2)) ?_
    exact hqA_cont.rpow continuous_const fun θ =>
      Or.inl (by rw [← hA_quad]; exact (hA_pos θ.1 (sphere_val_ne_zero θ)).ne')
  -- Evaluate Z, Dirichlet integral, and potential integral via PolarGauss
  set Psqrt : ℝ := ∏ i : Fin n, Real.sqrt (Q i)
  have hPsqrt_pos : 0 < Psqrt := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hQ_pos i)
  have hS_pos : 0 < sphereVol n := sphereVol_pos n
  have hZ_eq :
      ∫ θ : Metric.sphere (0 : Euc n) 1, (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) =
        Psqrt * sphereVol n * h_gauss Q := by
    simp_rw [hHsq_eq]
    exact sphere_ellipsoid_Z_eq_h_gauss hn hQ_pos
  have hZ_pos : 0 < Psqrt * sphereVol n * h_gauss Q := by
    rw [← hZ_eq]
    refine integral_pos_of_integrable_nonneg_nonzero (x := unitSpherePt n) hHsq_cont
      (sphere_integrable hHsq_cont) (fun θ => sq_nonneg _) ?_
    rw [hHsq_eq]
    exact (Real.rpow_pos_of_pos (by rw [← hA_quad]; exact hA_pos _ (sphere_val_ne_zero _)) _).ne'
  have hh_pos : 0 < h_gauss Q := by
    have hPS : 0 < Psqrt * sphereVol n := mul_pos hPsqrt_pos hS_pos
    exact pos_of_mul_pos_right hZ_pos hPS.le
  have hdir_eq :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          (∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
            (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) ∂(sphereMeas n) =
        Psqrt * sphereVol n * ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) :=
    sphere_ellipsoid_dirichlet_eq hQ_pos
  -- Off-diagonal terms θ_i θ_j H² vanish by signFlipEquiv
  have hoff_diag : ∀ i j : Fin n, i ≠ j →
      ∫ θ : Metric.sphere (0 : Euc n) 1,
        (θ.1 i * θ.1 j) * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) = 0 := by
    intro i j hij
    let F : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ => (θ.1 i * θ.1 j) * (ellipsoidWeight A θ.1) ^ 2
    have hinv := integral_sphereHomeomorph (signFlipEquiv i) F
    have hneg : (fun θ : Metric.sphere (0 : Euc n) 1 =>
        F (sphereHomeomorph (signFlipEquiv i) θ)) = fun θ => -F θ := by
      ext θ
      simp only [F, sphereHomeomorph_coe, hHsq_eq]
      have hH_inv :
          ∑ k : Fin n, (Q k)⁻¹ * (signFlipEquiv i θ.1 k) ^ 2 =
            ∑ k : Fin n, (Q k)⁻¹ * (θ.1 k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [signFlipEquiv_apply]
        split_ifs <;> ring
      rw [hH_inv, signFlipEquiv_apply, signFlipEquiv_apply, if_pos rfl, if_neg hij.symm]
      ring
    rw [hneg, integral_neg] at hinv
    dsimp only [F] at hinv
    linarith
  have hpot_quad :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          matQuad (B - Bζ') θ.1 * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) =
        (Psqrt * sphereVol n * h_gauss Q) * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) := by
    have hexp :
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
            matQuad (B - Bζ') θ.1 * (ellipsoidWeight A θ.1) ^ 2) =
          fun θ => ∑ i : Fin n, ∑ j : Fin n,
            (B - Bζ') i j * ((θ.1 i * θ.1 j) * (ellipsoidWeight A θ.1) ^ 2) := by
      ext θ
      unfold matQuad
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
          (B - Bζ') i j * ((θ.1 i * θ.1 j) * (ellipsoidWeight A θ.1) ^ 2)) (sphereMeas n) := by
      intro i j
      exact sphere_integrable (continuous_const.mul
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)).mul hHsq_cont))
    rw [hexp, integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_ij i j))]
    have hrow : ∀ i : Fin n,
        ∫ θ : Metric.sphere (0 : Euc n) 1,
            (∑ j : Fin n, (B - Bζ') i j * ((θ.1 i * θ.1 j) * (ellipsoidWeight A θ.1) ^ 2))
            ∂(sphereMeas n) =
          (Psqrt * sphereVol n * h_gauss Q) * (W_gauss Q i * (b i - ζ i)) := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ => hint_ij i j)]
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hdiag : (B - Bζ') i i = b i - ζ i := by
          simp [B, Matrix.diagonal_apply, hBζ_diag i]
        have hsq :
            ∫ θ : Metric.sphere (0 : Euc n) 1,
                (θ.1 i * θ.1 i) * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) =
              W_gauss Q i * (Psqrt * sphereVol n * h_gauss Q) := by
          have hcongr :
              (fun θ : Metric.sphere (0 : Euc n) 1 =>
                  (θ.1 i * θ.1 i) * (ellipsoidWeight A θ.1) ^ 2) =
                fun θ => (θ.1 i) ^ 2 * (∑ k : Fin n, (Q k)⁻¹ * (θ.1 k) ^ 2) ^ (-(((n : ℝ) - 2) / 2)) := by
            ext θ; rw [hHsq_eq, sq]
          rw [hcongr]
          exact sphere_ellipsoid_coord_sq_eq_W_gauss hn hQ_pos i
        rw [hdiag, hsq]; ring
      · intro j _ hji
        rw [integral_const_mul, hoff_diag i j hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow]
    rw [← Finset.mul_sum]
  -- Evaluate the full variational integral hrad
  have hkin_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight A θ.1))‖ ^ 2 ∂(sphereMeas n) =
        (Psqrt * sphereVol n * h_gauss Q) *
          (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2 *
            (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1)) := by
    simp_rw [hkin_pt]
    rw [integral_const_mul, integral_sub (sphere_integrable hdir_cont) (sphere_integrable hHsq_cont),
      hdir_eq, hZ_eq]
    field_simp [hh_pos.ne']
  have hpot_int :
      ∫ θ : Metric.sphere (0 : Euc n) 1,
          a' * (1 - 2 * matQuad (B - Bζ') θ.1) * (ellipsoidWeight A θ.1) ^ 2 ∂(sphereMeas n) =
        (Psqrt * sphereVol n * h_gauss Q) *
          (a' * (1 - 2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i))) := by
    have heq :
        (fun θ : Metric.sphere (0 : Euc n) 1 =>
            a' * (1 - 2 * matQuad (B - Bζ') θ.1) * (ellipsoidWeight A θ.1) ^ 2) =
          fun θ => a' * (ellipsoidWeight A θ.1) ^ 2 -
            (2 * a') * (matQuad (B - Bζ') θ.1 * (ellipsoidWeight A θ.1) ^ 2) := by
      ext θ; ring
    have hm_int : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        matQuad (B - Bζ') θ.1 * (ellipsoidWeight A θ.1) ^ 2) (sphereMeas n) :=
      sphere_integrable (((contDiff_matQuad (B - Bζ')).continuous.comp continuous_subtype_val).mul hHsq_cont)
    rw [heq, integral_sub ((sphere_integrable hHsq_cont).const_mul a') (hm_int.const_mul (2 * a')),
      integral_const_mul, integral_const_mul, hZ_eq, hpot_quad]
    ring
  have hkin_integrable : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      ‖projVec θ.1 (matMulEuc B (gradEllipsoidWeight A θ.1))‖ ^ 2) (sphereMeas n) := by
    have heq := funext hkin_pt
    rw [heq]
    have hsub : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
        (∑ i : Fin n, (Q i)⁻¹ ^ 2 * (θ.1 i) ^ 2) *
          (∑ i : Fin n, (Q i)⁻¹ * (θ.1 i) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) -
        (ellipsoidWeight A θ.1) ^ 2) (sphereMeas n) :=
      (sphere_integrable hdir_cont).sub (sphere_integrable hHsq_cont)
    exact hsub.const_mul _
  have hpot_integrable : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 =>
      a' * (1 - 2 * matQuad (B - Bζ') θ.1) * (ellipsoidWeight A θ.1) ^ 2) (sphereMeas n) :=
    sphere_integrable ((continuous_const.mul (continuous_const.sub
      (continuous_const.mul ((contDiff_matQuad (B - Bζ')).continuous.comp continuous_subtype_val)))).mul hHsq_cont)
  rw [integral_add hkin_integrable hpot_integrable, hkin_int, hpot_int, ← mul_add] at hrad
  have hdivZ :
      0 ≤ ((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2 *
          (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) +
        a' * (1 - 2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i)) :=
    nonneg_of_mul_nonneg_right hrad hZ_pos
  -- Multiply by z^2 / n > 0 to get u * z * (2 * ∑ W_i (b_i - ζ_i) - 1) ≤ N * (s / q)^2 * (...)
  have hmul := mul_nonneg (by positivity : 0 ≤ z ^ 2 / (n : ℝ)) hdivZ
  have hL_eq : z ^ 2 / (n : ℝ) * a' = u * z := by
    simp only [u, z, d]; field_simp [hn_pos.ne', hd.ne']
  have hR_eq : z ^ 2 / (n : ℝ) * (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2) = N * (s / q) ^ 2 := by
    simp only [N]; field_simp [hn_pos.ne', hq0.ne', hz_pos.ne']
  have hdist :
      0 ≤ (z ^ 2 / (n : ℝ) * (((n : ℝ) - 2) ^ 2 / 4 * (s / (q * z)) ^ 2)) *
            (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) +
          (z ^ 2 / (n : ℝ) * a') * (1 - 2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i)) := by
    linarith only [hmul]
  rw [hL_eq, hR_eq] at hdist
  linarith only [hdist]

end MSS251.Thresh74

/-
Copyright (c) 2026–now the author.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.PointwiseFourier
public import MSS251.Defs.Thresh74Gauss
import MSS251.Proofs.Thresh74Bridge1
import MSS251.Proofs.Thresh74Bridge2
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# MSS251.Proofs.Thresh74

Proof of Theorem 7.1 Part 2 pointwise core (`ss:thm:closed`, `scalar_stability.tex:17–23`,
`§7.4–§7.5`): `74 ≤ n` and `(1/2) φ (n φ - a) < Nsq` at any `B ≥ 0, B_ζ ≤ 0` pointwise
critical point.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251.Thresh74

/-! ### Auxiliary algebraic polynomial definition -/

private noncomputable def polyP (w t : ℝ) : ℝ :=
  (1 + t) * (1 / 8 + 2 * t)
    + (4 / 75) * (1 - w) * ((7 / 16) * (1 + 1 / w) - t) * (1 + t) ^ 2
    - t * ((1973 / 100) * w * (1 - w) / (1 + w)) * (1 - (53 / 2000) * ((1 - w) / 2 + t))

/-! ### Elementary finite-sum helpers -/

private lemma double_sum_mul {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, a i * b j) = (∑ i : Fin n, a i) * (∑ j : Fin n, b j) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma finset_cauchy_schwarz {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) := by
  set A : ℝ := ∑ i : Fin n, u i ^ 2
  set B : ℝ := ∑ i : Fin n, u i * v i
  set C : ℝ := ∑ i : Fin n, v i ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h0 : 0 ≤ ∑ i : Fin n, (t * u i - v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin n, (t * u i - v i) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      calc ∑ i : Fin n, (t * u i - v i) ^ 2
          = ∑ i : Fin n, (t ^ 2 * u i ^ 2 - 2 * t * (u i * v i) + v i ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = t ^ 2 * A - 2 * t * B + C := by
              simp only [A, B, C, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hA : A = 0
  · have hu0 : ∀ i : Fin n, u i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp hA i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hB : B = 0 := Finset.sum_eq_zero fun i _ => by simp [hu0 i]
    rw [hA, hB]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp
      ring
    rw [hsimp] at hq
    have h1 : B ^ 2 / A ≤ C := by linarith
    have h2 : B ^ 2 ≤ C * A := (div_le_iff₀ hA_pos).mp h1
    linarith

private lemma finset_weighted_cov_nonneg {n : ℕ} (μ f g : Fin n → ℝ)
    (hμ : ∀ i, 0 ≤ μ i)
    (hmono : ∀ i j, 0 ≤ (f i - f j) * (g i - g j))
    (hg0 : ∑ i : Fin n, μ i * g i = 0) :
    0 ≤ ∑ i : Fin n, μ i * f i * g i := by
  have hS : 0 ≤ ∑ i : Fin n, μ i := Finset.sum_nonneg fun i _ => hμ i
  by_cases hS0 : ∑ i : Fin n, μ i = 0
  · have hμ0 : ∀ i : Fin n, μ i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hμ j)).mp hS0 i (Finset.mem_univ i)
    simp [hμ0]
  · have hSpos : 0 < ∑ i : Fin n, μ i := lt_of_le_of_ne hS (Ne.symm hS0)
    have hdouble :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, μ i * μ j * ((f i - f j) * (g i - g j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hμ i) (hμ j)) (hmono i j)
    have hid :
        (∑ i : Fin n, ∑ j : Fin n, μ i * μ j * ((f i - f j) * (g i - g j))) =
          2 * (∑ j : Fin n, μ j) * (∑ i : Fin n, μ i * f i * g i) -
            2 * (∑ i : Fin n, μ i * f i) * (∑ j : Fin n, μ j * g j) := by
      calc ∑ i : Fin n, ∑ j : Fin n, μ i * μ j * ((f i - f j) * (g i - g j))
          = ∑ i : Fin n, ∑ j : Fin n,
              ((μ i * f i * g i) * μ j - (μ i * f i) * (μ j * g j) -
                (μ i * g i) * (μ j * f j) + μ i * (μ j * f j * g j)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, (μ i * f i * g i) * μ j) -
              (∑ i : Fin n, ∑ j : Fin n, (μ i * f i) * (μ j * g j)) -
              (∑ i : Fin n, ∑ j : Fin n, (μ i * g i) * (μ j * f j)) +
              (∑ i : Fin n, ∑ j : Fin n, μ i * (μ j * f j * g j)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, μ i * f i * g i) * (∑ j : Fin n, μ j) -
              (∑ i : Fin n, μ i * f i) * (∑ j : Fin n, μ j * g j) -
              (∑ i : Fin n, μ i * g i) * (∑ j : Fin n, μ j * f j) +
              (∑ i : Fin n, μ i) * (∑ j : Fin n, μ j * f j * g j) := by
              rw [double_sum_mul, double_sum_mul, double_sum_mul, double_sum_mul]
        _ = 2 * (∑ j : Fin n, μ j) * (∑ i : Fin n, μ i * f i * g i) -
              2 * (∑ i : Fin n, μ i * f i) * (∑ j : Fin n, μ j * g j) := by ring
    rw [hid, hg0] at hdouble
    nlinarith

/-! ### Step 1: Dimension `n ≥ 3`, positivity of `tr B`, and nonscalar `T` -/

private lemma step1_n_ge_3_and_nonscalar
    {n : ℕ} (hn : 2 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b : Fin n → ℝ} (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hhardy : 4 * ((n : ℝ) + 2) * a' ≤
      ((n : ℝ) - 2) ^ 2 * (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ))) :
    3 ≤ n ∧
    0 < (n : ℝ) - a' ∧
    0 < ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2 := by
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos_lhs : 0 < 4 * ((n : ℝ) + 2) * a' := by positivity
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn_eq : n = 2 := by omega
    subst hn_eq
    norm_num at hhardy
    linarith
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hvar_pos : 0 < ∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ) := by
    have hsq_pos : 0 < ((n : ℝ) - 2) ^ 2 := by nlinarith
    nlinarith
  have hd_nonneg : 0 ≤ (n : ℝ) - a' := by
    rw [← htrB]
    exact Finset.sum_nonneg fun i _ => hb_nonneg i
  have hd_pos : 0 < (n : ℝ) - a' := by
    by_contra hle
    have hd0 : (n : ℝ) - a' = 0 := le_antisymm (not_lt.mp hle) hd_nonneg
    have hsum0 : ∑ i : Fin n, b i = 0 := htrB.trans hd0
    have hb0 : ∀ i : Fin n, b i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb_nonneg j)).mp hsum0 i (Finset.mem_univ i)
    have hsq0 : ∑ i : Fin n, b i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hb0 i]
    rw [hsq0, hd0] at hvar_pos
    norm_num at hvar_pos
  have hTvar :
      ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2 =
        ((n : ℝ) / ((n : ℝ) - a')) ^ 2 *
          (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ)) := by
    set d : ℝ := (n : ℝ) - a'
    set z : ℝ := (n : ℝ) / d
    have hzd : z * d = (n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd_pos)
    calc ∑ i : Fin n, (z * b i - 1) ^ 2
        = ∑ i : Fin n, (z ^ 2 * b i ^ 2 - 2 * z * b i + 1) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = z ^ 2 * (∑ i : Fin n, b i ^ 2) - 2 * z * (∑ i : Fin n, b i) + (n : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) := by
            rw [htrB]
            change z ^ 2 * (∑ i : Fin n, b i ^ 2) - 2 * z * d + (n : ℝ) =
              z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ))
            have hn0 : (n : ℝ) ≠ 0 := by linarith
            have hd0 : d ≠ 0 := ne_of_gt hd_pos
            simp only [z]
            field_simp
            ring
  refine ⟨hn3, hd_pos, ?_⟩
  rw [hTvar]
  exact mul_pos (sq_pos_of_pos (div_pos (by linarith) hd_pos)) hvar_pos

/-! ### Step 3: Properties of `y_fn`, eq. (7.13), `u ≥ 1`, polynomial `P > 0`, and `74 ≤ n` -/

private lemma y_fn_props {n : ℕ} (hn : 3 ≤ n) {T : Fin n → ℝ}
    (hT_nonneg : ∀ i, 0 ≤ T i) (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    (hT_nonconst : 0 < ∑ i : Fin n, (T i - 1) ^ 2) :
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 → 0 < y_fn T lam) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      (∑ i : Fin n, ((1 - q) + q * T i)⁻¹) / (n : ℝ) =
        1 + q * (q * y_fn T q) / ((1 - q) * (1 + q * y_fn T q))) ∧
    (∀ l1 l2 : ℝ, 0 ≤ l1 → l1 ≤ l2 → l2 < 1 → y_fn T l2 ≤ y_fn T l1) ∧
    (∀ a b : ℝ, 0 ≤ a → b < 1 → ContinuousOn (y_fn T) (Set.Icc a b)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hD_sum : ∑ i : Fin n, (T i - 1) = 0 := by
    simp [Finset.sum_sub_distrib, hT_sum]
  have hdenom_pos : ∀ lam : ℝ, 0 ≤ lam → lam < 1 → ∀ i : Fin n, 0 < 1 + lam * (T i - 1) := by
    intro lam hl0 hl1 i
    nlinarith [hT_nonneg i]
  have hsum_denom_pos :
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 → 0 < ∑ i : Fin n, T i / (1 + lam * (T i - 1)) := by
    intro lam hl0 hl1
    by_contra hle
    push_neg at hle
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ T i / (1 + lam * (T i - 1)) :=
      fun i _ => div_nonneg (hT_nonneg i) (le_of_lt (hdenom_pos lam hl0 hl1 i))
    have h0 : ∑ i : Fin n, T i / (1 + lam * (T i - 1)) = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnn)
    have hall : ∀ i : Fin n, T i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
      exact (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt (hdenom_pos lam hl0 hl1 i))
    have hsum0 : ∑ i : Fin n, T i = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  have hV_pos :
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 → 0 < ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) := by
    intro lam hl0 hl1
    by_contra hle
    push_neg at hle
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (T i - 1) ^ 2 / (1 + lam * (T i - 1)) :=
      fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hdenom_pos lam hl0 hl1 i))
    have h0 : ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnn)
    have hall : ∀ i : Fin n, (T i - 1) ^ 2 = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
      exact (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt (hdenom_pos lam hl0 hl1 i))
    have hsum0 : ∑ i : Fin n, (T i - 1) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  have hnum_eq :
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        (∑ i : Fin n, T i * (T i - 1) / (1 + lam * (T i - 1))) =
          (1 - lam) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) := by
    intro lam hl0 hl1
    calc ∑ i : Fin n, T i * (T i - 1) / (1 + lam * (T i - 1))
        = ∑ i : Fin n, ((T i - 1) + (1 - lam) * ((T i - 1) ^ 2 / (1 + lam * (T i - 1)))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hd := ne_of_gt (hdenom_pos lam hl0 hl1 i)
            apply mul_right_cancel₀ hd
            rw [div_mul_cancel₀ _ hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
            ring
      _ = (∑ i : Fin n, (T i - 1)) +
            (1 - lam) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - lam) * ∑ i : Fin n, (T i - 1) ^ 2 / (1 + lam * (T i - 1)) := by
            rw [hD_sum, zero_add]
  have hy_pos : ∀ lam : ℝ, 0 ≤ lam → lam < 1 → 0 < y_fn T lam := by
    intro lam hl0 hl1
    unfold y_fn
    rw [hnum_eq lam hl0 hl1]
    exact div_pos (mul_pos (by linarith) (hV_pos lam hl0 hl1)) (hsum_denom_pos lam hl0 hl1)
  have hinv_eq :
      ∀ q : ℝ, 0 < q → q < 1 →
        (∑ i : Fin n, ((1 - q) + q * T i)⁻¹) / (n : ℝ) =
          1 + q * (q * y_fn T q) / ((1 - q) * (1 + q * y_fn T q)) := by
    intro q hq0 hq1
    set s : ℝ := 1 - q
    set V : ℝ := (∑ i : Fin n, (T i - 1) ^ 2 / (1 + q * (T i - 1))) / (n : ℝ)
    have hs0 : 0 < s := by linarith
    have hD_div :
        ∑ i : Fin n, (T i - 1) / (1 + q * (T i - 1)) = -q * ((n : ℝ) * V) := by
      have h1 :
          ∑ i : Fin n, (T i - 1) / (1 + q * (T i - 1)) =
            ∑ i : Fin n, ((T i - 1) - q * ((T i - 1) ^ 2 / (1 + q * (T i - 1)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd := ne_of_gt (hdenom_pos q (le_of_lt hq0) hq1 i)
        apply mul_right_cancel₀ hd
        rw [div_mul_cancel₀ _ hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hD_sum, zero_sub]
      simp only [V]
      rw [mul_div_cancel₀ _ hn0]
      ring
    have hden_eq : ∑ i : Fin n, T i / (1 + q * (T i - 1)) = (n : ℝ) * (1 - q * s * V) := by
      have h1 :
          ∑ i : Fin n, T i / (1 + q * (T i - 1)) =
            ∑ i : Fin n, (1 + s * ((T i - 1) / (1 + q * (T i - 1)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd := ne_of_gt (hdenom_pos q (le_of_lt hq0) hq1 i)
        apply mul_right_cancel₀ hd
        rw [div_mul_cancel₀ _ hd, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
        simp only [s]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hD_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have h1m_pos : 0 < 1 - q * s * V := by
      have hdp := hsum_denom_pos q (le_of_lt hq0) hq1
      rw [hden_eq] at hdp
      nlinarith
    have hy_eq : y_fn T q = s * V / (1 - q * s * V) := by
      unfold y_fn
      rw [hnum_eq q (le_of_lt hq0) hq1, hden_eq]
      have hV_sum : ∑ i : Fin n, (T i - 1) ^ 2 / (1 + q * (T i - 1)) = (n : ℝ) * V := by
        simp only [V]
        exact (mul_div_cancel₀ _ hn0).symm
      rw [hV_sum]
      have h1m0 : 1 - q * s * V ≠ 0 := ne_of_gt h1m_pos
      have hden0 : (n : ℝ) * (1 - q * s * V) ≠ 0 := mul_ne_zero hn0 h1m0
      rw [div_eq_div_iff hden0 h1m0]
      simp only [s]
      ring
    have hsum_inv : ∑ i : Fin n, (s + q * T i)⁻¹ = (n : ℝ) * (1 + q ^ 2 * V) := by
      have h1 :
          ∑ i : Fin n, (s + q * T i)⁻¹ =
            ∑ i : Fin n, (1 - q * ((T i - 1) / (1 + q * (T i - 1)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd := ne_of_gt (hdenom_pos q (le_of_lt hq0) hq1 i)
        have hsq : s + q * T i = 1 + q * (T i - 1) := by simp only [s]; ring
        rw [hsq]
        apply mul_right_cancel₀ hd
        rw [inv_mul_cancel₀ hd, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hD_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    change (∑ i : Fin n, (s + q * T i)⁻¹) / (n : ℝ) =
      1 + q * (q * y_fn T q) / (s * (1 + q * y_fn T q))
    rw [hsum_inv, hy_eq]
    have h1m0 : 1 - q * s * V ≠ 0 := ne_of_gt h1m_pos
    have h1pt : 1 + q * (s * V / (1 - q * s * V)) = 1 / (1 - q * s * V) := by
      field_simp [h1m0]; ring
    rw [h1pt]
    have hsne : s ≠ 0 := ne_of_gt hs0
    have hL : (n : ℝ) * (1 + q ^ 2 * V) / (n : ℝ) = 1 + q ^ 2 * V := by
      calc (n : ℝ) * (1 + q ^ 2 * V) / (n : ℝ)
          = (1 + q ^ 2 * V) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = 1 + q ^ 2 * V := by rw [div_self hn0, mul_one]
    rw [hL]
    have hR : q * (q * (s * V / (1 - q * s * V))) / (s * (1 / (1 - q * s * V))) = q ^ 2 * V := by
      have hden : s * (1 / (1 - q * s * V)) ≠ 0 :=
        mul_ne_zero hsne (div_ne_zero one_ne_zero h1m0)
      rw [div_eq_iff hden]
      apply mul_right_cancel₀ h1m0
      calc q * (q * (s * V / (1 - q * s * V))) * (1 - q * s * V)
          = q ^ 2 * (s * V / (1 - q * s * V) * (1 - q * s * V)) := by ring
        _ = q ^ 2 * (s * V) := by rw [div_mul_cancel₀ _ h1m0]
        _ = q ^ 2 * V * s * 1 := by ring
        _ = q ^ 2 * V * s * (1 / (1 - q * s * V) * (1 - q * s * V)) := by
              rw [div_mul_cancel₀ _ h1m0]
        _ = q ^ 2 * V * (s * (1 / (1 - q * s * V))) * (1 - q * s * V) := by ring
    rw [hR]
  have hy_anti : ∀ l1 l2 : ℝ, 0 ≤ l1 → l1 ≤ l2 → l2 < 1 → y_fn T l2 ≤ y_fn T l1 := by
    intro l1 l2 hl1 hl12 hl2
    have hl1_lt : l1 < 1 := lt_of_le_of_lt hl12 hl2
    have hl2_nn : 0 ≤ l2 := le_trans hl1 hl12
    set p1 : Fin n → ℝ := fun i => T i / (1 + l1 * (T i - 1))
    set p2 : Fin n → ℝ := fun i => T i / (1 + l2 * (T i - 1))
    have hS1 : 0 < ∑ i : Fin n, p1 i := hsum_denom_pos l1 hl1 hl1_lt
    have hS2 : 0 < ∑ i : Fin n, p2 i := hsum_denom_pos l2 hl2_nn hl2
    have hnum1 : ∑ i : Fin n, T i * (T i - 1) / (1 + l1 * (T i - 1)) =
        ∑ i : Fin n, p1 i * (T i - 1) :=
      Finset.sum_congr rfl fun i _ => by simp only [p1]; ring
    have hnum2 : ∑ i : Fin n, T i * (T i - 1) / (1 + l2 * (T i - 1)) =
        ∑ i : Fin n, p2 i * (T i - 1) :=
      Finset.sum_congr rfl fun i _ => by simp only [p2]; ring
    unfold y_fn
    rw [hnum1, hnum2, div_le_div_iff₀ hS2 hS1]
    have hdouble :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          (p1 i * p2 j - p2 i * p1 j) * ((T i - 1) - (T j - 1)) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have hd1i := hdenom_pos l1 hl1 hl1_lt i
      have hd2i := hdenom_pos l2 hl2_nn hl2 i
      have hd1j := hdenom_pos l1 hl1 hl1_lt j
      have hd2j := hdenom_pos l2 hl2_nn hl2 j
      have hterm :
          (p1 i * p2 j - p2 i * p1 j) * ((T i - 1) - (T j - 1)) =
            (l2 - l1) * T i * T j * ((T i - 1) - (T j - 1)) ^ 2 /
              ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1))) := by
        simp only [p1, p2]
        have hd1i' := ne_of_gt hd1i
        have hd2i' := ne_of_gt hd2i
        have hd1j' := ne_of_gt hd1j
        have hd2j' := ne_of_gt hd2j
        have hprod : (1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
            (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hd1i' hd2j') hd2i') hd1j'
        rw [eq_div_iff hprod]
        have hA : T i / (1 + l1 * (T i - 1)) * (T j / (1 + l2 * (T j - 1))) *
            ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
              (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1))) =
            T i * T j * (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)) := by
          calc T i / (1 + l1 * (T i - 1)) * (T j / (1 + l2 * (T j - 1))) *
                ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                  (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)))
              = (T i / (1 + l1 * (T i - 1)) * (1 + l1 * (T i - 1))) *
                (T j / (1 + l2 * (T j - 1)) * (1 + l2 * (T j - 1))) *
                (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)) := by ring
            _ = T i * T j * (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)) := by
                rw [div_mul_cancel₀ _ hd1i', div_mul_cancel₀ _ hd2j']
        have hB : T i / (1 + l2 * (T i - 1)) * (T j / (1 + l1 * (T j - 1))) *
            ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
              (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1))) =
            T i * T j * (1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) := by
          calc T i / (1 + l2 * (T i - 1)) * (T j / (1 + l1 * (T j - 1))) *
                ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                  (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)))
              = (T i / (1 + l2 * (T i - 1)) * (1 + l2 * (T i - 1))) *
                (T j / (1 + l1 * (T j - 1)) * (1 + l1 * (T j - 1))) *
                (1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) := by ring
            _ = T i * T j * (1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) := by
                rw [div_mul_cancel₀ _ hd2i', div_mul_cancel₀ _ hd1j']
        calc (T i / (1 + l1 * (T i - 1)) * (T j / (1 + l2 * (T j - 1))) -
                T i / (1 + l2 * (T i - 1)) * (T j / (1 + l1 * (T j - 1)))) *
                ((T i - 1) - (T j - 1)) *
              ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)))
            = (T i / (1 + l1 * (T i - 1)) * (T j / (1 + l2 * (T j - 1))) *
                ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                  (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1))) -
              T i / (1 + l2 * (T i - 1)) * (T j / (1 + l1 * (T j - 1))) *
                ((1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1)) *
                  (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)))) *
                ((T i - 1) - (T j - 1)) := by ring
          _ = (T i * T j * (1 + l2 * (T i - 1)) * (1 + l1 * (T j - 1)) -
                T i * T j * (1 + l1 * (T i - 1)) * (1 + l2 * (T j - 1))) *
                ((T i - 1) - (T j - 1)) := by rw [hA, hB]
          _ = (l2 - l1) * T i * T j * ((T i - 1) - (T j - 1)) ^ 2 := by ring
      rw [hterm]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (hT_nonneg i)) (hT_nonneg j))
          (sq_nonneg _))
        (le_of_lt (mul_pos (mul_pos (mul_pos hd1i hd2j) hd2i) hd1j))
    have hid :
        (∑ i : Fin n, ∑ j : Fin n, (p1 i * p2 j - p2 i * p1 j) * ((T i - 1) - (T j - 1))) =
          2 * ((∑ i : Fin n, p1 i * (T i - 1)) * (∑ j : Fin n, p2 j) -
            (∑ i : Fin n, p2 i * (T i - 1)) * (∑ j : Fin n, p1 j)) := by
      calc ∑ i : Fin n, ∑ j : Fin n, (p1 i * p2 j - p2 i * p1 j) * ((T i - 1) - (T j - 1))
          = ∑ i : Fin n, ∑ j : Fin n,
              ((p1 i * (T i - 1)) * p2 j - p1 i * (p2 j * (T j - 1)) -
                (p2 i * (T i - 1)) * p1 j + p2 i * (p1 j * (T j - 1))) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, (p1 i * (T i - 1)) * p2 j) -
              (∑ i : Fin n, ∑ j : Fin n, p1 i * (p2 j * (T j - 1))) -
              (∑ i : Fin n, ∑ j : Fin n, (p2 i * (T i - 1)) * p1 j) +
              (∑ i : Fin n, ∑ j : Fin n, p2 i * (p1 j * (T j - 1))) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, p1 i * (T i - 1)) * (∑ j : Fin n, p2 j) -
              (∑ i : Fin n, p1 i) * (∑ j : Fin n, p2 j * (T j - 1)) -
              (∑ i : Fin n, p2 i * (T i - 1)) * (∑ j : Fin n, p1 j) +
              (∑ i : Fin n, p2 i) * (∑ j : Fin n, p1 j * (T j - 1)) := by
              rw [double_sum_mul, double_sum_mul, double_sum_mul, double_sum_mul]
        _ = 2 * ((∑ i : Fin n, p1 i * (T i - 1)) * (∑ j : Fin n, p2 j) -
              (∑ i : Fin n, p2 i * (T i - 1)) * (∑ j : Fin n, p1 j)) := by ring
    linarith
  have hy_cont : ∀ a b : ℝ, 0 ≤ a → b < 1 → ContinuousOn (y_fn T) (Set.Icc a b) := by
    intro a b ha hb
    unfold y_fn
    apply ContinuousOn.div
    · apply continuousOn_finset_sum
      intro i _
      exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun x hx => ne_of_gt (hdenom_pos x (le_trans ha hx.1) (lt_of_le_of_lt hx.2 hb) i))
    · apply continuousOn_finset_sum
      intro i _
      exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun x hx => ne_of_gt (hdenom_pos x (le_trans ha hx.1) (lt_of_le_of_lt hx.2 hb) i))
    · intro x hx
      exact ne_of_gt (hsum_denom_pos x (le_trans ha hx.1) (lt_of_le_of_lt hx.2 hb))
  exact ⟨hy_pos, hinv_eq, hy_anti, hy_cont⟩

private lemma step3_eq_7_13
    {n : ℕ} (hn : 3 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b ζ : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hζ_neg : ∀ i, ζ i ≤ 0)
    (hζ_sum : ∑ i : Fin n, ζ i = -a')
    (hBζ_diag : ∀ i, Bζ' i i = ζ i)
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ')
    (hd : 0 < (n : ℝ) - a')
    (hT_nonconst : 0 < ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let d := (n : ℝ) - a'
    let z := (n : ℝ) / d
    let u := a' / d
    let T := fun i => z * b i
    let s := 1 - q
    let t := q * y_fn T q
    let ν := (n : ℝ) / 2
    let N := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
    ∃ j : ℝ,
      0 ≤ j ∧ j ≤ 1 ∧
      (t ≤ q → (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j) ∧
      (1 + t) * (1 + u - 2 * (1 - j) * (q * u - t)) ≤
        (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set d : ℝ := (n : ℝ) - a'
  set z : ℝ := (n : ℝ) / d
  set u : ℝ := a' / d
  set T : Fin n → ℝ := fun i => z * b i
  set s : ℝ := 1 - q
  set Q : Fin n → ℝ := fun i => s + q * T i
  set t : ℝ := q * y_fn T q
  set ν : ℝ := (n : ℝ) / 2
  set N : ℝ := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
  have hs0 : 0 < s := by linarith
  have hz_pos : 0 < z := div_pos (by linarith) hd
  have hu_pos : 0 < u := div_pos ha' hd
  have hz_eq : z = 1 + u := by
    have hd0 : d ≠ 0 := ne_of_gt hd
    apply mul_right_cancel₀ hd0
    simp only [z, u]
    rw [div_mul_cancel₀ _ hd0, add_mul, one_mul, div_mul_cancel₀ _ hd0]
    simp only [d]; ring
  have hT_nonneg : ∀ i, 0 ≤ T i := fun i => mul_nonneg (le_of_lt hz_pos) (hb_nonneg i)
  have hT_sum : ∑ i : Fin n, T i = (n : ℝ) := by
    simp only [T, ← Finset.mul_sum, htrB, z, d]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  obtain ⟨hy_pos, hinv_eq, _, _⟩ := y_fn_props hn hT_nonneg hT_sum hT_nonconst
  have ht_pos : 0 < t := mul_pos hq0 (hy_pos q (le_of_lt hq0) hq1)
  have h711 := step2_ellipsoidal_7_11 hn ha' hBζ_diag hfourier hb_nonneg htrB hd hq0 hq1
  change u * z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) ≤
      N * (s / q) ^ 2 * (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) at h711
  obtain ⟨j, hj0, hj1, hwm, hwp, hhinv, hj_lb⟩ :=
    step3_two_point_comparison hn hT_nonneg hT_sum hT_nonconst hq0 hq1
  change ∀ i, 1 - q * (1 - j) ≤ (n : ℝ) * W_gauss Q i at hwm
  change 1 + t * (1 - j) ≤ ∑ i : Fin n, W_gauss Q i * T i at hwp
  change (h_gauss Q)⁻¹ ≤ 1 - q * t * (1 - j) / (ν - 1) at hhinv
  change t ≤ q → (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j at hj_lb
  refine ⟨j, hj0, hj1, hj_lb, ?_⟩
  have hW_b : ∑ i : Fin n, W_gauss Q i * b i = (∑ i : Fin n, W_gauss Q i * T i) / z := by
    have h1 : ∑ i : Fin n, W_gauss Q i * T i = z * ∑ i : Fin n, W_gauss Q i * b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [T]; ring
    rw [h1]
    calc ∑ i : Fin n, W_gauss Q i * b i
        = (∑ i : Fin n, W_gauss Q i * b i) * (z / z) := by rw [div_self (ne_of_gt hz_pos), mul_one]
      _ = z * (∑ i : Fin n, W_gauss Q i * b i) / z := by ring
  have hW_ζ : (1 - q * (1 - j)) * (a' / (n : ℝ)) ≤ -∑ i : Fin n, W_gauss Q i * ζ i := by
    have h1 :
        ∑ i : Fin n, (1 - q * (1 - j)) * (-ζ i / (n : ℝ)) ≤
          ∑ i : Fin n, ((n : ℝ) * W_gauss Q i) * (-ζ i / (n : ℝ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hwm i) (div_nonneg (by linarith [hζ_neg i]) (by linarith))
    have hL :
        ∑ i : Fin n, (1 - q * (1 - j)) * (-ζ i / (n : ℝ)) =
          (1 - q * (1 - j)) * (a' / (n : ℝ)) := by
      rw [← Finset.mul_sum]
      have h2 : ∑ i : Fin n, -ζ i / (n : ℝ) = a' / (n : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, hζ_sum, neg_neg]
      rw [h2]
    have hR :
        ∑ i : Fin n, ((n : ℝ) * W_gauss Q i) * (-ζ i / (n : ℝ)) =
          -∑ i : Fin n, W_gauss Q i * ζ i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      calc ((n : ℝ) * W_gauss Q i) * (-ζ i / (n : ℝ))
          = -(W_gauss Q i * ζ i) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = -(W_gauss Q i * ζ i) := by rw [div_self hn0, mul_one]
    linarith
  have haz : z * (a' / (n : ℝ)) = u := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hd0 : d ≠ 0 := ne_of_gt hd
    simp only [z, u]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd0 hn0) hd0]
    ring
  have hLHS :
      u * (1 + u - 2 * (1 - j) * (q * u - t)) ≤
        u * z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) := by
    have hsplit :
        ∑ i : Fin n, W_gauss Q i * (b i - ζ i) =
          (∑ i : Fin n, W_gauss Q i * b i) + (-∑ i : Fin n, W_gauss Q i * ζ i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcore :
        1 + u - 2 * (1 - j) * (q * u - t) ≤
          z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) := by
      rw [hsplit, hW_b]
      have hmul1 : z * ((∑ i : Fin n, W_gauss Q i * T i) / z) =
          ∑ i : Fin n, W_gauss Q i * T i := mul_div_cancel₀ _ (ne_of_gt hz_pos)
      have hmul2 :
          (1 - q * (1 - j)) * u ≤ z * (-∑ i : Fin n, W_gauss Q i * ζ i) := by
        have := mul_le_mul_of_nonneg_left hW_ζ (le_of_lt hz_pos)
        calc (1 - q * (1 - j)) * u
            = (1 - q * (1 - j)) * (z * (a' / (n : ℝ))) := by rw [haz]
          _ = z * ((1 - q * (1 - j)) * (a' / (n : ℝ))) := by ring
          _ ≤ z * (-∑ i : Fin n, W_gauss Q i * ζ i) := this
      have hrew :
          z * (2 * ((∑ i : Fin n, W_gauss Q i * T i) / z + -∑ i : Fin n, W_gauss Q i * ζ i) - 1) =
            2 * (∑ i : Fin n, W_gauss Q i * T i) +
              2 * (z * (-∑ i : Fin n, W_gauss Q i * ζ i)) - z := by
        calc z * (2 * ((∑ i : Fin n, W_gauss Q i * T i) / z + -∑ i : Fin n, W_gauss Q i * ζ i) - 1)
            = 2 * (z * ((∑ i : Fin n, W_gauss Q i * T i) / z)) +
                2 * (z * (-∑ i : Fin n, W_gauss Q i * ζ i)) - z := by ring
          _ = 2 * (∑ i : Fin n, W_gauss Q i * T i) +
                2 * (z * (-∑ i : Fin n, W_gauss Q i * ζ i)) - z := by rw [hmul1]
      rw [hrew]
      linarith [hwp, hmul2, hz_eq,
        show 1 + u - 2 * (1 - j) * (q * u - t) =
          2 * (1 + t * (1 - j)) + 2 * ((1 - q * (1 - j)) * u) - (1 + u) by ring]
    have := mul_le_mul_of_nonneg_left hcore (le_of_lt hu_pos)
    linarith
  have hEinv : (∑ i : Fin n, (Q i)⁻¹) / (n : ℝ) = 1 + q * t / (s * (1 + t)) :=
    hinv_eq q hq0 hq1
  have hEinv_pos : 0 ≤ (∑ i : Fin n, (Q i)⁻¹) / (n : ℝ) := by
    rw [hEinv]
    positivity
  have hRHS :
      N * (s / q) ^ 2 * (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) ≤
        (N * s / (q * (1 + t))) * t * (1 - (1 - j) * (s + t) / (ν - 1)) := by
    have hstep1 :
        ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1 ≤
          (1 + q * t / (s * (1 + t))) * (1 - q * t * (1 - j) / (ν - 1)) - 1 := by
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left hhinv hEinv_pos
      rw [hEinv] at this ⊢
      linarith
    have hstep2 :
        (1 + q * t / (s * (1 + t))) * (1 - q * t * (1 - j) / (ν - 1)) - 1 =
          (q * t / (s * (1 + t))) * (1 - (1 - j) * (s + t) / (ν - 1)) := by
      have hν1 : ν - 1 ≠ 0 := by simp only [ν]; linarith
      have hs1t : s * (1 + t) ≠ 0 := mul_ne_zero (ne_of_gt hs0) (by linarith)
      apply mul_right_cancel₀ (mul_ne_zero hs1t hν1)
      have hL1 : (1 + q * t / (s * (1 + t))) * (s * (1 + t)) = s * (1 + t) + q * t := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hs1t]
      have hL2 : (1 - q * t * (1 - j) / (ν - 1)) * (ν - 1) = (ν - 1) - q * t * (1 - j) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hν1]
      have hR1 : (q * t / (s * (1 + t))) * (s * (1 + t)) = q * t := div_mul_cancel₀ _ hs1t
      have hR2 : (1 - (1 - j) * (s + t) / (ν - 1)) * (ν - 1) = (ν - 1) - (1 - j) * (s + t) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hν1]
      calc ((1 + q * t / (s * (1 + t))) * (1 - q * t * (1 - j) / (ν - 1)) - 1) *
              (s * (1 + t) * (ν - 1))
          = ((1 + q * t / (s * (1 + t))) * (s * (1 + t))) *
              ((1 - q * t * (1 - j) / (ν - 1)) * (ν - 1)) - s * (1 + t) * (ν - 1) := by ring
        _ = (s * (1 + t) + q * t) * ((ν - 1) - q * t * (1 - j)) - s * (1 + t) * (ν - 1) := by
              rw [hL1, hL2]
        _ = q * t * ((ν - 1) - (1 - j) * (s + t)) := by simp only [s]; ring
        _ = ((q * t / (s * (1 + t))) * (s * (1 + t))) *
              ((1 - (1 - j) * (s + t) / (ν - 1)) * (ν - 1)) := by rw [hR1, hR2]
        _ = (q * t / (s * (1 + t))) * (1 - (1 - j) * (s + t) / (ν - 1)) *
              (s * (1 + t) * (ν - 1)) := by ring
    have hNnn : 0 ≤ N * (s / q) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hstep1.trans_eq hstep2) hNnn
    have hrew :
        N * (s / q) ^ 2 * ((q * t / (s * (1 + t))) * (1 - (1 - j) * (s + t) / (ν - 1))) =
          (N * s / (q * (1 + t))) * t * (1 - (1 - j) * (s + t) / (ν - 1)) := by
      have h1 : N * (s / q) ^ 2 * (q * t / (s * (1 + t))) = (N * s / (q * (1 + t))) * t := by
        have ht1_ne : 1 + t ≠ 0 := by linarith
        field_simp [hq0.ne', hs0.ne', ht1_ne]
      rw [← mul_assoc, h1]
    linarith
  have hcomb :
      u * (1 + u - 2 * (1 - j) * (q * u - t)) ≤
        (N * s / (q * (1 + t))) * t * (1 - (1 - j) * (s + t) / (ν - 1)) :=
    le_trans hLHS (le_trans h711 hRHS)
  have h1t_nn : 0 ≤ 1 + t := by linarith
  have hmul_1t := mul_le_mul_of_nonneg_left hcomb (div_nonneg h1t_nn (le_of_lt hu_pos))
  have hL_eq :
      ((1 + t) / u) * (u * (1 + u - 2 * (1 - j) * (q * u - t))) =
        (1 + t) * (1 + u - 2 * (1 - j) * (q * u - t)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hu_pos)]
  have hR_eq :
      ((1 + t) / u) * ((N * s / (q * (1 + t))) * t * (1 - (1 - j) * (s + t) / (ν - 1))) =
        (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1)) := by
    have h1 : ((1 + t) / u) * (N * s / (q * (1 + t))) = N * s / (q * u) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [← mul_assoc, ← mul_assoc, h1]
  linarith

private lemma step3_u_ge_one
    {n : ℕ} (hn : 3 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b ζ : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hζ_neg : ∀ i, ζ i ≤ 0)
    (hζ_sum : ∑ i : Fin n, ζ i = -a')
    (hBζ_diag : ∀ i, Bζ' i i = ζ i)
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ')
    (hd : 0 < (n : ℝ) - a')
    (hT_nonconst : 0 < ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2) :
    1 ≤ a' / ((n : ℝ) - a') := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set d : ℝ := (n : ℝ) - a'
  set z : ℝ := (n : ℝ) / d
  set u : ℝ := a' / d
  set T : Fin n → ℝ := fun i => z * b i
  set N : ℝ := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
  have hz_pos : 0 < z := div_pos (by linarith) hd
  have hu_pos : 0 < u := div_pos ha' hd
  have hN_nonneg : 0 ≤ N := by positivity
  have hT_nonneg : ∀ i, 0 ≤ T i := fun i => mul_nonneg (le_of_lt hz_pos) (hb_nonneg i)
  have hT_sum : ∑ i : Fin n, T i = (n : ℝ) := by
    simp only [T, ← Finset.mul_sum, htrB, z, d]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  obtain ⟨hy_pos, _, hy_anti, _⟩ := y_fn_props hn hT_nonneg hT_sum hT_nonconst
  have hy0_pos : 0 < y_fn T 0 := hy_pos 0 le_rfl (by norm_num)
  by_contra hlt
  push_neg at hlt
  set δ : ℝ := min (1 / 2) ((1 - u) * u / (4 * N * y_fn T 0 + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos (by linarith) hu_pos) (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_bound : δ ≤ (1 - u) * u / (4 * N * y_fn T 0 + 1) := min_le_right _ _
  set q : ℝ := 1 - δ
  have hq_ge : 1 / 2 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨j, hj0, hj1, _, h713⟩ :=
    step3_eq_7_13 hn ha' hb_nonneg htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst hq0 hq1
  set t : ℝ := q * y_fn T q
  change (1 + t) * (1 + u - 2 * (1 - j) * (q * u - t)) ≤
      (N * (1 - q) / (q * u)) * t * (1 - (1 - j) * ((1 - q) + t) / ((n : ℝ) / 2 - 1)) at h713
  have ht_pos : 0 < t := mul_pos hq0 (hy_pos q (le_of_lt hq0) hq1)
  have ht_le : t ≤ y_fn T 0 := by
    have h1 : y_fn T q ≤ y_fn T 0 := hy_anti 0 q le_rfl (le_of_lt hq0) hq1
    nlinarith
  have hLHS : 1 - u < (1 + t) * (1 + u - 2 * (1 - j) * (q * u - t)) := by
    have hinner : 1 - u < 1 + u - 2 * (1 - j) * (q * u - t) := by
      by_cases hqu : t ≤ q * u
      · have h1 : (1 - j) * (q * u - t) ≤ 1 * (q * u - t) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : q * u < u := by nlinarith
        linarith
      · have h1 : (1 - j) * (q * u - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
    nlinarith
  have hRHS :
      (N * (1 - q) / (q * u)) * t * (1 - (1 - j) * ((1 - q) + t) / ((n : ℝ) / 2 - 1)) ≤
        (N * δ / ((1 / 2) * u)) * y_fn T 0 := by
    have hfac : 1 - (1 - j) * ((1 - q) + t) / ((n : ℝ) / 2 - 1) ≤ 1 := by
      have : 0 ≤ (1 - j) * ((1 - q) + t) / ((n : ℝ) / 2 - 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hNsq_nn : 0 ≤ N * (1 - q) / (q * u) := by positivity
    have h1 :
        (N * (1 - q) / (q * u)) * t * (1 - (1 - j) * ((1 - q) + t) / ((n : ℝ) / 2 - 1)) ≤
          (N * (1 - q) / (q * u)) * t := by
      nlinarith [mul_nonneg hNsq_nn (le_of_lt ht_pos)]
    have h2 : N * (1 - q) / (q * u) ≤ N * δ / ((1 / 2) * u) := by
      have h1q : 1 - q = δ := by simp only [q]; ring
      rw [h1q]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h3 : (N * (1 - q) / (q * u)) * t ≤ (N * δ / ((1 / 2) * u)) * y_fn T 0 :=
      mul_le_mul h2 ht_le (le_of_lt ht_pos) (by positivity)
    linarith
  have hRHS_lt : (N * δ / ((1 / 2) * u)) * y_fn T 0 < 1 - u := by
    have hden_pos : 0 < 4 * N * y_fn T 0 + 1 := by positivity
    have hmul : δ * (4 * N * y_fn T 0 + 1) ≤ (1 - u) * u :=
      (le_div_iff₀ hden_pos).mp hδ_le_bound
    have hrew : (N * δ / ((1 / 2) * u)) * y_fn T 0 = (2 * N * y_fn T 0 * δ) / u := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (ne_of_gt hu_pos)]
      ring
    rw [hrew, div_lt_iff₀ hu_pos]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
private lemma step3_poly_P_pos {w t : ℝ}
    (hw1 : 1 / 4 ≤ w) (hw2 : w ≤ 7 / 8)
    (ht1 : 1 / 10 ≤ t) (ht2 : t ≤ 13 / 25) :
    0 < polyP w t := by
  have hw0 : 0 < w := by linarith
  have hw1p : 0 < 1 + w := by linarith
  set w0 : ℝ := 11 / 25
  set δ : ℝ := w - w0
  set a_t : ℝ := 1 - (53 / 2000) * t
  set b_c : ℝ := 53 / 4000
  set f : ℝ :=
    (1 + t) * (1 / 8 + 2 * t)
      + (4 / 75) * (1 + t) ^ 2 * ((7 / 16) * (504 / 275) - (14 / 25) * t)
      - (1973 / 100) * t * (a_t * (77 / 450) - b_c * (539 / 5625))
  set h : ℝ :=
    (4 / 75) * (1 + t) ^ 2 * (t - (7 / 16) * (746 / 121))
      - (1973 / 100) * t * (a_t * (-23 / 648) - b_c * (-1547 / 8100))
  set Q2 : ℝ :=
    (7 / 300) * (1 + t) ^ 2 / (w * w0 ^ 2)
      + (1973 / 100) * t * ((2 * a_t - 4 * b_c) / ((1 + w) * (36 / 25) ^ 2) + b_c)
  have hdecomp : polyP w t = f + h * δ + Q2 * δ ^ 2 := by
    have hwne : w ≠ 0 := ne_of_gt hw0
    have hw1ne : 1 + w ≠ 0 := ne_of_gt hw1p
    have h1 : (1 - w) * (1 + 1 / w) = 504 / 275 - (746 / 121) * δ + δ ^ 2 / (w * w0 ^ 2) := by
      apply mul_right_cancel₀ hwne
      have hL : (1 - w) * (1 + 1 / w) * w = 1 - w ^ 2 := by
        calc (1 - w) * (1 + 1 / w) * w = (1 - w) * (w + 1 / w * w) := by ring
          _ = (1 - w) * (w + 1) := by rw [div_mul_cancel₀ _ hwne]
          _ = 1 - w ^ 2 := by ring
      have hR : (504 / 275 - (746 / 121) * δ + δ ^ 2 / (w * w0 ^ 2)) * w = 1 - w ^ 2 := by
        have hterm : δ ^ 2 / (w * w0 ^ 2) * w = δ ^ 2 / w0 ^ 2 := by
          rw [mul_comm w (w0 ^ 2), ← div_div, div_mul_cancel₀ _ hwne]
        rw [add_mul, hterm]
        simp only [δ, w0]
        ring
      rw [hL, hR]
    have h2 :
        w * (1 - w) / (1 + w) =
          77 / 450 + (-23 / 648) * δ - 2 * δ ^ 2 / ((1 + w) * (36 / 25) ^ 2) := by
      apply mul_right_cancel₀ hw1ne
      rw [div_mul_cancel₀ _ hw1ne]
      have hterm : 2 * δ ^ 2 / ((1 + w) * (36 / 25) ^ 2) * (1 + w) =
          2 * δ ^ 2 / (36 / 25) ^ 2 := by
        rw [mul_comm (1 + w) ((36 / 25 : ℝ) ^ 2), ← div_div, div_mul_cancel₀ _ hw1ne]
      rw [sub_mul, hterm]
      simp only [δ, w0]
      ring
    have h3 :
        (1 - w) * (w * (1 - w) / (1 + w)) =
          539 / 5625 + (-1547 / 8100) * δ +
            (1 - 4 / ((1 + w) * (36 / 25) ^ 2)) * δ ^ 2 := by
      apply mul_right_cancel₀ hw1ne
      have hL : (1 - w) * (w * (1 - w) / (1 + w)) * (1 + w) = w * (1 - w) ^ 2 := by
        rw [mul_assoc, div_mul_cancel₀ _ hw1ne]
        ring
      have hterm : 4 / ((1 + w) * (36 / 25) ^ 2) * (1 + w) = 4 / (36 / 25) ^ 2 := by
        rw [mul_comm (1 + w) ((36 / 25 : ℝ) ^ 2), ← div_div, div_mul_cancel₀ _ hw1ne]
      have hR :
          (539 / 5625 + (-1547 / 8100) * δ +
              (1 - 4 / ((1 + w) * (36 / 25) ^ 2)) * δ ^ 2) * (1 + w) =
            w * (1 - w) ^ 2 := by
        calc (539 / 5625 + (-1547 / 8100) * δ +
                (1 - 4 / ((1 + w) * (36 / 25) ^ 2)) * δ ^ 2) * (1 + w)
            = (539 / 5625 + (-1547 / 8100) * δ + δ ^ 2) * (1 + w) -
                (4 / ((1 + w) * (36 / 25) ^ 2) * (1 + w)) * δ ^ 2 := by ring
          _ = (539 / 5625 + (-1547 / 8100) * δ + δ ^ 2) * (1 + w) -
                (4 / (36 / 25) ^ 2) * δ ^ 2 := by rw [hterm]
          _ = w * (1 - w) ^ 2 := by simp only [δ, w0]; ring
      rw [hL, hR]
    have hP_rew :
        polyP w t =
          (1 + t) * (1 / 8 + 2 * t)
            + (4 / 75) * (1 + t) ^ 2 * ((7 / 16) * ((1 - w) * (1 + 1 / w)) - (1 - w) * t)
            - (1973 / 100) * t *
                (a_t * (w * (1 - w) / (1 + w)) - b_c * ((1 - w) * (w * (1 - w) / (1 + w)))) := by
      unfold polyP
      simp only [a_t, b_c]
      ring
    rw [hP_rew, h1, h3, h2]
    have h1mw : 1 - w = 14 / 25 - δ := by simp only [δ, w0]; ring
    rw [h1mw]
    simp only [f, h, Q2]
    ring
  have hQ2_ge_1 : 1 ≤ Q2 := by
    have hterm1 : 1 / 6 ≤ (7 / 300) * (1 + t) ^ 2 / (w * w0 ^ 2) := by
      have hw0sq : 0 < w0 ^ 2 := by simp only [w0]; norm_num
      rw [le_div_iff₀ (mul_pos hw0 hw0sq)]
      simp only [w0]
      nlinarith
    have hterm2 : 5 / 6 ≤ (1973 / 100) * t * ((2 * a_t - 4 * b_c) / ((1 + w) * (36 / 25) ^ 2) + b_c) := by
      have hnum : 19 / 10 ≤ 2 * a_t - 4 * b_c := by
        simp only [a_t, b_c]
        linarith
      have hden : (1 + w) * (36 / 25) ^ 2 ≤ 486 / 125 := by nlinarith
      have hdiv : (19 / 10) / (486 / 125) ≤ (2 * a_t - 4 * b_c) / ((1 + w) * (36 / 25) ^ 2) :=
        div_le_div₀ (le_trans (by norm_num : (0 : ℝ) ≤ 19 / 10) hnum) hnum (by positivity) hden
      have hbc : 0 ≤ b_c := by simp only [b_c]; norm_num
      nlinarith only [ht1, hdiv, hbc]
    dsimp only [Q2]; linarith only [hterm1, hterm2]
  have hP_ge : f - h ^ 2 / 4 ≤ polyP w t := by
    rw [hdecomp]
    nlinarith only [hQ2_ge_1, sq_nonneg δ, sq_nonneg (δ + h / 2)]
  set X : ℝ := t - 57 / 200
  have hX1 : -(37 / 200) ≤ X := by dsimp only [X]; linarith only [ht1]
  have hX2 : X ≤ 47 / 200 := by dsimp only [X]; linarith only [ht2]
  have hX2_ub : X ^ 2 ≤ 6 / 100 := by nlinarith only [hX1, hX2]
  have hf_lb : 18 / 10000 + (37 / 10000) * X + 2 * X ^ 2 ≤ f := by
    have hf_poly :
        f - (18 / 10000 + (37 / 10000) * X + 2 * X ^ 2) =
          316185527 / 4400000000000 + (216461 / 6600000000) * X
            + (46489303 / 990000000) * X ^ 2 - (56 / 1875) * X ^ 3 := by
      simp only [f, a_t, b_c]
      have htX : t = X + 57 / 200 := by simp only [X]; ring
      rw [htX]
      ring
    have hX3 : X ^ 3 ≤ (47 / 200) * X ^ 2 := by nlinarith only [hX2, sq_nonneg X]
    nlinarith only [hf_poly, hX3, sq_nonneg (X + 4 / 10000)]
  set h_lin : ℝ := -(286 / 10000) + (4 / 10) * X
  set r : ℝ := h - h_lin
  have hr_poly :
      r = 124409507 / 23232000000000 - (1461369097 / 522720000000) * X
        - (159134567 / 15681600000) * X ^ 2 + (4 / 75) * X ^ 3 := by
    simp only [r, h, h_lin, a_t, b_c]
    have htX : t = X + 57 / 200 := by simp only [X]; ring
    rw [htX]
    ring
  have hr_le : r ≤ 3 / 1000 := by
    have hX3_ub : X ^ 3 ≤ (47 / 200) * X ^ 2 := by nlinarith only [hX2, sq_nonneg X]
    nlinarith only [hr_poly, hX3_ub, hX2_ub, hX1, hX2]
  have hr_ge : -(3 / 1000) ≤ r := by
    have hX3_lb : -(37 / 200) * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX1, sq_nonneg X]
    nlinarith only [hr_poly, hX3_lb, hX2_ub, hX1, hX2]
  have hh_sq : h ^ 2 ≤ 2 * (-(286 / 10000) + (4 / 10) * X) ^ 2 + 2 * (3 / 1000) ^ 2 := by
    have h_eq : h = h_lin + r := by simp only [r]; ring
    have hr_sq : r ^ 2 ≤ (3 / 1000) ^ 2 := by nlinarith only [hr_le, hr_ge]
    have h1 : h ^ 2 ≤ 2 * h_lin ^ 2 + 2 * (3 / 1000) ^ 2 := by
      rw [h_eq]
      nlinarith only [hr_sq, sq_nonneg (h_lin - r)]
    simpa only [h_lin] using h1
  have h4f_sub : 0 < 4 * f - h ^ 2 := by
    nlinarith only [hf_lb, hh_sq, sq_nonneg (X + 4 / 1000)]
  linarith only [hP_ge, h4f_sub]

set_option maxHeartbeats 1600000 in
private lemma step3_dim_ge_74
    {n : ℕ} (hn : 3 ≤ n)
    {a' : ℝ} (ha' : 0 < a')
    {b ζ : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hζ_neg : ∀ i, ζ i ≤ 0)
    (hζ_sum : ∑ i : Fin n, ζ i = -a')
    (hBζ_diag : ∀ i, Bζ' i i = ζ i)
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ')
    (hd : 0 < (n : ℝ) - a')
    (hT_nonconst : 0 < ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2)
    (hu1 : 1 ≤ a' / ((n : ℝ) - a')) :
    74 ≤ n := by
  by_contra hlt
  have hn73 : n ≤ 73 := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn73R : (n : ℝ) ≤ 73 := by exact_mod_cast hn73
  set d : ℝ := (n : ℝ) - a'
  set z : ℝ := (n : ℝ) / d
  set u : ℝ := a' / d
  set T : Fin n → ℝ := fun i => z * b i
  set N : ℝ := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
  set ν : ℝ := (n : ℝ) / 2
  have hz_pos : 0 < z := div_pos (by linarith) hd
  have hu_pos : 0 < u := div_pos ha' hd
  have hT_nonneg : ∀ i, 0 ≤ T i := fun i => mul_nonneg (le_of_lt hz_pos) (hb_nonneg i)
  have hT_sum : ∑ i : Fin n, T i = (n : ℝ) := by
    simp only [T, ← Finset.mul_sum, htrB, z, d]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  obtain ⟨hy_pos, _, _, hy_cont⟩ := y_fn_props hn hT_nonneg hT_sum hT_nonconst
  have hN_ub : (8 / 7) * N ≤ 1973 / 100 := by
    simp only [N]
    rw [div_mul_div_comm, div_le_iff₀ (by linarith : 0 < 7 * (4 * (n : ℝ)))]
    nlinarith
  set w : ℝ := 7 / (8 * u)
  set q : ℝ := (1 + w) / 2
  set s : ℝ := 1 - q
  set p : ℝ := q * u
  set K : ℝ := (1973 / 100) * w * (1 - w) / (1 + w)
  have hw_pos : 0 < w := div_pos (by norm_num) (by linarith)
  have hw_le : w ≤ 7 / 8 := by
    simp only [w]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hq_gt_half : 1 / 2 < q := by simp only [q]; linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hs_eq : s = (1 - w) / 2 := by simp only [s, q]; ring
  have hs_pos : 0 < s := by linarith
  have hwu : w * u = 7 / 8 := by
    simp only [w]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hp_eq : p = (7 / 16) * (1 + 1 / w) := by
    have h1 : 1 / w = (8 * u) / 7 := by
      simp only [w]
      rw [one_div_div]
    rw [h1]
    have h2 : p = u / 2 + (w * u) / 2 := by simp only [p, q]; ring
    rw [h2, hwu]
    ring
  have hp_pos : 0 < p := mul_pos hq0 hu_pos
  have hsu_eq : s / (q * u) = (8 / 7) * (w * (1 - w) / (1 + w)) := by
    have hqu_ne : q * u ≠ 0 := mul_ne_zero (ne_of_gt hq0) (ne_of_gt hu_pos)
    have h1w_ne : 1 + w ≠ 0 := by linarith
    apply mul_right_cancel₀ (mul_ne_zero hqu_ne h1w_ne)
    have hL : s / (q * u) * (q * u * (1 + w)) = s * (1 + w) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hqu_ne]
    have hR : (8 / 7) * (w * (1 - w) / (1 + w)) * (q * u * (1 + w)) =
        (8 / 7) * (w * u) * (1 - w) * q := by
      calc (8 / 7) * (w * (1 - w) / (1 + w)) * (q * u * (1 + w))
          = (8 / 7) * (w * (1 - w) / (1 + w) * (1 + w)) * (q * u) := by ring
        _ = (8 / 7) * (w * (1 - w)) * (q * u) := by rw [div_mul_cancel₀ _ h1w_ne]
        _ = (8 / 7) * (w * u) * (1 - w) * q := by ring
    rw [hL, hR, hwu, hs_eq]
    simp only [q]
    ring
  have hNsq_le_K : N * s / (q * u) ≤ K := by
    have hrew : N * s / (q * u) = ((8 / 7) * N) * (w * (1 - w) / (1 + w)) := by
      rw [mul_div_assoc, hsu_eq]
      ring
    rw [hrew]
    have hfrac_nn : 0 ≤ w * (1 - w) / (1 + w) :=
      div_nonneg (mul_nonneg (le_of_lt hw_pos) (by linarith)) (by linarith)
    have hK_eq : K = (1973 / 100) * (w * (1 - w) / (1 + w)) := by simp only [K]; ring
    rw [hK_eq]
    exact mul_le_mul_of_nonneg_right hN_ub hfrac_nn
  have hK_lt : K < 339 / 100 := by
    simp only [K]
    rw [div_lt_iff₀ (by linarith : 0 < 1 + w)]
    nlinarith [sq_nonneg (w - 4142 / 10000)]
  -- Step 3a: prove t < p
  set t : ℝ := q * y_fn T q
  have ht_pos : 0 < t := mul_pos hq0 (hy_pos q (le_of_lt hq0) hq1)
  have ht_lt_p : t < p := by
    by_contra hge
    push_neg at hge
    have hyq_ge : u ≤ y_fn T q := by
      simp only [t, p] at hge
      nlinarith
    by_cases hlt_u : ∃ q2 : ℝ, q < q2 ∧ q2 < 1 ∧ y_fn T q2 < u
    · obtain ⟨q2, hqq2, hq2_1, hyq2⟩ := hlt_u
      have hcont : ContinuousOn (fun x => -y_fn T x) (Set.Icc q q2) :=
        (hy_cont q q2 (le_of_lt hq0) hq2_1).neg
      have hmem : -u ∈ Set.Icc (-y_fn T q) (-y_fn T q2) := ⟨by linarith, by linarith⟩
      obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc (le_of_lt hqq2) hcont hmem
      have hq'0 : 0 < q' := lt_of_lt_of_le hq0 hq'_mem.1
      have hq'1 : q' < 1 := lt_of_le_of_lt hq'_mem.2 hq2_1
      have hyq' : y_fn T q' = u := by linarith
      obtain ⟨j', hj'0, hj'1, _, h713'⟩ :=
        step3_eq_7_13 hn ha' hb_nonneg htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst hq'0 hq'1
      change (1 + q' * y_fn T q') * (1 + u - 2 * (1 - j') * (q' * u - q' * y_fn T q')) ≤
          (N * (1 - q') / (q' * u)) * (q' * y_fn T q') *
            (1 - (1 - j') * ((1 - q') + q' * y_fn T q') / (ν - 1)) at h713'
      have hfac : 1 - (1 - j') * ((1 - q') + q' * y_fn T q') / (ν - 1) ≤ 1 := by
        have : 0 ≤ (1 - j') * ((1 - q') + q' * y_fn T q') / (ν - 1) :=
          div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by simp only [ν]; linarith)
        linarith
      have hsimpL :
          (1 + q' * y_fn T q') * (1 + u - 2 * (1 - j') * (q' * u - q' * y_fn T q')) =
            (1 + q' * u) * (1 + u) := by
        rw [hyq']
        ring
      have hsimpR :
          (N * (1 - q') / (q' * u)) * (q' * y_fn T q') = N * (1 - q') := by
        rw [hyq', div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hq'0) (ne_of_gt hu_pos))]
      have hN1q' : (1 + q' * u) * (1 + u) ≤ N * (1 - q') := by
        have hNnn : 0 ≤ N * (1 - q') := mul_nonneg (by positivity) (by linarith)
        rw [hsimpL] at h713'
        have hR :
            (N * (1 - q') / (q' * u)) * (q' * y_fn T q') *
                (1 - (1 - j') * ((1 - q') + q' * y_fn T q') / (ν - 1)) ≤
              N * (1 - q') := by
          rw [hsimpR]
          nlinarith
        linarith
      have hNs_lt_4p : N * s < 4 * p := by
        have h1 : N * s / p ≤ K := hNsq_le_K
        have h2 : N * s / p < 4 := by linarith
        exact (div_lt_iff₀ hp_pos).mp h2
      have hN1q'_le : N * (1 - q') ≤ N * s :=
        mul_le_mul_of_nonneg_left (by linarith [hq'_mem.1]) (by positivity)
      have h4p_le : 4 * p ≤ (1 + q' * u) * (1 + u) := by
        have hp_le_qu : p ≤ q' * u := by
          simp only [p]
          nlinarith [hq'_mem.1]
        have hp_le_u : p ≤ u := by
          simp only [p]
          nlinarith
        nlinarith [sq_nonneg (p - 1)]
      linarith
    · push_neg at hlt_u
      set q' : ℝ := max ((q + 1) / 2) (1 - u / (2 * N + 2))
      have hq_lt_q' : q < q' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hq'_lt_1 : q' < 1 :=
        max_lt (by linarith) (by linarith [div_pos hu_pos (by positivity : 0 < 2 * N + 2)])
      have hq'0 : 0 < q' := lt_trans hq0 hq_lt_q'
      have hq'_half : 1 / 2 < q' := lt_trans hq_gt_half hq_lt_q'
      have hyq'_ge : u ≤ y_fn T q' := hlt_u q' hq_lt_q' hq'_lt_1
      obtain ⟨j', hj'0, hj'1, _, h713'⟩ :=
        step3_eq_7_13 hn ha' hb_nonneg htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst hq'0 hq'_lt_1
      set t' : ℝ := q' * y_fn T q'
      change (1 + t') * (1 + u - 2 * (1 - j') * (q' * u - t')) ≤
          (N * (1 - q') / (q' * u)) * t' * (1 - (1 - j') * ((1 - q') + t') / (ν - 1)) at h713'
      have ht'_pos : 0 < t' := mul_pos hq'0 (by linarith)
      have hqu_le_t' : q' * u ≤ t' := mul_le_mul_of_nonneg_left hyq'_ge (le_of_lt hq'0)
      have hL : t' < (1 + t') * (1 + u - 2 * (1 - j') * (q' * u - t')) := by
        have hmul : (1 - j') * (q' * u - t') ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h1 : 1 + u ≤ 1 + u - 2 * (1 - j') * (q' * u - t') := by linarith
        nlinarith
      have hfac : 1 - (1 - j') * ((1 - q') + t') / (ν - 1) ≤ 1 := by
        have : 0 ≤ (1 - j') * ((1 - q') + t') / (ν - 1) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by simp only [ν]; linarith)
        linarith
      have h1q'_le : 1 - q' ≤ u / (2 * N + 2) := by
        have : 1 - u / (2 * N + 2) ≤ q' := le_max_right _ _
        linarith
      have hN_nn : 0 ≤ N := by simp only [N]; positivity
      have hcoeff_lt : N * (1 - q') / (q' * u) < 1 := by
        rw [div_lt_one (mul_pos hq'0 hu_pos)]
        have h1 : N * (1 - q') ≤ N * (u / (2 * N + 2)) :=
          mul_le_mul_of_nonneg_left h1q'_le hN_nn
        have h2 : N * (u / (2 * N + 2)) < (1 / 2) * u := by
          have hden : 0 < 2 * N + 2 := by linarith only [hN_nn]
          have : N * (u / (2 * N + 2)) = (N / (2 * N + 2)) * u := by ring
          rw [this]
          have hfrac : N / (2 * N + 2) < 1 / 2 := by
            rw [div_lt_iff₀ hden]
            linarith only [hN_nn]
          nlinarith only [hfrac, hu_pos]
        have hq'u : (1 / 2) * u ≤ q' * u := by nlinarith only [hq'_half, hu_pos]
        linarith only [h1, h2, hq'u]
      have hR :
          (N * (1 - q') / (q' * u)) * t' * (1 - (1 - j') * ((1 - q') + t') / (ν - 1)) ≤ t' := by
        have hcoef_nn : 0 ≤ (N * (1 - q') / (q' * u)) * t' :=
          mul_nonneg (div_nonneg (mul_nonneg hN_nn (by linarith only [hq'_lt_1]))
            (mul_pos hq'0 hu_pos).le) ht'_pos.le
        have h1 : (N * (1 - q') / (q' * u)) * t' *
            (1 - (1 - j') * ((1 - q') + t') / (ν - 1)) ≤ (N * (1 - q') / (q' * u)) * t' * 1 :=
          mul_le_mul_of_nonneg_left hfac hcoef_nn
        nlinarith only [h1, hcoeff_lt, ht'_pos]
      linarith only [hL, h713', hR]
  -- Step 3b: deduce 1/4 < w and 0.1 < t < 0.52, then P(w, t) ≤ 0
  obtain ⟨j, hj0, hj1, hj_lb, h713⟩ :=
    step3_eq_7_13 hn ha' hb_nonneg htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst hq0 hq1
  change t ≤ q → (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j at hj_lb
  change (1 + t) * (1 + u - 2 * (1 - j) * (q * u - t)) ≤
      (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1)) at h713
  have h1u2qu : 1 + u - 2 * (1 - j) * (q * u - t) = 1 / 8 + 2 * t + 2 * j * (p - t) := by
    have h2p : 2 * p = u + 7 / 8 := by
      calc 2 * p = 2 * ((1 + w) / 2 * u) := by simp only [p, q]
        _ = u + w * u := by ring
        _ = u + 7 / 8 := by rw [hwu]
    have hqp : q * u = p := rfl
    rw [hqp]
    linarith [show 1 + u - 2 * (1 - j) * (p - t) =
      1 + u - 2 * p + 2 * t + 2 * j * (p - t) by ring]
  rw [h1u2qu] at h713
  have hbasic : (1 + t) * (1 / 8 + 2 * t) ≤ K * t := by
    have hL : (1 + t) * (1 / 8 + 2 * t) ≤ (1 + t) * (1 / 8 + 2 * t + 2 * j * (p - t)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hj0 (by linarith : 0 ≤ p - t)]) (by linarith)
    have hfac : 1 - (1 - j) * (s + t) / (ν - 1) ≤ 1 := by
      have : 0 ≤ (1 - j) * (s + t) / (ν - 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by simp only [ν]; linarith)
      linarith
    have hR :
        (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1)) ≤ K * t := by
      have h1 : (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1)) ≤
          (N * s / (q * u)) * t * 1 :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      have h2 : (N * s / (q * u)) * t ≤ K * t :=
        mul_le_mul_of_nonneg_right hNsq_le_K (le_of_lt ht_pos)
      linarith
    linarith
  have ht_bounds : 1 / 10 < t ∧ t < 13 / 25 := by
    have hquad : (1 + t) * (1 / 8 + 2 * t) < (339 / 100) * t := by nlinarith
    constructor <;> nlinarith
  have hw_gt_quarter : 1 / 4 < w := by
    have hK_ge : 25 / 8 ≤ K := by
      have h1 : (25 / 8) * t ≤ (1 + t) * (1 / 8 + 2 * t) := by
        nlinarith [sq_nonneg (4 * t - 1)]
      nlinarith
    by_contra hle
    push_neg at hle
    have hfrac : w * (1 - w) / (1 + w) ≤ 3 / 20 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + w)]
      nlinarith
    have hK_le : K ≤ (1973 / 100) * (3 / 20) := by
      have hK_eq : K = (1973 / 100) * (w * (1 - w) / (1 + w)) := by
        change (1973 / 100) * w * (1 - w) / (1 + w) = (1973 / 100) * (w * (1 - w) / (1 + w))
        ring
      rw [hK_eq]
      nlinarith only [hfrac]
    linarith only [hK_ge, hK_le]
  have ht_le_q : t ≤ q := by simp only [q]; linarith
  set j0 : ℝ := (4 / 75) * s * (1 + t)
  have hj0_le_j : j0 ≤ j := by
    have h1 : (4 / ((n : ℝ) + 2)) * s * (1 + t) ≤ j := hj_lb ht_le_q
    have h2 : 4 / 75 ≤ 4 / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hst : 0 ≤ s * (1 + t) := by positivity
    have h3 : (4 / 75 : ℝ) * (s * (1 + t)) ≤ (4 / ((n : ℝ) + 2)) * (s * (1 + t)) :=
      mul_le_mul_of_nonneg_right h2 hst
    simp only [j0]
    linarith [show (4 / 75 : ℝ) * s * (1 + t) = (4 / 75) * (s * (1 + t)) by ring,
      show (4 / ((n : ℝ) + 2)) * s * (1 + t) = (4 / ((n : ℝ) + 2)) * (s * (1 + t)) by ring]
  have hcoeff_j_nn : 0 ≤ 2 * (1 + t) * (p - t) - (N * s / (q * u)) * t * (s + t) / (ν - 1) := by
    have hp_ge : 15 / 16 ≤ p := by
      rw [hp_eq]
      have : 8 / 7 ≤ 1 / w := (le_div_iff₀ hw_pos).mpr (by linarith)
      linarith
    have hNnu : N / (ν - 1) ≤ 1 / 2 := by
      simp only [N, ν]
      have hden1 : 0 < 4 * (n : ℝ) := by linarith
      have hden2 : 0 < (n : ℝ) / 2 - 1 := by linarith
      rw [div_le_iff₀ hden2, div_le_iff₀ hden1]
      nlinarith
    have hsu_le : s / (q * u) ≤ 1 / 5 := by
      rw [hsu_eq]
      have hfrac : w * (1 - w) / (1 + w) ≤ 7 / 40 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + w)]
        nlinarith [sq_nonneg (w - 41 / 100)]
      linarith
    have hterm2 :
        (N * s / (q * u)) * t * (s + t) / (ν - 1) ≤ (1 / 2) * (1 / 5) * (13 / 25) * 1 := by
      have hrew :
          (N * s / (q * u)) * t * (s + t) / (ν - 1) =
            (N / (ν - 1)) * (s / (q * u)) * t * (s + t) := by ring
      rw [hrew]
      have hs_pos : 0 < s := by rw [hs_eq]; linarith only [hw_le]
      have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hst_le : s + t ≤ 1 := by linarith only [hs_eq, ht_bounds.2, hw_gt_quarter]
      have hsu_nn : 0 ≤ s / (q * u) := div_nonneg hs_pos.le (mul_pos hq0 hu_pos).le
      have hNnu_nn : 0 ≤ N / (ν - 1) :=
        div_nonneg (by simp only [N]; positivity) (by simp only [ν]; linarith only [hnR3])
      have h1 : (N / (ν - 1)) * (s / (q * u)) ≤ (1 / 2) * (1 / 5) :=
        mul_le_mul hNnu hsu_le hsu_nn (by norm_num)
      have h2 : t * (s + t) ≤ (13 / 25) * 1 :=
        mul_le_mul (le_of_lt ht_bounds.2) hst_le (by linarith only [hs_pos, ht_pos]) (by norm_num)
      have h3 := mul_le_mul h1 h2 (mul_nonneg ht_pos.le (by linarith only [hs_pos, ht_pos])) (by norm_num)
      have h4 : (N / (ν - 1)) * (s / (q * u)) * t * (s + t) =
          ((N / (ν - 1)) * (s / (q * u))) * (t * (s + t)) := by ring
      linarith only [h3, h4]
    have hterm1 : (1 / 2) * (1 / 5) * (13 / 25) * 1 ≤ 2 * (1 + t) * (p - t) := by
      nlinarith only [hp_ge, ht_bounds.1, ht_bounds.2]
    linarith only [hterm1, hterm2]
  have h713_j0 :
      (1 + t) * (1 / 8 + 2 * t) + 2 * j0 * (1 + t) * (p - t) ≤
        (N * s / (q * u)) * t * (1 - (1 - j0) * (s + t) / (ν - 1)) := by
    have hdiff :
        ((1 + t) * (1 / 8 + 2 * t) + 2 * j * (1 + t) * (p - t) -
            (N * s / (q * u)) * t * (1 - (1 - j) * (s + t) / (ν - 1))) -
          ((1 + t) * (1 / 8 + 2 * t) + 2 * j0 * (1 + t) * (p - t) -
            (N * s / (q * u)) * t * (1 - (1 - j0) * (s + t) / (ν - 1))) =
          (j - j0) * (2 * (1 + t) * (p - t) - (N * s / (q * u)) * t * (s + t) / (ν - 1)) := by
      ring
    have hnn := mul_nonneg (by linarith only [hj0_le_j] : 0 ≤ j - j0) hcoeff_j_nn
    have hexp : (1 + t) * (1 / 8 + 2 * t + 2 * j * (p - t)) =
        (1 + t) * (1 / 8 + 2 * t) + 2 * j * (1 + t) * (p - t) := by ring
    linarith only [h713, hdiff, hnn, hexp]
  have hP_le_0 : polyP w t ≤ 0 := by
    have hterm2_eq :
        2 * j0 * (1 + t) * (p - t) =
          (4 / 75) * (1 - w) * ((7 / 16) * (1 + 1 / w) - t) * (1 + t) ^ 2 := by
      rw [← hp_eq]
      simp only [j0, hs_eq]
      ring
    have hj0_ub : j0 ≤ 31 / 1000 := by
      simp only [j0, hs_eq]
      nlinarith only [hw_gt_quarter, hw_le, ht_bounds.1, ht_bounds.2]
    have hnR73 : (n : ℝ) ≤ 73 := by exact_mod_cast hn73
    have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff_st : 53 / 2000 ≤ (1 - j0) / (ν - 1) := by
      rw [le_div_iff₀ (by simp only [ν]; linarith only [hnR3])]
      simp only [ν]
      linarith only [hj0_ub, hnR73]
    have hs_pos : 0 < s := by rw [hs_eq]; linarith only [hw_le]
    have hfac_le : 1 - (1 - j0) * (s + t) / (ν - 1) ≤ 1 - (53 / 2000) * (s + t) := by
      have h1 : (53 / 2000) * (s + t) ≤ ((1 - j0) / (ν - 1)) * (s + t) :=
        mul_le_mul_of_nonneg_right hcoeff_st (by linarith only [hs_pos, ht_pos])
      have h2 : ((1 - j0) / (ν - 1)) * (s + t) = (1 - j0) * (s + t) / (ν - 1) := by ring
      linarith only [h1, h2]
    have hfac_pos : 0 ≤ 1 - (53 / 2000) * (s + t) := by
      linarith only [hs_eq, hw_gt_quarter, ht_bounds.2]
    have hRHS_le :
        (N * s / (q * u)) * t * (1 - (1 - j0) * (s + t) / (ν - 1)) ≤
          t * K * (1 - (53 / 2000) * (s + t)) := by
      have hN_nn : 0 ≤ N := by simp only [N]; positivity
      have hNsq_nn : 0 ≤ (N * s / (q * u)) * t :=
        mul_nonneg (div_nonneg (mul_nonneg hN_nn hs_pos.le) (mul_pos hq0 hu_pos).le) ht_pos.le
      have h1 :
          (N * s / (q * u)) * t * (1 - (1 - j0) * (s + t) / (ν - 1)) ≤
            (N * s / (q * u)) * t * (1 - (53 / 2000) * (s + t)) :=
        mul_le_mul_of_nonneg_left hfac_le hNsq_nn
      have h2 :
          (N * s / (q * u)) * t * (1 - (53 / 2000) * (s + t)) ≤
            t * K * (1 - (53 / 2000) * (s + t)) := by
        have h3 := mul_le_mul_of_nonneg_right hNsq_le_K (mul_nonneg (le_of_lt ht_pos) hfac_pos)
        have ha : (N * s / (q * u)) * t * (1 - (53 / 2000) * (s + t)) =
            (N * s / (q * u)) * (t * (1 - (53 / 2000) * (s + t))) := by ring
        have hb : t * K * (1 - (53 / 2000) * (s + t)) =
            K * (t * (1 - (53 / 2000) * (s + t))) := by ring
        linarith only [h3, ha, hb]
      linarith only [h1, h2]
    unfold polyP
    rw [← hterm2_eq, ← hs_eq]
    have hK_def : K = (1973 / 100) * w * (1 - w) / (1 + w) := rfl
    rw [← hK_def]
    linarith only [h713_j0, hRHS_le]
  have hP_pos := step3_poly_P_pos (le_of_lt hw_gt_quarter) hw_le
    (le_of_lt ht_bounds.1) (le_of_lt ht_bounds.2)
  linarith only [hP_le_0, hP_pos]

/-! ### Step 4: Proof of `(1 / 2) * d < Nsq` for `n ≥ 74` -/

private lemma step4_kappa_le_c
    {n : ℕ} (hn : 3 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i) (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let Q := fun i => (1 - q) + q * T i
    let w := fun i => (n : ℝ) * W_gauss Q i
    let c_q := ∑ i : Fin n, W_gauss Q i * T i - 1
    let κ_q := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
    0 ≤ κ_q ∧ κ_q ≤ q * c_q ∧ 0 ≤ c_q := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  set Q : Fin n → ℝ := fun i => (1 - q) + q * T i
  set w : Fin n → ℝ := fun i => (n : ℝ) * W_gauss Q i
  set c_q : ℝ := ∑ i : Fin n, W_gauss Q i * T i - 1
  set κ_q : ℝ := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
  have hQ_pos : ∀ i, 0 < Q i := fun i => by simp only [Q]; nlinarith [hT_nonneg i]
  have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) := by
    simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨_, _, _, hW_sum, _, hW_mono⟩ := gaussian_basic_props hn hQ_pos hQ_sum
  have hw_sum : ∑ i : Fin n, w i = (n : ℝ) := by
    simp only [w, ← Finset.mul_sum, hW_sum, mul_one]
  have hκ_nn : 0 ≤ κ_q := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by linarith)
  have hcov : 0 ≤ ∑ i : Fin n, Q i * w i * (1 - w i / Q i) := by
    refine finset_weighted_cov_nonneg Q w (fun i => 1 - w i / Q i)
      (fun i => le_of_lt (hQ_pos i)) ?_ ?_
    · intro i j
      rcases le_total (Q i) (Q j) with hij | hji
      · obtain ⟨h1, h2⟩ := hW_mono i j hij
        have hw_le : w i ≤ w j := mul_le_mul_of_nonneg_left h1 (by linarith)
        have hq_le : w j / Q j ≤ w i / Q i := by
          simp only [w]
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        nlinarith
      · obtain ⟨h1, h2⟩ := hW_mono j i hji
        have hw_le : w j ≤ w i := mul_le_mul_of_nonneg_left h1 (by linarith)
        have hq_le : w i / Q i ≤ w j / Q j := by
          simp only [w]
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        nlinarith
    · calc ∑ i : Fin n, Q i * (1 - w i / Q i)
          = ∑ i : Fin n, (Q i - w i) := Finset.sum_congr rfl fun i _ => by
              rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt (hQ_pos i))]
        _ = 0 := by rw [Finset.sum_sub_distrib, hQ_sum, hw_sum, sub_self]
  have hQw_sum : ∑ i : Fin n, Q i * w i = (n : ℝ) * (1 + q * c_q) := by
    calc ∑ i : Fin n, Q i * w i
        = (n : ℝ) * ∑ i : Fin n, ((1 - q) * W_gauss Q i + q * (W_gauss Q i * T i)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [Q, w]; ring
      _ = (n : ℝ) * ((1 - q) * (∑ i : Fin n, W_gauss Q i) +
            q * (∑ i : Fin n, W_gauss Q i * T i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (n : ℝ) * (1 + q * c_q) := by rw [hW_sum]; simp only [c_q]; ring
  have hw2_sum : ∑ i : Fin n, w i ^ 2 = (n : ℝ) * (1 + κ_q) := by
    have h1 : ∑ i : Fin n, (w i - 1) ^ 2 = (∑ i : Fin n, w i ^ 2) - (n : ℝ) := by
      calc ∑ i : Fin n, (w i - 1) ^ 2
          = ∑ i : Fin n, (w i ^ 2 - 2 * w i + 1) := Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, w i ^ 2) - 2 * (∑ i : Fin n, w i) + (n : ℝ) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = (∑ i : Fin n, w i ^ 2) - (n : ℝ) := by rw [hw_sum]; ring
    have h2 : ∑ i : Fin n, (w i - 1) ^ 2 = (n : ℝ) * κ_q := by
      simp only [κ_q]
      exact (mul_div_cancel₀ _ hn0).symm
    linarith
  have hcov_eq : ∑ i : Fin n, Q i * w i * (1 - w i / Q i) = (n : ℝ) * (q * c_q - κ_q) := by
    calc ∑ i : Fin n, Q i * w i * (1 - w i / Q i)
        = ∑ i : Fin n, (Q i * w i - w i ^ 2) := Finset.sum_congr rfl fun i _ => by
            calc Q i * w i * (1 - w i / Q i)
                = Q i * w i - w i ^ 2 * (Q i / Q i) := by ring
              _ = Q i * w i - w i ^ 2 := by rw [div_self (ne_of_gt (hQ_pos i)), mul_one]
      _ = (∑ i : Fin n, Q i * w i) - ∑ i : Fin n, w i ^ 2 := Finset.sum_sub_distrib _ _
      _ = (n : ℝ) * (q * c_q - κ_q) := by rw [hQw_sum, hw2_sum]; ring
  rw [hcov_eq] at hcov
  have hκ_le : κ_q ≤ q * c_q := by nlinarith
  have hc_nn : 0 ≤ c_q := by nlinarith
  exact ⟨hκ_nn, hκ_le, hc_nn⟩

private lemma step4_cov_quarter
    {n : ℕ} (hn : 3 ≤ n)
    {T : Fin n → ℝ} (hT_nonneg : ∀ i, 0 ≤ T i) (hT_sum : ∑ i : Fin n, T i = (n : ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hdiff : ∀ i j : Fin n, T i < T j →
      (1 / 4 : ℝ) * (T j - T i) ≤ (n : ℝ) * (W_gauss (fun k => (1 - q) + q * T k) j -
        W_gauss (fun k => (1 - q) + q * T k) i)) :
    let Q := fun i => (1 - q) + q * T i
    let w := fun i => (n : ℝ) * W_gauss Q i
    let y := (∑ i : Fin n, (T i - 1) ^ 2) / (n : ℝ)
    let c_q := ∑ i : Fin n, W_gauss Q i * T i - 1
    let κ_q := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
    q * y ≤ c_q + 4 * (q * c_q - κ_q) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  set Q : Fin n → ℝ := fun i => (1 - q) + q * T i
  set w : Fin n → ℝ := fun i => (n : ℝ) * W_gauss Q i
  set y : ℝ := (∑ i : Fin n, (T i - 1) ^ 2) / (n : ℝ)
  set c_q : ℝ := ∑ i : Fin n, W_gauss Q i * T i - 1
  set κ_q : ℝ := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
  have hQ_pos : ∀ i, 0 < Q i := fun i => by simp only [Q]; nlinarith [hT_nonneg i]
  have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) := by
    simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨_, _, _, hW_sum, _, hW_mono⟩ := gaussian_basic_props hn hQ_pos hQ_sum
  have hw_sum : ∑ i : Fin n, w i = (n : ℝ) := by
    simp only [w, ← Finset.mul_sum, hW_sum, mul_one]
  have hcov : 0 ≤ ∑ i : Fin n, Q i * (w i - Q i / (4 * q)) * (1 - w i / Q i) := by
    refine finset_weighted_cov_nonneg Q (fun i => w i - Q i / (4 * q)) (fun i => 1 - w i / Q i)
      (fun i => le_of_lt (hQ_pos i)) ?_ ?_
    · intro i j
      have hQd : Q j - Q i = q * (T j - T i) := by simp only [Q]; ring
      have hf_diff :
          (w j - Q j / (4 * q)) - (w i - Q i / (4 * q)) =
            (w j - w i) - (1 / 4) * (T j - T i) := by
        have hqne : q ≠ 0 := ne_of_gt hq0
        have h1 : (q * (T j - T i)) / (4 * q) = (1 / 4) * (T j - T i) := by
          rw [div_eq_iff (by positivity : 4 * q ≠ 0)]
          ring
        calc (w j - Q j / (4 * q)) - (w i - Q i / (4 * q))
            = (w j - w i) - (Q j - Q i) / (4 * q) := by ring
          _ = (w j - w i) - (1 / 4) * (T j - T i) := by rw [hQd, h1]
      rcases lt_trichotomy (T i) (T j) with hij | heq | hji
      · have hQij : Q i ≤ Q j := by nlinarith
        have h1 := hdiff i j hij
        have h2 := (hW_mono i j hQij).2
        have hq_le : w j / Q j ≤ w i / Q i := by
          simp only [w]
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        have hwi_wj : (1 / 4 : ℝ) * (T j - T i) ≤ w j - w i := by
          simp only [w]; linarith
        nlinarith
      · have hQeq : Q i = Q j := by simp only [Q, heq]
        have hW1 := (hW_mono i j (le_of_eq hQeq)).1
        have hW2 := (hW_mono j i (le_of_eq hQeq.symm)).1
        have hweq : w i = w j := by simp only [w, le_antisymm hW1 hW2]
        rw [hQeq, hweq]
        norm_num
      · have hQji : Q j ≤ Q i := by nlinarith
        have h1 := hdiff j i hji
        have h2 := (hW_mono j i hQji).2
        have hq_le : w i / Q i ≤ w j / Q j := by
          simp only [w]
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        have hwj_wi : (1 / 4 : ℝ) * (T i - T j) ≤ w i - w j := by
          simp only [w]; linarith
        have hf_diff' :
            (w i - Q i / (4 * q)) - (w j - Q j / (4 * q)) =
              (w i - w j) - (1 / 4) * (T i - T j) := by linarith
        nlinarith
    · calc ∑ i : Fin n, Q i * (1 - w i / Q i)
          = ∑ i : Fin n, (Q i - w i) := Finset.sum_congr rfl fun i _ => by
              rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt (hQ_pos i))]
        _ = 0 := by rw [Finset.sum_sub_distrib, hQ_sum, hw_sum, sub_self]
  have hQw_sum : ∑ i : Fin n, Q i * w i = (n : ℝ) * (1 + q * c_q) := by
    calc ∑ i : Fin n, Q i * w i
        = (n : ℝ) * ∑ i : Fin n, ((1 - q) * W_gauss Q i + q * (W_gauss Q i * T i)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [Q, w]; ring
      _ = (n : ℝ) * ((1 - q) * (∑ i : Fin n, W_gauss Q i) +
            q * (∑ i : Fin n, W_gauss Q i * T i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (n : ℝ) * (1 + q * c_q) := by rw [hW_sum]; simp only [c_q]; ring
  have hw2_sum : ∑ i : Fin n, w i ^ 2 = (n : ℝ) * (1 + κ_q) := by
    have h1 : ∑ i : Fin n, (w i - 1) ^ 2 = (∑ i : Fin n, w i ^ 2) - (n : ℝ) := by
      calc ∑ i : Fin n, (w i - 1) ^ 2
          = ∑ i : Fin n, (w i ^ 2 - 2 * w i + 1) := Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, w i ^ 2) - 2 * (∑ i : Fin n, w i) + (n : ℝ) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = (∑ i : Fin n, w i ^ 2) - (n : ℝ) := by rw [hw_sum]; ring
    have h2 : ∑ i : Fin n, (w i - 1) ^ 2 = (n : ℝ) * κ_q := by
      simp only [κ_q]
      exact (mul_div_cancel₀ _ hn0).symm
    linarith
  have hQ2_sum : ∑ i : Fin n, Q i ^ 2 = (n : ℝ) * (1 + q ^ 2 * y) := by
    have h1 : ∑ i : Fin n, Q i ^ 2 =
        (n : ℝ) + 2 * q * (∑ i : Fin n, (T i - 1)) + q ^ 2 * (∑ i : Fin n, (T i - 1) ^ 2) := by
      calc ∑ i : Fin n, Q i ^ 2
          = ∑ i : Fin n, (1 + 2 * q * (T i - 1) + q ^ 2 * (T i - 1) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by simp only [Q]; ring
        _ = (n : ℝ) + 2 * q * (∑ i : Fin n, (T i - 1)) +
              q ^ 2 * (∑ i : Fin n, (T i - 1) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hD0 : ∑ i : Fin n, (T i - 1) = 0 := by simp [Finset.sum_sub_distrib, hT_sum]
    have hy_sum : ∑ i : Fin n, (T i - 1) ^ 2 = (n : ℝ) * y := by
      simp only [y]
      exact (mul_div_cancel₀ _ hn0).symm
    rw [h1, hD0, hy_sum]
    ring
  have hcov_eq :
      ∑ i : Fin n, Q i * (w i - Q i / (4 * q)) * (1 - w i / Q i) =
        (n : ℝ) * ((q * c_q - κ_q) + (c_q - q * y) / 4) := by
    have hqne : q ≠ 0 := ne_of_gt hq0
    calc ∑ i : Fin n, Q i * (w i - Q i / (4 * q)) * (1 - w i / Q i)
        = ∑ i : Fin n, ((Q i * w i - w i ^ 2) + (1 / (4 * q)) * (Q i * w i - Q i ^ 2)) :=
            Finset.sum_congr rfl fun i _ => by
              have hQi := ne_of_gt (hQ_pos i)
              calc Q i * (w i - Q i / (4 * q)) * (1 - w i / Q i)
                  = Q i * w i - w i ^ 2 * (Q i / Q i) - Q i ^ 2 / (4 * q) +
                      (Q i * w i / (4 * q)) * (Q i / Q i) := by ring
                _ = (Q i * w i - w i ^ 2) + (1 / (4 * q)) * (Q i * w i - Q i ^ 2) := by
                      rw [div_self hQi]; ring
      _ = ((∑ i : Fin n, Q i * w i) - ∑ i : Fin n, w i ^ 2) +
            (1 / (4 * q)) * ((∑ i : Fin n, Q i * w i) - ∑ i : Fin n, Q i ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (n : ℝ) * ((q * c_q - κ_q) + (c_q - q * y) / 4) := by
            rw [hQw_sum, hw2_sum, hQ2_sum]
            have h1 : (1 / (4 * q)) * ((n : ℝ) * (1 + q * c_q) - (n : ℝ) * (1 + q ^ 2 * y)) =
                (n : ℝ) * ((c_q - q * y) / 4) := by
              rw [one_div_mul_eq_div, div_eq_iff (by positivity : 4 * q ≠ 0)]
              ring
            rw [h1]
            ring
  rw [hcov_eq] at hcov
  nlinarith

set_option maxHeartbeats 1600000 in
private lemma step4_threshold_gt_half
    {n : ℕ} (hn : 74 ≤ n)
    {a' Nsq' : ℝ} (ha' : 0 < a') (hNsq' : 0 ≤ Nsq')
    {b ζ : Fin n → ℝ} {Bζ' : Matrix (Fin n) (Fin n) ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (htrB : ∑ i : Fin n, b i = (n : ℝ) - a')
    (hζ_neg : ∀ i, ζ i ≤ 0)
    (hζ_sum : ∑ i : Fin n, ζ i = -a')
    (hBζ_diag : ∀ i, Bζ' i i = ζ i)
    (hζ_frob : ∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2 ≤
      (∑ i : Fin n, b i ^ 2 - ((n : ℝ) - a') ^ 2 / (n : ℝ)) + ((n : ℝ) - a') + Nsq')
    (hfourier : SatisfiesPointwiseFourier 1 a' (Matrix.diagonal b) Bζ')
    (hd : 0 < (n : ℝ) - a')
    (hT_nonconst : 0 < ∑ i : Fin n, ((n : ℝ) / ((n : ℝ) - a') * b i - 1) ^ 2)
    (hu1 : 1 ≤ a' / ((n : ℝ) - a')) :
    (1 / 2 : ℝ) * ((n : ℝ) - a') < Nsq' := by
  have hn3 : 3 ≤ n := by omega
  have hnR : (74 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  set d : ℝ := (n : ℝ) - a'
  set z : ℝ := (n : ℝ) / d
  set u : ℝ := a' / d
  set T : Fin n → ℝ := fun i => z * b i
  set y : ℝ := (∑ i : Fin n, (T i - 1) ^ 2) / (n : ℝ)
  set p : ℝ := y / z
  set e : ℝ := Nsq' / d
  set N : ℝ := ((n : ℝ) - 2) ^ 2 / (4 * (n : ℝ))
  set ν : ℝ := (n : ℝ) / 2
  have hz_pos : 0 < z := div_pos (by linarith) hd
  have hu_pos : 0 < u := div_pos ha' hd
  have hz_eq : z = 1 + u := by
    have hd0 : d ≠ 0 := ne_of_gt hd
    apply mul_right_cancel₀ hd0
    simp only [z, u]
    rw [div_mul_cancel₀ _ hd0, add_mul, one_mul, div_mul_cancel₀ _ hd0]
    simp only [d]; ring
  have hz_ge_2 : 2 ≤ z := by linarith
  have hT_nonneg : ∀ i, 0 ≤ T i := fun i => mul_nonneg (le_of_lt hz_pos) (hb_nonneg i)
  have hT_sum : ∑ i : Fin n, T i = (n : ℝ) := by
    simp only [T, ← Finset.mul_sum, htrB, z, d]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  have hy_pos : 0 < y := div_pos hT_nonconst (by linarith)
  have hp_pos : 0 < p := div_pos hy_pos hz_pos
  have he_nn : 0 ≤ e := div_nonneg hNsq' (le_of_lt hd)
  have hN_pos : 0 < N := by
    simp only [N]
    exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hN_lt : N < (n : ℝ) / 4 := by
    simp only [N]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hζ_norm : ∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2 ≤ d * (1 + p + e) := by
    have hb_var : ∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ) = d * p := by
      have hzd : z * d = (n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd)
      have h1 : ∑ i : Fin n, (T i - 1) ^ 2 = z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) := by
        calc ∑ i : Fin n, (T i - 1) ^ 2
            = ∑ i : Fin n, (z ^ 2 * b i ^ 2 - 2 * z * b i + 1) :=
                Finset.sum_congr rfl fun i _ => by simp only [T]; ring
          _ = z ^ 2 * (∑ i : Fin n, b i ^ 2) - 2 * z * (∑ i : Fin n, b i) + (n : ℝ) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          _ = z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) := by
                rw [htrB]
                change z ^ 2 * (∑ i : Fin n, b i ^ 2) - 2 * z * d + (n : ℝ) =
                  z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ))
                have hz2d : z ^ 2 * (d ^ 2 / (n : ℝ)) = (n : ℝ) := by
                  calc z ^ 2 * (d ^ 2 / (n : ℝ))
                      = (z * d) ^ 2 / (n : ℝ) := by ring
                    _ = (n : ℝ) ^ 2 / (n : ℝ) := by rw [hzd]
                    _ = (n : ℝ) * ((n : ℝ) / (n : ℝ)) := by ring
                    _ = (n : ℝ) := by rw [div_self hn0, mul_one]
                have h2zd : 2 * z * d = 2 * (n : ℝ) := by linarith [show 2 * z * d = 2 * (z * d) by ring]
                linarith [show z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) =
                  z ^ 2 * (∑ i : Fin n, b i ^ 2) - z ^ 2 * (d ^ 2 / (n : ℝ)) by ring]
      have h2 : ∑ i : Fin n, (T i - 1) ^ 2 = (n : ℝ) * y := by
        simp only [y]
        exact (mul_div_cancel₀ _ hn0).symm
      have h3 : z ^ 2 * (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) = z ^ 2 * (d * p) := by
        rw [← h1, h2]
        have hzp : z * p = y := mul_div_cancel₀ _ (ne_of_gt hz_pos)
        calc (n : ℝ) * y = (z * d) * (z * p) := by rw [hzd, hzp]
          _ = z ^ 2 * (d * p) := by ring
      exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hz_pos)) h3
    have hNsq_eq : Nsq' = d * e := by
      simp only [e]
      exact (mul_div_cancel₀ _ (ne_of_gt hd)).symm
    have : (∑ i : Fin n, b i ^ 2 - d ^ 2 / (n : ℝ)) + d + Nsq' = d * (1 + p + e) := by
      rw [hb_var, hNsq_eq]; ring
    linarith
  -- Per-q master inequalities from eq. (7.11)
  have hper_q : ∀ q : ℝ, 0 < q → q < 1 →
      let Q := fun i => (1 - q) + q * T i
      let w := fun i => (n : ℝ) * W_gauss Q i
      let c_q := ∑ i : Fin n, W_gauss Q i * T i - 1
      let κ_q := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
      let η := N * (1 - q) / (2 * u * z * q)
      0 ≤ κ_q ∧ κ_q ≤ q * c_q ∧ 0 ≤ c_q ∧
      c_q ≤ z / 2 - 1 + z * η ∧
      1 / 2 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z) ≤ η ∧
      u * z * (1 - q * (1 + p + e) / 2) ≤ N * (1 - q) / q := by
    intro q hq0 hq1
    set s : ℝ := 1 - q
    set Q : Fin n → ℝ := fun i => s + q * T i
    set w : Fin n → ℝ := fun i => (n : ℝ) * W_gauss Q i
    set c_q : ℝ := ∑ i : Fin n, W_gauss Q i * T i - 1
    set κ_q : ℝ := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
    set η : ℝ := N * s / (2 * u * z * q)
    have hs0 : 0 < s := by linarith
    have hQ_pos : ∀ i, 0 < Q i := fun i => by simp only [Q]; nlinarith [hT_nonneg i]
    have hQ_sum : ∑ i : Fin n, Q i = (n : ℝ) := by
      simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, hT_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    obtain ⟨_, hh_ge_1, hW_nn, hW_sum, _, _⟩ := gaussian_basic_props hn3 hQ_pos hQ_sum
    obtain ⟨hκ_nn, hκ_le, hc_nn⟩ := step4_kappa_le_c hn3 hT_nonneg hT_sum hq0 hq1
    change 0 ≤ κ_q at hκ_nn
    change κ_q ≤ q * c_q at hκ_le
    change 0 ≤ c_q at hc_nn
    have h711 := step2_ellipsoidal_7_11 hn3 ha' hBζ_diag hfourier hb_nonneg htrB hd hq0 hq1
    change u * z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) ≤
        N * (s / q) ^ 2 * (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) at h711
    have hRHS_ub :
        N * (s / q) ^ 2 * (((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1) ≤
          N * s / q := by
      have hinv_le : (∑ i : Fin n, (Q i)⁻¹) / (n : ℝ) ≤ s⁻¹ := by
        rw [div_le_iff₀ (by linarith)]
        have hsum_le : ∑ i : Fin n, (Q i)⁻¹ ≤ ∑ _i : Fin n, s⁻¹ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hQs : s ≤ Q i := by simp only [Q]; nlinarith [hT_nonneg i]
          exact inv_anti₀ hs0 hQs
        have hconst : ∑ _i : Fin n, s⁻¹ = (n : ℝ) * s⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        linarith
      have hdiv_le : ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q ≤ s⁻¹ := by
        have hnn : 0 ≤ (∑ i : Fin n, (Q i)⁻¹) / (n : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (le_of_lt (hQ_pos i)))
            (by linarith)
        have h1 : ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q ≤
            (∑ i : Fin n, (Q i)⁻¹) / (n : ℝ) := div_le_self hnn hh_ge_1
        linarith
      have hsub : ((∑ i : Fin n, (Q i)⁻¹) / (n : ℝ)) / h_gauss Q - 1 ≤ q / s := by
        have hsq : s⁻¹ - 1 = q / s := by
          apply mul_right_cancel₀ (ne_of_gt hs0)
          rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hs0), one_mul, div_mul_cancel₀ _ (ne_of_gt hs0)]
          simp only [s]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ N * (s / q) ^ 2)
      have hrew : N * (s / q) ^ 2 * (q / s) = N * s / q := by
        field_simp [hq0.ne', hs0.ne']
      linarith
    have h711_simp : u * z * (2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) ≤ N * s / q :=
      le_trans h711 hRHS_ub
    have hWm_b : (1 + c_q) / z ≤ ∑ i : Fin n, W_gauss Q i * (b i - ζ i) := by
      have h1 : ∑ i : Fin n, W_gauss Q i * b i ≤ ∑ i : Fin n, W_gauss Q i * (b i - ζ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [hW_nn i, hζ_neg i]
      have h2 : ∑ i : Fin n, W_gauss Q i * b i = (1 + c_q) / z := by
        have h3 : z * ∑ i : Fin n, W_gauss Q i * b i = ∑ i : Fin n, W_gauss Q i * T i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [T]; ring
        have h4 : ∑ i : Fin n, W_gauss Q i * T i = 1 + c_q := by simp only [c_q]; ring
        rw [eq_div_iff (ne_of_gt hz_pos), mul_comm, h3, h4]
      linarith
    have h2η_eq : (N * s / q) / (u * z) = 2 * η := by
      simp only [η]
      field_simp [hq0.ne', hu_pos.ne', hz_pos.ne']
    have hc_ub : c_q ≤ z / 2 - 1 + z * η := by
      have h1 : u * z * (2 * ((1 + c_q) / z) - 1) ≤ N * s / q := by
        have := mul_le_mul_of_nonneg_left (by linarith : 2 * ((1 + c_q) / z) - 1 ≤
          2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) (le_of_lt (mul_pos hu_pos hz_pos))
        linarith
      have h2 : 2 * ((1 + c_q) / z) - 1 ≤ 2 * η := by
        have hdiv := (le_div_iff₀ (mul_pos hu_pos hz_pos)).mpr (by linarith :
          (2 * ((1 + c_q) / z) - 1) * (u * z) ≤ N * s / q)
        linarith
      have h3 : 2 * (1 + c_q) - z ≤ 2 * z * η := by
        have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hz_pos)
        have hrew : z * (2 * ((1 + c_q) / z) - 1) = 2 * (1 + c_q) - z := by
          calc z * (2 * ((1 + c_q) / z) - 1) = 2 * (z * ((1 + c_q) / z)) - z := by ring
            _ = 2 * (1 + c_q) - z := by rw [mul_div_cancel₀ _ (ne_of_gt hz_pos)]
        linarith
      linarith
    have hWm_cs :
        1 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z) ≤
          ∑ i : Fin n, W_gauss Q i * (b i - ζ i) := by
      have hw_sum : ∑ i : Fin n, w i = (n : ℝ) := by
        simp only [w, ← Finset.mul_sum, hW_sum, mul_one]
      have hWb : ∑ i : Fin n, W_gauss Q i * b i = (1 + c_q) / z := by
        have h3 : z * ∑ i : Fin n, W_gauss Q i * b i = ∑ i : Fin n, W_gauss Q i * T i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [T]; ring
        have h4 : ∑ i : Fin n, W_gauss Q i * T i = 1 + c_q := by simp only [c_q]; ring
        rw [eq_div_iff (ne_of_gt hz_pos), mul_comm, h3, h4]
      have hWζ_id :
          -∑ i : Fin n, W_gauss Q i * ζ i =
            a' / (n : ℝ) - (∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))) / (n : ℝ) := by
        have h1 :
            ∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ)) =
              (n : ℝ) * (∑ i : Fin n, W_gauss Q i * ζ i) + a' := by
          calc ∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))
              = ∑ i : Fin n, (w i * ζ i + (a' / (n : ℝ)) * w i - ζ i - a' / (n : ℝ)) :=
                  Finset.sum_congr rfl fun i _ => by ring
            _ = (∑ i : Fin n, w i * ζ i) + (a' / (n : ℝ)) * (∑ i : Fin n, w i) -
                  (∑ i : Fin n, ζ i) - (n : ℝ) * (a' / (n : ℝ)) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (n : ℝ) * (∑ i : Fin n, W_gauss Q i * ζ i) + a' := by
                  have hwζ : ∑ i : Fin n, w i * ζ i = (n : ℝ) * ∑ i : Fin n, W_gauss Q i * ζ i := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
                  rw [hwζ, hw_sum, hζ_sum, mul_div_cancel₀ _ hn0, div_mul_cancel₀ _ hn0]
                  ring
        apply mul_right_cancel₀ hn0
        rw [h1, sub_mul, div_mul_cancel₀ _ hn0, div_mul_cancel₀ _ hn0]
        ring
      have han_eq : a' / (n : ℝ) = 1 - 1 / z := by
        have h1z : 1 / z = d / (n : ℝ) := by simp only [z]; rw [one_div_div]
        rw [h1z]
        apply mul_right_cancel₀ hn0
        rw [div_mul_cancel₀ _ hn0, sub_mul, one_mul, div_mul_cancel₀ _ hn0]
        simp only [d]; ring
      have hWm_eq :
          ∑ i : Fin n, W_gauss Q i * (b i - ζ i) =
            1 + c_q / z - (∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))) / (n : ℝ) := by
        have hsplit :
            ∑ i : Fin n, W_gauss Q i * (b i - ζ i) =
              (∑ i : Fin n, W_gauss Q i * b i) + (-∑ i : Fin n, W_gauss Q i * ζ i) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hWb, hWζ_id, han_eq]
        ring
      have hcs := finset_cauchy_schwarz (fun i => w i - 1) (fun i => ζ i + a' / (n : ℝ))
      have hcs_div :
          ((∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))) / (n : ℝ)) ^ 2 ≤
            κ_q * (1 + p + e) / z := by
        have h1 :
            ((∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))) / (n : ℝ)) ^ 2 ≤
              κ_q * ((∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2) / (n : ℝ)) := by
          have hrew :
              κ_q * ((∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2) / (n : ℝ)) =
                ((∑ i : Fin n, (w i - 1) ^ 2) * (∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2)) /
                  (n : ℝ) ^ 2 := by
            simp only [κ_q]
            ring
          rw [div_pow, hrew]
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
        have h2 : (∑ i : Fin n, (ζ i + a' / (n : ℝ)) ^ 2) / (n : ℝ) ≤ (1 + p + e) / z := by
          have hdz : d * (1 + p + e) / (n : ℝ) = (1 + p + e) / z := by
            rw [div_eq_div_iff hn0 (ne_of_gt hz_pos)]
            have hzd : z * d = (n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd)
            calc d * (1 + p + e) * z = (z * d) * (1 + p + e) := by ring
              _ = (1 + p + e) * (n : ℝ) := by rw [hzd]; ring
          rw [← hdz]
          exact div_le_div_of_nonneg_right hζ_norm (by linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 hκ_nn
        have h4 : κ_q * ((1 + p + e) / z) = κ_q * (1 + p + e) / z := by ring
        linarith
      have hrad_nn : 0 ≤ κ_q * (1 + p + e) / z := by positivity
      have hcs_rt :
          (∑ i : Fin n, (w i - 1) * (ζ i + a' / (n : ℝ))) / (n : ℝ) ≤
            Real.sqrt (κ_q * (1 + p + e) / z) := by
        nlinarith [Real.sq_sqrt hrad_nn, Real.sqrt_nonneg (κ_q * (1 + p + e) / z)]
      linarith
    have hsqrt_ineq : 1 / 2 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z) ≤ η := by
      have h1 :
          u * z * (2 * (1 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z)) - 1) ≤ N * s / q := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          2 * (1 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z)) - 1 ≤
            2 * ∑ i : Fin n, W_gauss Q i * (b i - ζ i) - 1) (le_of_lt (mul_pos hu_pos hz_pos))
        linarith
      have h2 := (le_div_iff₀ (mul_pos hu_pos hz_pos)).mpr (by linarith :
        (2 * (1 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z)) - 1) * (u * z) ≤ N * s / q)
      linarith
    have hamgm : u * z * (1 - q * (1 + p + e) / 2) ≤ N * s / q := by
      have hrad1 : κ_q * (1 + p + e) / z ≤ q * c_q * (1 + p + e) / z := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le (by linarith))
          (le_of_lt hz_pos)
      have hrt_le : Real.sqrt (κ_q * (1 + p + e) / z) ≤ Real.sqrt (q * c_q * (1 + p + e) / z) :=
        Real.sqrt_le_sqrt hrad1
      have hsq_ge :
          -q * (1 + p + e) / 4 ≤ c_q / z - Real.sqrt (q * c_q * (1 + p + e) / z) := by
        have hrad2_nn : 0 ≤ q * c_q * (1 + p + e) / z := by positivity
        have hrt2 : Real.sqrt (q * c_q * (1 + p + e) / z) ^ 2 = q * c_q * (1 + p + e) / z :=
          Real.sq_sqrt hrad2_nn
        have hcz_nn : 0 ≤ c_q / z := by positivity
        have hqpe_nn : 0 ≤ q * (1 + p + e) := by positivity
        have hprod :
            Real.sqrt (c_q / z) * Real.sqrt (q * (1 + p + e)) =
              Real.sqrt (q * c_q * (1 + p + e) / z) := by
          rw [← Real.sqrt_mul hcz_nn]
          congr 1
          ring
        nlinarith [sq_nonneg (Real.sqrt (c_q / z) - Real.sqrt (q * (1 + p + e)) / 2),
          Real.sq_sqrt hcz_nn, Real.sq_sqrt hqpe_nn]
      have h1 : 1 - q * (1 + p + e) / 2 ≤ 2 * η := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hu_pos hz_pos))
      have hrew : u * z * (2 * η) = N * s / q := by
        rw [← h2η_eq, mul_div_cancel₀ _ (mul_ne_zero (ne_of_gt hu_pos) (ne_of_gt hz_pos))]
      linarith
    exact ⟨hκ_nn, hκ_le, hc_nn, hc_ub, hsqrt_ineq, hamgm⟩
  -- Deduce 1 ≤ p + e and 2 * z * (z - 1) < n * (p + e)
  have hpe_ge_1 : 1 ≤ p + e := by
    by_contra hlt
    push_neg at hlt
    set δ : ℝ := min (1 / 2) (u * z * (1 - (p + e)) / (4 * N + 1))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (div_pos (mul_pos (mul_pos hu_pos hz_pos) (by linarith)) (by positivity))
    have hq0 : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (u * z * (1 - (p + e)) / (4 * N + 1))]
    have hq1 : 1 - δ < 1 := by linarith
    have hq_ge : 1 / 2 ≤ 1 - δ := by
      linarith [min_le_left (1 / 2) (u * z * (1 - (p + e)) / (4 * N + 1))]
    have h6 := (hper_q (1 - δ) hq0 hq1).2.2.2.2.2
    have hL : u * z * ((1 - (p + e)) / 2) ≤ u * z * (1 - (1 - δ) * (1 + p + e) / 2) := by
      have : (1 - (p + e)) / 2 ≤ 1 - (1 - δ) * (1 + p + e) / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hu_pos hz_pos))
    have hR : N * (1 - (1 - δ)) / (1 - δ) < u * z * ((1 - (p + e)) / 2) := by
      have h1 : 1 - (1 - δ) = δ := by ring
      rw [h1]
      have h2 : N * δ / (1 - δ) ≤ 2 * N * δ := by
        rw [div_le_iff₀ hq0]
        nlinarith only [hq_ge, mul_pos hN_pos hδ_pos]
      have h3 : δ * (4 * N + 1) ≤ u * z * (1 - (p + e)) :=
        (le_div_iff₀ (by positivity : 0 < 4 * N + 1)).mp (min_le_right _ _)
      nlinarith
    linarith
  have hnpe : 2 * z * (z - 1) < (n : ℝ) * (p + e) := by
    set q0 : ℝ := 1 / (1 + p + e)
    have h1pe : 2 ≤ 1 + p + e := by linarith
    have hq0_pos : 0 < q0 := div_pos (by norm_num) (by linarith)
    have hq0_lt : q0 < 1 := by
      simp only [q0]
      rw [div_lt_one (by linarith)]
      linarith
    have h6 := (hper_q q0 hq0_pos hq0_lt).2.2.2.2.2
    have hq0_mul : q0 * (1 + p + e) = 1 :=
      one_div_mul_cancel (by linarith : 1 + p + e ≠ 0)
    have hL : u * z * (1 - q0 * (1 + p + e) / 2) = u * z / 2 := by
      rw [hq0_mul]
      ring
    have hR : N * (1 - q0) / q0 = N * (p + e) := by
      have h1 : (1 - q0) / q0 = p + e := by
        rw [div_eq_iff (ne_of_gt hq0_pos)]
        apply mul_right_cancel₀ (by linarith : 1 + p + e ≠ 0)
        rw [sub_mul, one_mul, mul_assoc, hq0_mul]
        ring
      rw [mul_div_assoc, h1]
    rw [hL, hR] at h6
    have hu_eq : u = z - 1 := by linarith
    rw [hu_eq] at h6
    nlinarith
  -- Assume for contradiction that e ≤ 1 / 2
  by_contra hnot
  push_neg at hnot
  have he_le : e ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
  -- Show 2 < z
  have hz_gt_2 : 2 < z := by
    by_contra hle
    have hz2 : z = 2 := le_antisymm (not_lt.mp hle) hz_ge_2
    set M : ℝ := 1 + p + e
    set δ : ℝ := min (1 / 2) (u * z / (4 * N * (16 * M + 4) + 1))
    have hM_pos : 0 < M := by linarith
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (div_pos (mul_pos hu_pos hz_pos) (by positivity))
    have hq_ge : 1 / 2 ≤ 1 - δ := by
      linarith [min_le_left (1 / 2) (u * z / (4 * N * (16 * M + 4) + 1))]
    have hq0 : 0 < 1 - δ := by linarith
    have hq1 : 1 - δ < 1 := by linarith
    obtain ⟨hκ_nn, hκ_le, hc_nn, hc_ub, hsqrt, _⟩ := hper_q (1 - δ) hq0 hq1
    set c_d : ℝ := ∑ i : Fin n, W_gauss (fun k => (1 - (1 - δ)) + (1 - δ) * T k) i * T i - 1
    set κ_d : ℝ :=
      (∑ i : Fin n, ((n : ℝ) * W_gauss (fun k => (1 - (1 - δ)) + (1 - δ) * T k) i - 1) ^ 2) /
        (n : ℝ)
    set η : ℝ := N * (1 - (1 - δ)) / (2 * u * z * (1 - δ))
    change 0 ≤ κ_d at hκ_nn
    change κ_d ≤ (1 - δ) * c_d at hκ_le
    change 0 ≤ c_d at hc_nn
    change c_d ≤ z / 2 - 1 + z * η at hc_ub
    change 1 / 2 + c_d / z - Real.sqrt (κ_d * (1 + p + e) / z) ≤ η at hsqrt
    have hη_lt : η < 1 / (16 * M + 4) := by
      have h1 : 1 - (1 - δ) = δ := by ring
      have huz_pos : 0 < u * z := mul_pos hu_pos hz_pos
      have hden : u * z ≤ 2 * u * z * (1 - δ) := by nlinarith only [hq_ge, huz_pos]
      have h2 : η ≤ N * δ / (u * z) := by
        simp only [η, h1]
        exact div_le_div_of_nonneg_left (mul_nonneg hN_pos.le hδ_pos.le) huz_pos hden
      have hM16 : 0 < 16 * M + 4 := by linarith only [hM_pos]
      have hden4 : 0 < 4 * N * (16 * M + 4) + 1 := by nlinarith only [hN_pos, hM16]
      have h3 : δ * (4 * N * (16 * M + 4) + 1) ≤ u * z :=
        (le_div_iff₀ hden4).mp (min_le_right _ _)
      have h4 : N * δ / (u * z) < 1 / (16 * M + 4) := by
        rw [div_lt_div_iff₀ huz_pos hM16]
        nlinarith only [h3, mul_pos hN_pos hδ_pos, hδ_pos, hM16]
      linarith only [h2, h4]
    have hη_quarter : η < 1 / 4 := by
      have hM16 : 4 < 16 * M + 4 := by linarith only [hM_pos]
      have : 1 / (16 * M + 4) < 1 / 4 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hM16
      linarith only [hη_lt, this]
    have hc_le_2η : c_d ≤ 2 * η := by
      have : z / 2 - 1 + z * η = 2 * η := by rw [hz2]; ring
      linarith only [hc_ub, this]
    have hκ_le_2η : κ_d ≤ 2 * η := by nlinarith only [hκ_le, hc_le_2η, hc_nn, hq1]
    have hrad_le : κ_d * (1 + p + e) / z ≤ η * M := by
      rw [hz2]
      change κ_d * M / 2 ≤ η * M
      nlinarith only [hκ_le_2η, hM_pos]
    have hηM_lt : η * M < (1 / 4) ^ 2 := by
      have hM16 : 0 < 16 * M + 4 := by linarith only [hM_pos]
      have h1 : η * (16 * M + 4) < 1 := (lt_div_iff₀ hM16).mp hη_lt
      have hη_pos : 0 < η := by
        simp only [η]
        have h2 : (0 : ℝ) < 2 := by norm_num
        exact div_pos (mul_pos hN_pos (by linarith only [hq1]))
          (mul_pos (mul_pos (mul_pos h2 hu_pos) hz_pos) hq0)
      nlinarith only [h1, hη_pos, hM_pos]
    have hrt_lt : Real.sqrt (κ_d * (1 + p + e) / z) < 1 / 4 := by
      have hnn : 0 ≤ κ_d * (1 + p + e) / z :=
        div_nonneg (mul_nonneg hκ_nn (by linarith only [hp_pos, he_nn])) hz_pos.le
      nlinarith only [hrad_le, hηM_lt, Real.sq_sqrt hnn, Real.sqrt_nonneg (κ_d * (1 + p + e) / z)]
    have hcz_nn : 0 ≤ c_d / z := div_nonneg hc_nn (le_of_lt hz_pos)
    linarith only [hsqrt, hη_quarter, hrt_lt, hcz_nn]
  -- Show p < 0.88 using the cubic 2 r³ - 9 r² + 8 r + 9 > 0
  have hp_lt : p < 88 / 100 := by
    by_contra hge
    push_neg at hge
    set r : ℝ := Real.sqrt (z - 1)
    have hr_sq : r ^ 2 = z - 1 := Real.sq_sqrt (by linarith only [hz_gt_2])
    have hr_gt_1 : 1 < r := by
      nlinarith only [hr_sq, hz_gt_2, Real.sqrt_nonneg (z - 1)]
    have hr_pos : 0 < r := by linarith only [hr_gt_1]
    have hyn_lt : y / (n : ℝ) < (69 / 88) * p ^ 2 / r ^ 2 := by
      have hzn : z / (n : ℝ) < (p + 1 / 2) / (2 * r ^ 2) := by
        rw [div_lt_div_iff₀ (by linarith only [hnR]) (by positivity)]
        nlinarith only [hnpe, hr_sq, he_le, hnR]
      have hy_eq : y / (n : ℝ) = p * (z / (n : ℝ)) := by
        simp only [p]
        field_simp [ne_of_gt hz_pos, hn0]
      have hp12 : p + 1 / 2 ≤ (69 / 44) * p := by linarith only [hge]
      have h1 : p * ((p + 1 / 2) / (2 * r ^ 2)) ≤ (69 / 88) * p ^ 2 / r ^ 2 := by
        have hrew : p * ((p + 1 / 2) / (2 * r ^ 2)) = p * (p + 1 / 2) / (2 * r ^ 2) := by ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hp12, mul_pos hp_pos (sq_pos_of_pos hr_pos)]
      have h2 := mul_lt_mul_of_pos_left hzn hp_pos
      linarith only [hy_eq, h1, h2]
    have hsqrt_ub : (401 / 100) * Real.sqrt (y / (n : ℝ)) ≤ (36 / 10) * p / r := by
      have hyn_nn : 0 ≤ y / (n : ℝ) := div_nonneg hy_pos.le (by linarith only [hnR])
      have hsq1 : ((401 / 100) * Real.sqrt (y / (n : ℝ))) ^ 2 ≤ ((36 / 10) * p / r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hyn_nn, div_pow ((36 / 10 : ℝ) * p) r]
        have h1 : (401 / 100 : ℝ) ^ 2 * (y / (n : ℝ)) ≤
            (401 / 100 : ℝ) ^ 2 * ((69 / 88) * p ^ 2 / r ^ 2) :=
          mul_le_mul_of_nonneg_left (le_of_lt hyn_lt) (by norm_num)
        have h2 : (401 / 100 : ℝ) ^ 2 * ((69 / 88) * p ^ 2 / r ^ 2) ≤ ((36 / 10) * p) ^ 2 / r ^ 2 := by
          have hrew : (401 / 100 : ℝ) ^ 2 * ((69 / 88) * p ^ 2 / r ^ 2) =
              ((401 / 100 : ℝ) ^ 2 * (69 / 88) * p ^ 2) / r ^ 2 := by ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg p]) (sq_nonneg r)
        exact le_trans h1 h2
      nlinarith only [hsq1, Real.sqrt_nonneg (y / (n : ℝ)),
        div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 10) (le_of_lt hp_pos)) (le_of_lt hr_pos)]
    have h1918 : 19 / 18 ≤ (12 / 10) * p := by linarith only [hge]
    set Mr : ℝ := 12 / 10 + (36 / 10) / r
    have hMr_pos : 0 < Mr := by simp only [Mr]; positivity
    have hfactor : 19 / 18 + (401 / 100) * Real.sqrt (y / (n : ℝ)) ≤ p * Mr := by
      have : p * Mr = (12 / 10) * p + (36 / 10) * p / r := by simp only [Mr]; ring
      linarith only [h1918, hsqrt_ub, this]
    have hcubic : 63 / 16 ≤ 2 * r ^ 3 - 9 * r ^ 2 + 8 * r + 9 := by
      have hid : 2 * r ^ 3 - 9 * r ^ 2 + 8 * r + 9 =
          2 * r * (r - 5 / 2) ^ 2 + (r - 9 / 4) ^ 2 + 63 / 16 := by ring
      rw [hid]
      nlinarith only [hr_pos, sq_nonneg (r - 5 / 2), sq_nonneg (r - 9 / 4)]
    set gap : ℝ := (63 / 16) / (5 * r)
    have hgap_pos : 0 < gap := div_pos (by norm_num) (by linarith only [hr_pos])
    have hgap_ineq : ((z - 2) / 2) * Mr ≤ z - gap := by
      have hz_r : z = r ^ 2 + 1 := by linarith only [hr_sq]
      have hid : z - ((z - 2) / 2) * Mr = (2 * r ^ 3 - 9 * r ^ 2 + 8 * r + 9) / (5 * r) := by
        rw [eq_div_iff (by positivity : 5 * r ≠ 0), hz_r]
        simp only [Mr]
        have h1 : (36 / 10 : ℝ) / r * (5 * r) = 18 := by
          calc (36 / 10 : ℝ) / r * (5 * r) = 5 * ((36 / 10 : ℝ) / r * r) := by ring
            _ = 18 := by rw [div_mul_cancel₀ _ (ne_of_gt hr_pos)]; norm_num
        calc (r ^ 2 + 1 - (r ^ 2 + 1 - 2) / 2 * (12 / 10 + 36 / 10 / r)) * (5 * r)
            = (r ^ 2 + 1 - (r ^ 2 - 1) / 2 * (12 / 10)) * (5 * r) -
                ((r ^ 2 - 1) / 2) * (36 / 10 / r * (5 * r)) := by ring
          _ = (r ^ 2 + 1 - (r ^ 2 - 1) / 2 * (12 / 10)) * (5 * r) -
                ((r ^ 2 - 1) / 2) * 18 := by rw [h1]
          _ = 2 * r ^ 3 - 9 * r ^ 2 + 8 * r + 9 := by ring
      have hdiv : gap ≤ (2 * r ^ 3 - 9 * r ^ 2 + 8 * r + 9) / (5 * r) :=
        div_le_div_of_nonneg_right hcubic (by linarith only [hr_pos])
      linarith only [hid, hdiv]
    have hzm1_pos : 0 < z - 1 := by linarith only [hz_gt_2]
    have hden_s0 : 0 < 2 * (z + N * Mr / (z - 1) + 1) := by positivity
    set s0 : ℝ := min (1 / 2) (gap / (2 * (z + N * Mr / (z - 1) + 1)))
    have hs0_pos : 0 < s0 :=
      lt_min (by norm_num) (div_pos hgap_pos hden_s0)
    have hq_ge : 1 / 2 ≤ 1 - s0 := by
      linarith only [min_le_left (1 / 2) (gap / (2 * (z + N * Mr / (z - 1) + 1)))]
    have hq0 : 0 < 1 - s0 := by linarith only [hq_ge]
    have hq1 : 1 - s0 < 1 := by linarith only [hs0_pos]
    have hcs := step4_cauchy_schwarz_ratio hn hT_nonneg hT_sum hT_nonconst hq0 hq1
    obtain ⟨_, _, hc_nn, hc_ub, _, _⟩ := hper_q (1 - s0) hq0 hq1
    set c0 : ℝ := ∑ i : Fin n, W_gauss (fun k => (1 - (1 - s0)) + (1 - s0) * T k) i * T i - 1
    change (1 - s0) * y ≤ c0 * (19 / 18 + (401 / 100) * Real.sqrt (y / (n : ℝ))) at hcs
    change 0 ≤ c0 at hc_nn
    change c0 ≤ z / 2 - 1 + z * (N * (1 - (1 - s0)) / (2 * u * z * (1 - s0))) at hc_ub
    have hqz : (1 - s0) * z ≤ c0 * Mr := by
      have h1 : (1 - s0) * (z * p) ≤ c0 * (p * Mr) := by
        have hy_zp : y = z * p := (mul_div_cancel₀ _ (ne_of_gt hz_pos)).symm
        rw [← hy_zp]
        exact le_trans hcs (mul_le_mul_of_nonneg_left hfactor hc_nn)
      nlinarith only [h1, hp_pos]
    have hη_eq : z * (N * (1 - (1 - s0)) / (2 * u * z * (1 - s0))) =
        N * s0 / (2 * (z - 1) * (1 - s0)) := by
      have hu_eq : u = z - 1 := by linarith only [hz_eq]
      have h1 : 1 - (1 - s0) = s0 := by ring
      have hd1 : 2 * (z - 1) * z * (1 - s0) ≠ 0 := by positivity
      have hd2 : 2 * (z - 1) * (1 - s0) ≠ 0 := by positivity
      rw [h1, hu_eq, mul_div_assoc', div_eq_div_iff hd1 hd2]
      ring
    have hc_ub' : c0 ≤ (z - 2) / 2 + N * s0 / (2 * (z - 1) * (1 - s0)) := by
      have : z / 2 - 1 = (z - 2) / 2 := by ring
      linarith only [hc_ub, hη_eq, this]
    have h2 : (1 - s0) * z ≤ z - gap + (N * s0 / (2 * (z - 1) * (1 - s0))) * Mr := by
      have hmul := mul_le_mul_of_nonneg_right hc_ub' (le_of_lt hMr_pos)
      linarith only [hqz, hmul, hgap_ineq]
    have h3 : N * s0 / (2 * (z - 1) * (1 - s0)) * Mr ≤ s0 * (N * Mr / (z - 1)) := by
      have hden : z - 1 ≤ 2 * (z - 1) * (1 - s0) := by nlinarith only [hq_ge, hzm1_pos]
      have hdiv : N * s0 / (2 * (z - 1) * (1 - s0)) ≤ N * s0 / (z - 1) :=
        div_le_div_of_nonneg_left (mul_nonneg hN_pos.le hs0_pos.le) hzm1_pos hden
      have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hMr_pos)
      have hrew : (N * s0 / (z - 1)) * Mr = s0 * (N * Mr / (z - 1)) := by ring
      linarith only [hmul, hrew]
    have h4 : gap ≤ s0 * (z + N * Mr / (z - 1)) := by linarith only [h2, h3]
    have h5 : s0 * (2 * (z + N * Mr / (z - 1) + 1)) ≤ gap :=
      (le_div_iff₀ hden_s0).mp (min_le_right _ _)
    have hnmr_nn : 0 ≤ N * Mr / (z - 1) := by positivity
    nlinarith only [h4, h5, hs0_pos, hz_pos, hnmr_nn]
  -- Deduce z * (z - 1) < 0.69 * n, z / n < 0.105, y / n < 0.0924
  have hzz1 : z * (z - 1) < (69 / 100) * (n : ℝ) := by nlinarith only [hnpe, hp_lt, he_le, hnR]
  have hzn_lt : z / (n : ℝ) < 105 / 1000 := by
    by_contra hge
    push_neg at hge
    have hz_ge : (105 / 1000) * (n : ℝ) ≤ z := (le_div_iff₀ (by linarith only [hnR])).mp hge
    have h1 : (105 / 1000 : ℝ) * (n : ℝ) * ((105 / 1000) * (n : ℝ) - 1) ≤ z * (z - 1) := by
      nlinarith only [hz_ge, hnR]
    nlinarith only [h1, hzz1, hnR]
  have hyn_lt : y / (n : ℝ) < 924 / 10000 := by
    have hy_eq : y / (n : ℝ) = p * (z / (n : ℝ)) := by
      simp only [p]
      rw [div_mul_div_comm, div_eq_div_iff hn0 (mul_ne_zero hz_pos.ne' hn0)]
      ring
    rw [hy_eq]
    nlinarith only [hp_pos, hp_lt, hzn_lt, div_nonneg hz_pos.le (by linarith only [hnR])]
  -- Choose a single explicit q close to 1 and derive e > 1/2
  set C_eta : ℝ := N / (u * z) + 1
  have hC_pos : 0 < C_eta := by positivity
  set s1 : ℝ :=
    min (1 / 1000)
      (min (1 / (10 * z * C_eta))
        (min ((n : ℝ) / (2000 * z * C_eta)) (1 / (4 * z * (p + 1)))))
  have hs1_pos : 0 < s1 :=
    lt_min (by norm_num)
      (lt_min (div_pos (by norm_num) (by positivity))
        (lt_min (div_pos (by linarith) (by positivity))
          (div_pos (by norm_num) (by positivity))))
  have hs1_1 : s1 ≤ 1 / 1000 := min_le_left _ _
  have hs1_2 : s1 ≤ 1 / (10 * z * C_eta) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs1_3 : s1 ≤ (n : ℝ) / (2000 * z * C_eta) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs1_4 : s1 ≤ 1 / (4 * z * (p + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set q : ℝ := 1 - s1
  have hq_ge : 999 / 1000 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  set Q : Fin n → ℝ := fun i => (1 - q) + q * T i
  set w : Fin n → ℝ := fun i => (n : ℝ) * W_gauss Q i
  set c_q : ℝ := ∑ i : Fin n, W_gauss Q i * T i - 1
  set κ_q : ℝ := (∑ i : Fin n, (w i - 1) ^ 2) / (n : ℝ)
  set η : ℝ := N * (1 - q) / (2 * u * z * q)
  obtain ⟨hκ_nn, hκ_le, hc_nn, hc_ub, hsqrt, _⟩ := hper_q q hq0 hq1
  change 0 ≤ κ_q at hκ_nn
  change κ_q ≤ q * c_q at hκ_le
  change 0 ≤ c_q at hc_nn
  change c_q ≤ z / 2 - 1 + z * η at hc_ub
  change 1 / 2 + c_q / z - Real.sqrt (κ_q * (1 + p + e) / z) ≤ η at hsqrt
  have hη_nn : 0 ≤ η := by simp only [η]; exact div_nonneg (mul_nonneg hN_pos.le (by linarith only [hq1])) (by positivity)
  have hη_le_sC : η ≤ s1 * C_eta := by
    have h1q : 1 - q = s1 := by simp only [q]; ring
    simp only [η, h1q]
    have huz_pos : 0 < u * z := mul_pos hu_pos hz_pos
    have hden : u * z ≤ 2 * u * z * q := by nlinarith only [hq_ge, huz_pos]
    have h1 : N * s1 / (2 * u * z * q) ≤ N * s1 / (u * z) :=
      div_le_div_of_nonneg_left (mul_nonneg hN_pos.le hs1_pos.le) huz_pos hden
    have h2 : N * s1 / (u * z) = s1 * (N / (u * z)) := by ring
    simp only [C_eta]
    nlinarith only [h1, h2, hs1_pos]
  have h5zη : 5 * z * η ≤ 1 / 2 := by
    have h1 : s1 * (10 * z * C_eta) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 10 * z * C_eta)).mp hs1_2
    nlinarith only [hη_le_sC, h1, hz_pos]
  have h2zη : 2 * z * η ≤ (1 / 1000) * (n : ℝ) := by
    have h1 : s1 * (2000 * z * C_eta) ≤ (n : ℝ) :=
      (le_div_iff₀ (by positivity : 0 < 2000 * z * C_eta)).mp hs1_3
    nlinarith only [hη_le_sC, h1, hz_pos]
  have hs1p : s1 * p < 1 / (2 * z) := by
    have h1 : s1 * (4 * z * (p + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 4 * z * (p + 1))).mp hs1_4
    rw [lt_div_iff₀ (by linarith only [hz_pos] : 0 < 2 * z)]
    nlinarith only [h1, hs1_pos, hz_pos]
  have hη_lt_quarter : η < 1 / 4 := by nlinarith only [h5zη, hz_ge_2]
  have hc_lt_z2 : c_q < z / 2 := by nlinarith only [hc_ub, h5zη]
  have hκ_lt_z2 : κ_q < z / 2 := by nlinarith only [hκ_le, hc_lt_z2, hc_nn, hq1]
  have hκ_pos : 0 < κ_q := by
    by_contra hle
    have hκ0 : κ_q = 0 := le_antisymm (not_lt.mp hle) hκ_nn
    have hrt0 : Real.sqrt (κ_q * (1 + p + e) / z) = 0 := by rw [hκ0]; simp
    have hcz_nn : 0 ≤ c_q / z := div_nonneg hc_nn (le_of_lt hz_pos)
    linarith only [hsqrt, hrt0, hcz_nn, hη_lt_quarter]
  -- Verify difference-quotient ≥ 1/4 at this q
  have hdiff_quarter :
      ∀ i j : Fin n, T i < T j →
        (1 / 4 : ℝ) * (T j - T i) ≤ (n : ℝ) * (W_gauss Q j - W_gauss Q i) := by
    intro i j hij
    have hlb := step4_diff_quotient_lb hn hT_nonneg hT_sum hq0 hq1 i j hij
    change q * (2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2)) *
        (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ ^ 2 * (T j - T i) ≤
      (n : ℝ) * (W_gauss Q j - W_gauss Q i) at hlb
    have hsqrt_8yn : Real.sqrt (8 * y / (n : ℝ)) ≤ 86 / 100 := by
      have hnn : 0 ≤ 8 * y / (n : ℝ) := div_nonneg (mul_nonneg (by norm_num) hy_pos.le) (by linarith only [hnR])
      have hsq : 8 * y / (n : ℝ) ≤ (86 / 100) ^ 2 := by
        have : 8 * y / (n : ℝ) = 8 * (y / (n : ℝ)) := by ring
        linarith only [this, hyn_lt]
      nlinarith only [hsq, Real.sq_sqrt hnn, Real.sqrt_nonneg (8 * y / (n : ℝ))]
    have h1p_le : 1 + Real.sqrt (8 * y / (n : ℝ)) ≤ 186 / 100 := by linarith only [hsqrt_8yn]
    have h1p_pos : 0 < 1 + Real.sqrt (8 * y / (n : ℝ)) := by
      linarith only [Real.sqrt_nonneg (8 * y / (n : ℝ))]
    have hinv_sq : (100 / 186 : ℝ) ^ 2 ≤ (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ ^ 2 := by
      have h1 : (186 / 100 : ℝ)⁻¹ ≤ (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ :=
        inv_anti₀ h1p_pos h1p_le
      have h2 : (186 / 100 : ℝ)⁻¹ = 100 / 186 := by norm_num
      rw [h2] at h1
      nlinarith only [h1]
    have hnum_ge : (894 / 1000) * (n : ℝ) ≤ 2 * (ν - 1 - q * c_q) := by
      have hz_lt : z < (105 / 1000) * (n : ℝ) := (div_lt_iff₀ (by linarith only [hnR])).mp hzn_lt
      have hqc_le : q * c_q ≤ c_q := by nlinarith only [hq1, hc_nn]
      simp only [ν]
      linarith only [hnR, hz_lt, hqc_le, hc_ub, h2zη]
    have hfrac_ge : (894 / 1000) * (74 / 76) ≤ 2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2) := by
      rw [le_div_iff₀ (by linarith only [hnR])]
      nlinarith only [hnum_ge, hnR]
    have hcoeff_ge :
        1 / 4 ≤ q * (2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2)) *
          (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ ^ 2 := by
      have h1 : (999 / 1000) * ((894 / 1000) * (74 / 76)) ≤
          q * (2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2)) :=
        mul_le_mul hq_ge hfrac_ge (by norm_num) (le_of_lt hq0)
      have h2 : (999 / 1000) * ((894 / 1000) * (74 / 76)) * (100 / 186) ^ 2 ≤
          q * (2 * (ν - 1 - q * c_q) / ((n : ℝ) + 2)) *
            (1 + Real.sqrt (8 * y / (n : ℝ)))⁻¹ ^ 2 :=
        mul_le_mul h1 hinv_sq (by norm_num) (by linarith only [h1])
      linarith only [h2]
    have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (by linarith only [hij] : 0 ≤ T j - T i)
    linarith only [hmul, hlb]
  have hcov_q := step4_cov_quarter hn3 hT_nonneg hT_sum hq0 hq1 hdiff_quarter
  change q * y ≤ c_q + 4 * (q * c_q - κ_q) at hcov_q
  -- Final squaring contradiction
  set Δ : ℝ := q * c_q - κ_q
  have hΔ_nn : 0 ≤ Δ := by simp only [Δ]; linarith only [hκ_le]
  have hc_sub_κ : Δ ≤ c_q - κ_q := by
    simp only [Δ]
    nlinarith only [hq1, hc_nn]
  have hy_div_z : y / z ≤ s1 * p + c_q / z + 4 * Δ / z := by
    have h1 : y = s1 * y + q * y := by simp only [q]; ring
    have h2 : s1 * y / z = s1 * p := by simp only [p]; ring
    have h3 : q * y / z ≤ (c_q + 4 * Δ) / z :=
      div_le_div_of_nonneg_right hcov_q (le_of_lt hz_pos)
    have h4 : y / z = s1 * y / z + q * y / z := by
      calc y / z = (s1 * y + q * y) / z := by rw [← h1]
        _ = s1 * y / z + q * y / z := add_div _ _ _
    have h5 : (c_q + 4 * Δ) / z = c_q / z + 4 * Δ / z := add_div _ _ _
    rw [h4, h2]
    linarith only [h3, h5]
  have hsq_step :
      (1 / 2 - η + c_q / z) ^ 2 ≤ κ_q * (1 + p + e) / z := by
    have hL_nn : 0 ≤ 1 / 2 - η + c_q / z := by
      have : 0 ≤ c_q / z := div_nonneg hc_nn (le_of_lt hz_pos)
      linarith only [hη_lt_quarter, this]
    have hrad_nn : 0 ≤ κ_q * (1 + p + e) / z :=
      div_nonneg (mul_nonneg hκ_nn (by linarith only [hp_pos, he_nn])) hz_pos.le
    have h1 : 1 / 2 - η + c_q / z ≤ Real.sqrt (κ_q * (1 + p + e) / z) := by linarith only [hsqrt]
    have h2 : (1 / 2 - η + c_q / z) ^ 2 ≤ Real.sqrt (κ_q * (1 + p + e) / z) ^ 2 := by
      nlinarith only [hL_nn, h1]
    rwa [Real.sq_sqrt hrad_nn] at h2
  have hmul_zκ :
      z * (1 / 2 - η) ^ 2 / κ_q + (1 - 2 * η) * c_q / κ_q + c_q ^ 2 / (κ_q * z) ≤
        1 + p + e := by
    have h1 : (z / κ_q) * (1 / 2 - η + c_q / z) ^ 2 ≤ (z / κ_q) * (κ_q * (1 + p + e) / z) :=
      mul_le_mul_of_nonneg_left hsq_step (div_nonneg (le_of_lt hz_pos) (le_of_lt hκ_pos))
    have hL :
        (z / κ_q) * (1 / 2 - η + c_q / z) ^ 2 =
          z * (1 / 2 - η) ^ 2 / κ_q + (1 - 2 * η) * c_q / κ_q + c_q ^ 2 / (κ_q * z) := by
      have h1' : (z / κ_q) * (c_q / z) = c_q / κ_q := by
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hκ_pos.ne' hz_pos.ne') (ne_of_gt hκ_pos)]
        ring
      have h2' : (z / κ_q) * (c_q / z) ^ 2 = c_q ^ 2 / (κ_q * z) := by
        rw [div_pow, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hκ_pos.ne' (pow_ne_zero 2 hz_pos.ne'))
          (mul_ne_zero hκ_pos.ne' hz_pos.ne')]
        ring
      calc (z / κ_q) * (1 / 2 - η + c_q / z) ^ 2
          = (z / κ_q) * (1 / 2 - η) ^ 2 + (1 - 2 * η) * ((z / κ_q) * (c_q / z)) +
              (z / κ_q) * (c_q / z) ^ 2 := by ring
        _ = (z / κ_q) * (1 / 2 - η) ^ 2 + (1 - 2 * η) * (c_q / κ_q) +
              c_q ^ 2 / (κ_q * z) := by rw [h1', h2']
        _ = z * (1 / 2 - η) ^ 2 / κ_q + (1 - 2 * η) * c_q / κ_q + c_q ^ 2 / (κ_q * z) := by ring
    have hR : (z / κ_q) * (κ_q * (1 + p + e) / z) = 1 + p + e := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hκ_pos.ne' hz_pos.ne')]
      ring
    linarith only [h1, hL, hR]
  have hz_term : (c_q + 1) / (2 * κ_q) - 3 * z * η / (2 * κ_q) ≤ z * (1 / 2 - η) ^ 2 / κ_q := by
    have hnum : (c_q + 1) / 2 - 3 * z * η / 2 ≤ z * (1 / 2 - η) ^ 2 := by
      nlinarith only [hc_ub, hz_pos, sq_nonneg η]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hκ_pos)
    have hrew : ((c_q + 1) / 2 - 3 * z * η / 2) / κ_q =
        (c_q + 1) / (2 * κ_q) - 3 * z * η / (2 * κ_q) := by
      rw [sub_div, div_div, div_div]
    linarith only [hdiv, hrew]
  have hmain_id :
      (c_q + 1) / (2 * κ_q) + c_q / κ_q + c_q ^ 2 / (κ_q * z) - 1 - c_q / z =
        1 / 2 + 1 / (2 * κ_q) + (3 / (2 * κ_q) + c_q / (κ_q * z)) * (c_q - κ_q) := by
    have hκ0 := ne_of_gt hκ_pos
    have hz0 := ne_of_gt hz_pos
    have h2κ0 : 2 * κ_q ≠ 0 := by positivity
    have hκz0 : κ_q * z ≠ 0 := by positivity
    apply mul_right_cancel₀ (mul_ne_zero h2κ0 hz0)
    have ha : (c_q + 1) / (2 * κ_q) * (2 * κ_q * z) = (c_q + 1) * z := by
      rw [← mul_assoc, div_mul_cancel₀ _ h2κ0]
    have hb : c_q / κ_q * (2 * κ_q * z) = 2 * c_q * z := by
      calc c_q / κ_q * (2 * κ_q * z) = (c_q / κ_q * κ_q) * (2 * z) := by ring
        _ = 2 * c_q * z := by rw [div_mul_cancel₀ _ hκ0]; ring
    have hc : c_q ^ 2 / (κ_q * z) * (2 * κ_q * z) = 2 * c_q ^ 2 := by
      calc c_q ^ 2 / (κ_q * z) * (2 * κ_q * z) = (c_q ^ 2 / (κ_q * z) * (κ_q * z)) * 2 := by ring
        _ = 2 * c_q ^ 2 := by rw [div_mul_cancel₀ _ hκz0]; ring
    have hd' : c_q / z * (2 * κ_q * z) = 2 * κ_q * c_q := by
      calc c_q / z * (2 * κ_q * z) = (c_q / z * z) * (2 * κ_q) := by ring
        _ = 2 * κ_q * c_q := by rw [div_mul_cancel₀ _ hz0]; ring
    have he' : (1 : ℝ) / (2 * κ_q) * (2 * κ_q * z) = z := by
      rw [← mul_assoc, div_mul_cancel₀ _ h2κ0, one_mul]
    have hf' : (3 : ℝ) / (2 * κ_q) * (2 * κ_q * z) = 3 * z := by
      rw [← mul_assoc, div_mul_cancel₀ _ h2κ0]
    have hg' : c_q / (κ_q * z) * (2 * κ_q * z) = 2 * c_q := by
      calc c_q / (κ_q * z) * (2 * κ_q * z) = (c_q / (κ_q * z) * (κ_q * z)) * 2 := by ring
        _ = 2 * c_q := by rw [div_mul_cancel₀ _ hκz0]; ring
    calc ((c_q + 1) / (2 * κ_q) + c_q / κ_q + c_q ^ 2 / (κ_q * z) - 1 - c_q / z) * (2 * κ_q * z)
        = (c_q + 1) / (2 * κ_q) * (2 * κ_q * z) + c_q / κ_q * (2 * κ_q * z) +
            c_q ^ 2 / (κ_q * z) * (2 * κ_q * z) - (2 * κ_q * z) - c_q / z * (2 * κ_q * z) := by ring
      _ = (c_q + 1) * z + 2 * c_q * z + 2 * c_q ^ 2 - 2 * κ_q * z - 2 * κ_q * c_q := by
            rw [ha, hb, hc, hd']
      _ = κ_q * z + z + (3 * z + 2 * c_q) * (c_q - κ_q) := by ring
      _ = (1 / 2) * (2 * κ_q * z) + 1 / (2 * κ_q) * (2 * κ_q * z) +
            (3 / (2 * κ_q) * (2 * κ_q * z) + c_q / (κ_q * z) * (2 * κ_q * z)) * (c_q - κ_q) := by
            rw [he', hf', hg']; ring
      _ = (1 / 2 + 1 / (2 * κ_q) + (3 / (2 * κ_q) + c_q / (κ_q * z)) * (c_q - κ_q)) *
            (2 * κ_q * z) := by ring
  have hΔ_nonneg : 0 ≤ (3 / (2 * κ_q) + c_q / (κ_q * z)) * (c_q - κ_q) - 4 * Δ / z := by
    have h1 : 3 / z ≤ 3 / (2 * κ_q) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hκ_pos]) (by linarith only [hκ_lt_z2])
    have h2 : 1 / z ≤ c_q / (κ_q * z) := by
      rw [div_le_div_iff₀ hz_pos (mul_pos hκ_pos hz_pos)]
      have hκ_le_c : κ_q ≤ c_q := by nlinarith only [hκ_le, hc_nn, hq1]
      nlinarith only [hκ_le_c, hz_pos]
    have h3 : 4 / z ≤ 3 / (2 * κ_q) + c_q / (κ_q * z) := by
      rw [show (4 : ℝ) / z = 3 / z + 1 / z by ring]
      exact add_le_add h1 h2
    have h4 : (4 / z) * Δ ≤ (3 / (2 * κ_q) + c_q / (κ_q * z)) * (c_q - κ_q) :=
      mul_le_mul h3 hc_sub_κ hΔ_nn (le_trans (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hz_pos.le) h3)
    have h5 : (4 / z) * Δ = 4 * Δ / z := by ring
    linarith only [h4, h5]
  have hrem_gt :
      1 / (2 * z) <
        1 / (2 * κ_q) - 3 * z * η / (2 * κ_q) - 2 * η * c_q / κ_q := by
    have hrew :
        1 / (2 * κ_q) - 3 * z * η / (2 * κ_q) - 2 * η * c_q / κ_q =
          (1 - 3 * z * η - 4 * η * c_q) / (2 * κ_q) := by
      have h1 : 2 * η * c_q / κ_q = 4 * η * c_q / (2 * κ_q) := by
        rw [div_eq_div_iff (ne_of_gt hκ_pos) (by linarith only [hκ_pos] : 2 * κ_q ≠ 0)]
        ring
      rw [h1, ← sub_div, ← sub_div]
    rw [hrew]
    have hnum : 1 / 2 ≤ 1 - 3 * z * η - 4 * η * c_q := by nlinarith only [h5zη, hη_nn, hc_lt_z2]
    have h1 : (1 / 2) / (2 * κ_q) ≤ (1 - 3 * z * η - 4 * η * c_q) / (2 * κ_q) :=
      div_le_div_of_nonneg_right hnum (by linarith only [hκ_pos])
    have h2 : 1 / (2 * z) < (1 / 2) / (2 * κ_q) := by
      rw [div_lt_div_iff₀ (by linarith only [hz_pos]) (by linarith only [hκ_pos])]
      linarith only [hκ_lt_z2]
    linarith only [h1, h2]
  have hp_eq : p = y / z := rfl
  have h12η : (1 - 2 * η) * c_q / κ_q = c_q / κ_q - 2 * η * c_q / κ_q := by ring
  linarith only [hmul_zκ, hz_term, hmain_id, hΔ_nonneg, hrem_gt, hy_div_z, hp_eq, h12η, hs1p, he_le]

/-! ### Main Theorem 7.1 Part 2 (pointwise threshold) -/

theorem thm_7_1_pointwise_threshold
    {n : ℕ} (hn : 2 ≤ n)
    (D : PointwiseCriticalData n)
    (hB_pos : ∀ v : Euc n, 0 ≤ matQuad D.B v)
    (hBζ_neg : ∀ v : Euc n, matQuad D.Bζ v ≤ 0) :
    74 ≤ n ∧ (1 / 2 : ℝ) * D.φ * ((n : ℝ) * D.φ - D.a) < D.Nsq := by
  obtain ⟨b, ζ, Bζ', hb_nn, htrB, hζ_neg, hζ_sum, hBζ_diag, hBζ_symm, hζ_frob, hfourier⟩ :=
    exists_normalized_diag hn D hB_pos hBζ_neg
  set a' : ℝ := D.a / D.φ
  set Nsq' : ℝ := D.Nsq / D.φ ^ 2
  have ha' : 0 < a' := div_pos D.ha D.hφ
  have hNsq' : 0 ≤ Nsq' := div_nonneg D.hNsq (sq_nonneg _)
  have htrBζ' : ∑ i : Fin n, Bζ' i i = -a' := by
    calc ∑ i : Fin n, Bζ' i i = ∑ i : Fin n, ζ i := Finset.sum_congr rfl fun i _ => hBζ_diag i
      _ = -a' := hζ_sum
  have hhardy := step1_radial_hardy hn ha' hBζ_symm htrB htrBζ' hfourier
  obtain ⟨hn3, hd, hT_nonconst⟩ := step1_n_ge_3_and_nonscalar hn ha' hb_nn htrB hhardy
  have hu1 :=
    step3_u_ge_one hn3 ha' hb_nn htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst
  have hn74 :=
    step3_dim_ge_74 hn3 ha' hb_nn htrB hζ_neg hζ_sum hBζ_diag hfourier hd hT_nonconst hu1
  have hNsq_gt :=
    step4_threshold_gt_half hn74 ha' hNsq' hb_nn htrB hζ_neg hζ_sum hBζ_diag hζ_frob hfourier
      hd hT_nonconst hu1
  refine ⟨hn74, ?_⟩
  have hφ2 : 0 < D.φ ^ 2 := sq_pos_of_pos D.hφ
  have hmul := mul_lt_mul_of_pos_left hNsq_gt hφ2
  have hL : D.φ ^ 2 * ((1 / 2 : ℝ) * ((n : ℝ) - a')) =
      (1 / 2 : ℝ) * D.φ * ((n : ℝ) * D.φ - D.a) := by
    have hφ0 := ne_of_gt D.hφ
    simp only [a']
    calc D.φ ^ 2 * ((1 / 2 : ℝ) * ((n : ℝ) - D.a / D.φ))
        = (1 / 2 : ℝ) * D.φ * ((n : ℝ) * D.φ - D.φ * (D.a / D.φ)) := by ring
      _ = (1 / 2 : ℝ) * D.φ * ((n : ℝ) * D.φ - D.a) := by rw [mul_div_cancel₀ _ hφ0]
  have hR : D.φ ^ 2 * Nsq' = D.Nsq := by
    simp only [Nsq']
    exact mul_div_cancel₀ _ (ne_of_gt hφ2)
  linarith

end MSS251.Thresh74

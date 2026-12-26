/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.PointwiseFourier
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# MSS251.Proofs.Opt74

Proof of Theorem 7.1 Part 3 (`ss:thm:closed`, `scalar_stability.tex:24–26`, `§7.6`):
pointwise optimality of the `n ≥ 74` threshold and the `1/2` normal-derivative factor.
-/

open scoped RealInnerProductSpace BigOperators ContDiff MeasureTheory
open MeasureTheory Set

namespace MSS251.Opt74

/-! ### Section 1: Two-block Finsets and diagonal matrix algebra -/

private def block1 (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.1 < r)

private def block2 (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => r ≤ i.1)

private lemma block1_disjoint_block2 (n r : ℕ) :
    Disjoint (block1 n r) (block2 n r) :=
  Finset.disjoint_filter.2 (fun _ _ h1 h2 => Nat.not_lt_of_ge h2 h1)

private lemma block1_union_block2 (n r : ℕ) :
    block1 n r ∪ block2 n r = Finset.univ := by
  ext i
  simp only [block1, block2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact lt_or_ge i.1 r

private lemma sum_block1_add_block2 {n : ℕ} (r : ℕ) (f : Fin n → ℝ) :
    (∑ i ∈ block1 n r, f i) + (∑ i ∈ block2 n r, f i) = ∑ i : Fin n, f i := by
  rw [← Finset.sum_union (block1_disjoint_block2 n r), block1_union_block2]

private lemma card_block1 {n r : ℕ} (hr : r ≤ n) : (block1 n r).card = r := by
  let emb : Fin r ↪ Fin n :=
    ⟨fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩,
     fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : Finset.univ.map emb = block1 n r := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, block1, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.2
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_block2 {n r : ℕ} (hr : r ≤ n) : (block2 n r).card = n - r := by
  have htot : (block1 n r).card + (block2 n r).card = n := by
    rw [← Finset.card_union_of_disjoint (block1_disjoint_block2 n r),
      block1_union_block2, Finset.card_univ, Fintype.card_fin]
  rw [card_block1 hr] at htot
  omega

private def twoBlockVec (n r : ℕ) (d₁ d₂ : ℝ) (i : Fin n) : ℝ :=
  if i.1 < r then d₁ else d₂

private noncomputable def twoBlockDiag (n r : ℕ) (d₁ d₂ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (twoBlockVec n r d₁ d₂)

private lemma sum_twoBlockVec {n r : ℕ} (hr : r ≤ n) (d₁ d₂ : ℝ) :
    ∑ i : Fin n, twoBlockVec n r d₁ d₂ i =
      (r : ℝ) * d₁ + ((n - r : ℕ) : ℝ) * d₂ := by
  rw [← sum_block1_add_block2 r]
  have h1 : ∑ i ∈ block1 n r, twoBlockVec n r d₁ d₂ i = (r : ℝ) * d₁ := by
    calc ∑ i ∈ block1 n r, twoBlockVec n r d₁ d₂ i
        = ∑ _i ∈ block1 n r, d₁ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [block1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [twoBlockVec, hi]
      _ = (r : ℝ) * d₁ := by
            rw [Finset.sum_const, card_block1 hr, nsmul_eq_mul]
  have h2 : ∑ i ∈ block2 n r, twoBlockVec n r d₁ d₂ i = ((n - r : ℕ) : ℝ) * d₂ := by
    calc ∑ i ∈ block2 n r, twoBlockVec n r d₁ d₂ i
        = ∑ _i ∈ block2 n r, d₂ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [block2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hnot : ¬ i.1 < r := Nat.not_lt_of_ge hi
            simp [twoBlockVec, hnot]
      _ = ((n - r : ℕ) : ℝ) * d₂ := by
            rw [Finset.sum_const, card_block2 hr, nsmul_eq_mul]
  rw [h1, h2]

private lemma isSymm_twoBlockDiag (n r : ℕ) (d₁ d₂ : ℝ) :
    (twoBlockDiag n r d₁ d₂).IsSymm :=
  Matrix.isSymm_diagonal _

private lemma twoBlockDiag_sub (n r : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    twoBlockDiag n r a₁ a₂ - twoBlockDiag n r b₁ b₂ =
      twoBlockDiag n r (a₁ - b₁) (a₂ - b₂) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [twoBlockDiag, twoBlockVec, Matrix.sub_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> ring
  · simp [twoBlockDiag, Matrix.diagonal_apply, hij]

private lemma trace_twoBlockDiag {n r : ℕ} (hr : r ≤ n) (d₁ d₂ : ℝ) :
    Matrix.trace (twoBlockDiag n r d₁ d₂) =
      (r : ℝ) * d₁ + ((n - r : ℕ) : ℝ) * d₂ := by
  simpa [twoBlockDiag, Matrix.trace, Matrix.diag, Matrix.diagonal_apply] using
    sum_twoBlockVec hr d₁ d₂

private lemma matFrobNormSq_twoBlockDiag {n r : ℕ} (hr : r ≤ n) (d₁ d₂ : ℝ) :
    matFrobNormSq (twoBlockDiag n r d₁ d₂) =
      (r : ℝ) * d₁ ^ 2 + ((n - r : ℕ) : ℝ) * d₂ ^ 2 := by
  unfold matFrobNormSq matFrobInner twoBlockDiag
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have hsq : (fun i : Fin n => twoBlockVec n r d₁ d₂ i * twoBlockVec n r d₁ d₂ i) =
      twoBlockVec n r (d₁ ^ 2) (d₂ ^ 2) := by
    ext i
    unfold twoBlockVec
    split_ifs <;> ring
  rw [hsq]
  simpa [Matrix.trace, Matrix.diag, Matrix.diagonal_apply] using
    sum_twoBlockVec hr (d₁ ^ 2) (d₂ ^ 2)

private lemma matQuad_diagonal {n : ℕ} (d : Fin n → ℝ) (v : Euc n) :
    matQuad (Matrix.diagonal d) v = ∑ i : Fin n, d i * (v i) ^ 2 := by
  unfold matQuad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply, sq]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply, hji, Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma matMulEuc_diagonal_apply {n : ℕ} (d : Fin n → ℝ) (v : Euc n) (i : Fin n) :
    matMulEuc (Matrix.diagonal d) v i = d i * v i := by
  unfold matMulEuc
  rw [PiLp.toLp_apply, Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply]
  · intro j _ hji
    simp [Matrix.diagonal_apply, hji, Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma exists_coord_ne_zero {n : ℕ} {v : Euc n} (hv : v ≠ 0) :
    ∃ i : Fin n, v i ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hv
  ext i
  simpa using hall i

private lemma matQuad_twoBlockDiag_pos {n r : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {v : Euc n} (hv : v ≠ 0) :
    0 < matQuad (twoBlockDiag n r d₁ d₂) v := by
  rw [twoBlockDiag, matQuad_diagonal]
  have hd : ∀ i : Fin n, 0 < twoBlockVec n r d₁ d₂ i := by
    intro i
    unfold twoBlockVec
    split_ifs <;> assumption
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hv
  have hterm : 0 < twoBlockVec n r d₁ d₂ i₀ * (v i₀) ^ 2 :=
    mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
  have hle : twoBlockVec n r d₁ d₂ i₀ * (v i₀) ^ 2 ≤
      ∑ i : Fin n, twoBlockVec n r d₁ d₂ i * (v i) ^ 2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hd i).le (sq_nonneg _)) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm hle

private lemma matQuad_twoBlockDiag_neg {n r : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : d₁ < 0) (hd₂ : d₂ < 0) {v : Euc n} (hv : v ≠ 0) :
    matQuad (twoBlockDiag n r d₁ d₂) v < 0 := by
  have hpos : 0 < matQuad (twoBlockDiag n r (-d₁) (-d₂)) v :=
    matQuad_twoBlockDiag_pos (neg_pos.2 hd₁) (neg_pos.2 hd₂) hv
  have heq : matQuad (twoBlockDiag n r (-d₁) (-d₂)) v =
      -matQuad (twoBlockDiag n r d₁ d₂) v := by
    simp only [twoBlockDiag, matQuad_diagonal, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold twoBlockVec
    split_ifs <;> ring
  linarith

private lemma matQuad_twoBlockDiag_nonneg {n r : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (v : Euc n) :
    0 ≤ matQuad (twoBlockDiag n r d₁ d₂) v := by
  by_cases hv : v = 0
  · subst hv
    simp [twoBlockDiag, matQuad_diagonal]
  · exact (matQuad_twoBlockDiag_pos hd₁ hd₂ hv).le

private lemma matQuad_twoBlockDiag_nonpos {n r : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : d₁ < 0) (hd₂ : d₂ < 0) (v : Euc n) :
    matQuad (twoBlockDiag n r d₁ d₂) v ≤ 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [twoBlockDiag, matQuad_diagonal]
  · exact (matQuad_twoBlockDiag_neg hd₁ hd₂ hv).le

/-! ### Section 2: Pointwise ground-state polarization identity -/

private lemma euc_inner_eq {n : ℕ} (x y : Euc n) :
    inner ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]
  simp_rw [Real.inner_apply]

private noncomputable def projB {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (θ g : Euc n) : Euc n :=
  matMulEuc B g - inner ℝ (matMulEuc B g) θ • θ

private lemma sum_theta_sq {n : ℕ} {ξ : Euc n} (hξ : ξ ≠ 0) :
    ∑ i : Fin n, ((‖ξ‖⁻¹ • ξ) i) ^ 2 = 1 := by
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  calc ∑ i : Fin n, ((‖ξ‖⁻¹ • ξ) i) ^ 2
      = ∑ i : Fin n, (‖ξ‖⁻¹) ^ 2 * (ξ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
    _ = (‖ξ‖⁻¹) ^ 2 * ∑ i : Fin n, (ξ i) ^ 2 := by rw [← Finset.mul_sum]
    _ = (‖ξ‖⁻¹) ^ 2 * ‖ξ‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    _ = 1 := by field_simp

private lemma projB_linear_apply {n : ℕ} (d : Fin n → ℝ) (θ g₁ g₂ : Euc n) (α β : ℝ)
    (g : Euc n) (hg : ∀ i : Fin n, g i = α * g₁ i + β * g₂ i) (i : Fin n) :
    projB (Matrix.diagonal d) θ g i =
      α * projB (Matrix.diagonal d) θ g₁ i + β * projB (Matrix.diagonal d) θ g₂ i := by
  let B := Matrix.diagonal d
  have hBg : ∀ j : Fin n, matMulEuc B g j =
      α * matMulEuc B g₁ j + β * matMulEuc B g₂ j := by
    intro j
    simp only [B, matMulEuc_diagonal_apply, hg j]
    ring
  have hinner : inner ℝ (matMulEuc B g) θ =
      α * inner ℝ (matMulEuc B g₁) θ + β * inner ℝ (matMulEuc B g₂) θ := by
    simp only [euc_inner_eq, hBg]
    calc ∑ j : Fin n, (α * matMulEuc B g₁ j + β * matMulEuc B g₂ j) * θ j
        = ∑ j : Fin n, (α * (matMulEuc B g₁ j * θ j) + β * (matMulEuc B g₂ j * θ j)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = α * (∑ j : Fin n, matMulEuc B g₁ j * θ j) +
            β * (∑ j : Fin n, matMulEuc B g₂ j * θ j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [projB, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change matMulEuc B g i - inner ℝ (matMulEuc B g) θ * θ i =
    α * (matMulEuc B g₁ i - inner ℝ (matMulEuc B g₁) θ * θ i) +
      β * (matMulEuc B g₂ i - inner ℝ (matMulEuc B g₂) θ * θ i)
  rw [hBg i, hinner]
  ring

private lemma pointwise_ground_state_polarization {n : ℕ}
    (d : Fin n → ℝ) {ξ : Euc n} (hξ : ξ ≠ 0)
    {v_val χ_val : ℝ} (hv : v_val ≠ 0)
    (gχ gw gv gq : Euc n)
    (hgχ : ∀ i : Fin n, gχ i = v_val * gw i + (χ_val / v_val) * gv i)
    (hgq : ∀ i : Fin n, gq i = (2 * χ_val) * gw i + (χ_val / v_val) ^ 2 * gv i) :
    let B := Matrix.diagonal d
    let θ : Euc n := ‖ξ‖⁻¹ • ξ
    ‖projB B θ gχ‖ ^ 2 =
      v_val ^ 2 * ‖projB B θ gw‖ ^ 2 +
        ∑ i : Fin n, (matMulEuc B (projB B θ gv)) i * gq i := by
  dsimp only
  set B := Matrix.diagonal d
  set θ : Euc n := ‖ξ‖⁻¹ • ξ
  set w_val : ℝ := χ_val / v_val
  set X : Euc n := projB B θ gw
  set Y : Euc n := projB B θ gv
  set Z : Euc n := projB B θ gq
  have h2χ : 2 * χ_val = 2 * v_val * w_val := by
    dsimp only [w_val]
    field_simp
  have hgq' : ∀ i : Fin n, gq i = (2 * v_val * w_val) * gw i + w_val ^ 2 * gv i := by
    intro i
    rw [← h2χ]
    exact hgq i
  have hPχ : ∀ i : Fin n, projB B θ gχ i = v_val * X i + w_val * Y i :=
    projB_linear_apply d θ gw gv v_val w_val gχ hgχ
  have hPq : ∀ i : Fin n, Z i = (2 * v_val * w_val) * X i + w_val ^ 2 * Y i :=
    projB_linear_apply d θ gw gv (2 * v_val * w_val) (w_val ^ 2) gq hgq'
  have hdiff : ‖projB B θ gχ‖ ^ 2 - v_val ^ 2 * ‖X‖ ^ 2 = ∑ i : Fin n, Y i * Z i := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPχ i, hPq i]
    ring
  have hYθ : ∑ i : Fin n, Y i * θ i = 0 := by
    have h1 : ∑ i : Fin n, Y i * θ i =
        (∑ i : Fin n, matMulEuc B gv i * θ i) -
          inner ℝ (matMulEuc B gv) θ * (∑ i : Fin n, (θ i) ^ 2) := by
      calc ∑ i : Fin n, Y i * θ i
          = ∑ i : Fin n, (matMulEuc B gv i * θ i -
              inner ℝ (matMulEuc B gv) θ * (θ i) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Y, projB, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = (∑ i : Fin n, matMulEuc B gv i * θ i) -
              inner ℝ (matMulEuc B gv) θ * (∑ i : Fin n, (θ i) ^ 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, sum_theta_sq hξ, ← euc_inner_eq]
    ring
  have hYZ : ∑ i : Fin n, Y i * Z i = ∑ i : Fin n, (matMulEuc B Y) i * gq i := by
    calc ∑ i : Fin n, Y i * Z i
        = ∑ i : Fin n, (Y i * (d i * gq i) -
            inner ℝ (matMulEuc B gq) θ * (Y i * θ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Z, projB, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, B,
              matMulEuc_diagonal_apply]
            ring
      _ = (∑ i : Fin n, (d i * Y i) * gq i) -
            inner ℝ (matMulEuc B gq) θ * (∑ i : Fin n, Y i * θ i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, (matMulEuc B Y) i * gq i := by
            rw [hYθ, mul_zero, sub_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [B, matMulEuc_diagonal_apply]
  linarith

/-! ### Section 3: Compactness perturbation and integrability helpers -/

private lemma exists_pos_eps_of_continuousOn_Icc
    {Φ : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Set.Icc 0 δ ×ˢ Set.Icc 0 1))
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Φ 0 t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ δ ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Φ ε t := by
  have hK0 : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont0 : ContinuousOn (fun t : ℝ => Φ 0 t) (Set.Icc 0 1) := by
    refine hcont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t ht
    exact ⟨⟨le_rfl, hδ.le⟩, ht⟩
  obtain ⟨μ, hμ_pos, hμ_le⟩ := hK0.exists_forall_le' hcont0 hpos
  have hK : IsCompact (Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Icc 0 δ ×ˢ Set.Icc 0 1) :=
    hK.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη_pos, hη⟩ := hunif (μ / 2) (half_pos hμ_pos)
  refine ⟨min δ (η / 2), lt_min hδ (half_pos hη_pos), min_le_left _ _, ?_⟩
  intro ε hε0 hεle t ht
  have hε_δ : ε ≤ δ := hεle.trans (min_le_left _ _)
  have hε_η : ε < η :=
    lt_of_le_of_lt (hεle.trans (min_le_right _ _)) (half_lt_self hη_pos)
  have hp : (ε, t) ∈ Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨hε0, hε_δ⟩, ht⟩
  have hq : ((0 : ℝ), t) ∈ Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨le_rfl, hδ.le⟩, ht⟩
  have hdist : dist (ε, t) ((0 : ℝ), t) < η := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self, sub_zero, abs_of_nonneg hε0, max_eq_left hε0]
    exact hε_η
  have hΦ_dist : dist (Φ ε t) (Φ 0 t) < μ / 2 := hη (ε, t) hp ((0 : ℝ), t) hq hdist
  rw [Real.dist_eq, abs_lt] at hΦ_dist
  have h0t : μ ≤ Φ 0 t := hμ_le t ht
  linarith

private lemma exists_pos_eps_of_continuousAt_zero
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hpos : 0 < g 0) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → 0 < g ε := by
  rw [Metric.continuousAt_iff] at hg
  obtain ⟨η, hη_pos, hη⟩ := hg (g 0 / 2) (half_pos hpos)
  refine ⟨η / 2, half_pos hη_pos, fun ε hε0 hεle => ?_⟩
  have hdist : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε0]
    exact lt_of_le_of_lt hεle (half_lt_self hη_pos)
  have hgd : dist (g ε) (g 0) < g 0 / 2 := hη hdist
  rw [Real.dist_eq, abs_lt] at hgd
  linarith

private lemma integrable_of_continuousOn_compl_zero {n : ℕ}
    {K : Set (Euc n)} (hK_comp : IsCompact K) (hK_closed : IsClosed K) (h0 : (0 : Euc n) ∉ K)
    {f : Euc n → ℝ} (hf_cont : ContinuousOn f ({0}ᶜ))
    (hf_zero : ∀ x : Euc n, x ∉ K → f x = 0) :
    Integrable f volume := by
  have hsub : tsupport f ⊆ K := by
    rw [tsupport, ← hK_closed.closure_eq]
    exact closure_mono (Function.support_subset_iff'.2 hf_zero)
  have hsub0 : tsupport f ⊆ ({0}ᶜ : Set (Euc n)) := by
    intro x hx hx0
    rw [Set.mem_singleton_iff] at hx0
    exact h0 (hx0 ▸ hsub hx)
  have hcont : Continuous f :=
    hf_cont.continuous_of_tsupport_subset isOpen_compl_singleton hsub0
  have hcomp : HasCompactSupport f :=
    hK_comp.of_isClosed_subset (isClosed_tsupport f) hsub
  exact hcont.integrable_of_hasCompactSupport hcomp

/-! ### Section 4: Two-block ground-state ansatz and exact divergence -/

private noncomputable def coordY {n : ℕ} (r : ℕ) (ξ : Euc n) : ℝ :=
  ∑ i ∈ block1 n r, (ξ i) ^ 2

private noncomputable def coordZ {n : ℕ} (r : ℕ) (ξ : Euc n) : ℝ :=
  ∑ i ∈ block2 n r, (ξ i) ^ 2

private noncomputable def coordR {n : ℕ} (ξ : Euc n) : ℝ :=
  ∑ i : Fin n, (ξ i) ^ 2

private noncomputable def coordU {n : ℕ} (r : ℕ) (b c : ℝ) (ξ : Euc n) : ℝ :=
  (c * coordY r ξ + b * coordZ r ξ) / (b * coordR ξ)

private noncomputable def wFn (s u : ℝ) : ℝ :=
  (s - u) / (s + u)

private noncomputable def lamFn (r : ℕ) (h s u : ℝ) : ℝ :=
  (r : ℝ) / 2 + h * wFn s u

private noncomputable def phi0 (r : ℕ) (h s u : ℝ) : ℝ :=
  u ^ (((r : ℝ) / 2 + h) / 2) * (1 + u / s) ^ (-h)

private noncomputable def psiFn (r : ℕ) (h s u : ℝ) : ℝ :=
  lamFn r h s u * phi0 r h s u

private noncomputable def twoBlockPsi
    (r k : ℕ) (b c m₁ m₂ φ a h s t : ℝ) : ℝ :=
  let u := (c * (1 - t) + b * t) / b
  let w := (s - u) / (s + u)
  let lam := (r : ℝ) / 2 + h * w
  lam * (b - c) * ((r : ℝ) * b * t - (k : ℝ) * c * (1 - t)) -
    (4 * lam + lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * (1 - t) * t +
    a * (φ - 2 * (m₁ * (1 - t) + m₂ * t))

private lemma coordY_nonneg {n : ℕ} (r : ℕ) (ξ : Euc n) : 0 ≤ coordY r ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma coordZ_nonneg {n : ℕ} (r : ℕ) (ξ : Euc n) : 0 ≤ coordZ r ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma coordY_add_coordZ {n : ℕ} (r : ℕ) (ξ : Euc n) :
    coordY r ξ + coordZ r ξ = coordR ξ :=
  sum_block1_add_block2 r (fun i => (ξ i) ^ 2)

private lemma norm_sq_eq_coordR {n : ℕ} (ξ : Euc n) : ‖ξ‖ ^ 2 = coordR ξ :=
  EuclideanSpace.real_norm_sq_eq ξ

private lemma coordR_pos {n : ℕ} {ξ : Euc n} (hξ : ξ ≠ 0) : 0 < coordR ξ := by
  rw [← norm_sq_eq_coordR]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hξ)

private lemma coordU_pos {n : ℕ} (r : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {ξ : Euc n} (hξ : ξ ≠ 0) : 0 < coordU r b c ξ := by
  unfold coordU
  have hR : 0 < coordR ξ := coordR_pos hξ
  have hY : 0 ≤ coordY r ξ := coordY_nonneg r ξ
  have hZ : 0 ≤ coordZ r ξ := coordZ_nonneg r ξ
  have hYZ : coordY r ξ + coordZ r ξ = coordR ξ := coordY_add_coordZ r ξ
  have hm : 0 < min b c := lt_min hb hc
  have hnum : 0 < c * coordY r ξ + b * coordZ r ξ := by
    have h1 : min b c * coordY r ξ ≤ c * coordY r ξ :=
      mul_le_mul_of_nonneg_right (min_le_right b c) hY
    have h2 : min b c * coordZ r ξ ≤ b * coordZ r ξ :=
      mul_le_mul_of_nonneg_right (min_le_left b c) hZ
    have h3 : 0 < min b c * coordR ξ := mul_pos hm hR
    nlinarith
  exact div_pos hnum (mul_pos hb hR)

private lemma phi0_pos (r : ℕ) (h : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    0 < phi0 r h s u := by
  unfold phi0
  have h1us : 0 < 1 + u / s := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos h1us _)

private lemma hasDerivAt_phi0 (r : ℕ) (h : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (phi0 r h s) (lamFn r h s u * phi0 r h s u / (2 * u)) u := by
  set α : ℝ := ((r : ℝ) / 2 + h) / 2
  have hu0 : u ≠ 0 := hu.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hsu : s + u ≠ 0 := by linarith
  have h1us_pos : 0 < 1 + u / s := by positivity
  have h1us0 : 1 + u / s ≠ 0 := h1us_pos.ne'
  have hd1 : HasDerivAt (fun x : ℝ => x ^ α) (1 * α * u ^ (α - 1)) u :=
    (hasDerivAt_id u).rpow_const (Or.inl hu0)
  have hd_inner : HasDerivAt (fun x : ℝ => 1 + x / s) (1 / s) u :=
    ((hasDerivAt_id u).div_const s).const_add 1
  have hd2 : HasDerivAt (fun x : ℝ => (1 + x / s) ^ (-h))
      ((1 / s) * (-h) * (1 + u / s) ^ (-h - 1)) u :=
    hd_inner.rpow_const (Or.inl h1us0)
  have hmul : HasDerivAt (phi0 r h s)
      ((1 * α * u ^ (α - 1)) * (1 + u / s) ^ (-h) +
        u ^ α * ((1 / s) * (-h) * (1 + u / s) ^ (-h - 1))) u :=
    hd1.mul hd2
  refine hmul.congr_deriv ?_
  rw [Real.rpow_sub_one hu0 α, Real.rpow_sub_one h1us0 (-h)]
  unfold phi0 lamFn wFn
  change (1 * α * (u ^ α / u)) * (1 + u / s) ^ (-h) +
      u ^ α * ((1 / s) * (-h) * ((1 + u / s) ^ (-h) / (1 + u / s))) =
    ((r : ℝ) / 2 + h * ((s - u) / (s + u))) * (u ^ α * (1 + u / s) ^ (-h)) / (2 * u)
  set A : ℝ := u ^ α
  set B : ℝ := (1 + u / s) ^ (-h)
  have hα : α = ((r : ℝ) / 2 + h) / 2 := rfl
  rw [hα]
  field_simp
  ring

private lemma hasDerivAt_lamFn (r : ℕ) (h : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (lamFn r h s) (-2 * h * s / (s + u) ^ 2) u := by
  have hsu : s + u ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x : ℝ => s - x) (-1) u := (hasDerivAt_id u).const_sub s
  have hden : HasDerivAt (fun x : ℝ => s + x) 1 u := (hasDerivAt_id u).const_add s
  have hw : HasDerivAt (wFn s) (((-1) * (s + u) - (s - u) * 1) / (s + u) ^ 2) u :=
    hnum.fun_div hden hsu
  have hlam : HasDerivAt (lamFn r h s)
      (h * (((-1) * (s + u) - (s - u) * 1) / (s + u) ^ 2)) u :=
    (hw.const_mul h).const_add ((r : ℝ) / 2)
  refine hlam.congr_deriv ?_
  field_simp
  ring

private noncomputable def psiDeriv (r : ℕ) (h s u : ℝ) : ℝ :=
  phi0 r h s u * ((lamFn r h s u) ^ 2 - h * (1 - (wFn s u) ^ 2)) / (2 * u)

private lemma hasDerivAt_psiFn (r : ℕ) (h : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (psiFn r h s) (psiDeriv r h s u) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hsu : s + u ≠ 0 := by linarith
  have hmul := (hasDerivAt_lamFn r h hs hu).mul (hasDerivAt_phi0 r h hs hu)
  refine hmul.congr_deriv ?_
  unfold psiDeriv wFn
  set V : ℝ := phi0 r h s u
  set L : ℝ := lamFn r h s u
  field_simp
  ring

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {c' d' : E →L[ℝ] ℝ} {x : E}
    (hc : HasFDerivAt c c' x) (hd : HasFDerivAt d d' x) (hx : d x ≠ 0) :
    HasFDerivAt (fun y => c y / d y)
      (((d x)⁻¹) • c' - (c x / (d x) ^ 2) • d') x := by
  have hinv : HasFDerivAt (fun y => (d y)⁻¹) ((-(d x ^ 2)⁻¹) • d') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hd
  convert hc.fun_mul hinv using 1
  · ext y
    exact div_eq_mul_inv (c y) (d y)
  · ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring

private noncomputable def sumSqCLM {n : ℕ} (S : Finset (Fin n)) (ξ : Euc n) : Euc n →L[ℝ] ℝ :=
  ∑ j ∈ S, (2 * ξ j) • EuclideanSpace.proj (𝕜 := ℝ) j

private lemma hasFDerivAt_sum_sq {n : ℕ} (S : Finset (Fin n)) (ξ : Euc n) :
    HasFDerivAt (fun y : Euc n => ∑ j ∈ S, (y j) ^ 2) (sumSqCLM S ξ) ξ := by
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hj : HasFDerivAt (fun y : Euc n => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  convert hj.fun_mul hj using 1
  · ext y
    exact sq (y j)
  · ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    ring

private lemma sumSqCLM_apply_single {n : ℕ} (S : Finset (Fin n)) (ξ : Euc n) (i : Fin n) :
    sumSqCLM S ξ (EuclideanSpace.single i (1 : ℝ)) = if i ∈ S then 2 * ξ i else 0 := by
  unfold sumSqCLM
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, EuclideanSpace.coe_proj,
    PiLp.single_apply, smul_eq_mul]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji, Ne.symm hji]
    · intro hni
      exact False.elim (hni hi)
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [hne, Ne.symm hne]

private noncomputable def coordUDeriv {n : ℕ} (r : ℕ) (b c : ℝ) (ξ : Euc n) : Euc n →L[ℝ] ℝ :=
  ((b * coordR ξ)⁻¹) • (c • sumSqCLM (block1 n r) ξ + b • sumSqCLM (block2 n r) ξ) -
    ((c * coordY r ξ + b * coordZ r ξ) / (b * coordR ξ) ^ 2) • (b • sumSqCLM Finset.univ ξ)

private lemma hasFDerivAt_coordU {n : ℕ} (r : ℕ) {b : ℝ} (c : ℝ) (hb : 0 < b)
    {ξ : Euc n} (hξ : ξ ≠ 0) :
    HasFDerivAt (coordU r b c) (coordUDeriv r b c ξ) ξ := by
  have hY : HasFDerivAt (coordY r) (sumSqCLM (block1 n r) ξ) ξ :=
    hasFDerivAt_sum_sq (block1 n r) ξ
  have hZ : HasFDerivAt (coordZ r) (sumSqCLM (block2 n r) ξ) ξ :=
    hasFDerivAt_sum_sq (block2 n r) ξ
  have hR : HasFDerivAt coordR (sumSqCLM Finset.univ ξ) ξ :=
    hasFDerivAt_sum_sq Finset.univ ξ
  have hnum : HasFDerivAt (fun y : Euc n => c * coordY r y + b * coordZ r y)
      (c • sumSqCLM (block1 n r) ξ + b • sumSqCLM (block2 n r) ξ) ξ :=
    (hY.const_smul c).add (hZ.const_smul b)
  have hden : HasFDerivAt (fun y : Euc n => b * coordR y) (b • sumSqCLM Finset.univ ξ) ξ :=
    hR.const_smul b
  have hden_ne : b * coordR ξ ≠ 0 := (mul_pos hb (coordR_pos hξ)).ne'
  exact hasFDerivAt_fun_div hnum hden hden_ne

private lemma coordUDeriv_apply_single {n : ℕ} (r : ℕ) {b : ℝ} (c : ℝ) (hb : 0 < b)
    {ξ : Euc n} (hξ : ξ ≠ 0) (i : Fin n) :
    coordUDeriv r b c ξ (EuclideanSpace.single i (1 : ℝ)) =
      if i.1 < r then
        -2 * (b - c) * coordZ r ξ / (b * (coordR ξ) ^ 2) * ξ i
      else
        2 * (b - c) * coordY r ξ / (b * (coordR ξ) ^ 2) * ξ i := by
  have hb0 : b ≠ 0 := hb.ne'
  have hR0 : coordR ξ ≠ 0 := (coordR_pos hξ).ne'
  have hYZ : coordY r ξ + coordZ r ξ = coordR ξ := coordY_add_coordZ r ξ
  unfold coordUDeriv
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, sumSqCLM_apply_single,
    Finset.mem_univ, if_true]
  by_cases hi : i.1 < r
  · have hi1 : i ∈ block1 n r := by simp [block1, hi]
    have hi2 : i ∉ block2 n r := by simp [block2]; omega
    have hY : coordY r ξ = coordR ξ - coordZ r ξ := by linarith
    rw [if_pos hi, if_pos hi1, if_neg hi2, hY]
    field_simp
    ring
  · have hi1 : i ∉ block1 n r := by simp [block1, hi]
    have hi2 : i ∈ block2 n r := by simp [block2]; omega
    have hZ : coordZ r ξ = coordR ξ - coordY r ξ := by linarith
    rw [if_neg hi, if_neg hi1, if_pos hi2, hZ]
    field_simp
    ring

private noncomputable def eucGrad {n : ℕ} (f : Euc n → ℝ) (ξ : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n => fderiv ℝ f ξ (EuclideanSpace.single i (1 : ℝ))

private noncomputable def explicitF {n : ℕ} (r : ℕ) (b c h s : ℝ) (i : Fin n) (ξ : Euc n) : ℝ :=
  let u := coordU r b c ξ
  let v := phi0 r h s u
  let lam := lamFn r h s u
  if i.1 < r then
    -(lam * v * (b - c) * b * coordZ r ξ / (coordR ξ) ^ 2) * ξ i
  else
    (lam * v * (b - c) * c * coordY r ξ / (coordR ξ) ^ 2) * ξ i

private lemma explicitF_zero {n : ℕ} (r : ℕ) (b c h s : ℝ) (i : Fin n) :
    explicitF r b c h s i 0 = 0 := by
  unfold explicitF
  simp

private lemma hasFDerivAt_vFn {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) {ξ : Euc n} (hξ : ξ ≠ 0) :
    HasFDerivAt (fun y : Euc n => phi0 r h s (coordU r b c y))
      ((lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) /
        (2 * coordU r b c ξ)) • coordUDeriv r b c ξ) ξ :=
  (hasDerivAt_phi0 r h hs (coordU_pos r hb hc hξ)).comp_hasFDerivAt ξ
    (hasFDerivAt_coordU r c hb hξ)

private lemma matMulEuc_projB_gradV_eq_explicitF {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) {ξ : Euc n} (hξ : ξ ≠ 0) (i : Fin n) :
    let B := twoBlockDiag n r b c
    let θ : Euc n := ‖ξ‖⁻¹ • ξ
    let vFn : Euc n → ℝ := fun y => phi0 r h s (coordU r b c y)
    (matMulEuc B (projB B θ (eucGrad vFn ξ))) i = explicitF r b c h s i ξ := by
  dsimp only
  set u : ℝ := coordU r b c ξ
  set v_val : ℝ := phi0 r h s u
  set lam : ℝ := lamFn r h s u
  set Y : ℝ := coordY r ξ
  set Z : ℝ := coordZ r ξ
  set R : ℝ := coordR ξ
  have hb0 : b ≠ 0 := hb.ne'
  have hR_pos : 0 < R := coordR_pos hξ
  have hR0 : R ≠ 0 := hR_pos.ne'
  have hu_pos : 0 < u := coordU_pos r hb hc hξ
  have hu0 : u ≠ 0 := hu_pos.ne'
  have hnorm0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hnorm_sq : ‖ξ‖ ^ 2 = R := norm_sq_eq_coordR ξ
  have hYZ : Y + Z = R := coordY_add_coordZ r ξ
  have hfv : fderiv ℝ (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ =
      (lam * v_val / (2 * u)) • coordUDeriv r b c ξ :=
    (hasFDerivAt_vFn r h hb hc hs hξ).fderiv
  have hBg : ∀ j : Fin n,
      matMulEuc (twoBlockDiag n r b c)
        (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) j =
      if j.1 < r then
        -(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ξ j
      else
        (lam * v_val * (b - c) * c * Y / (b * u * R ^ 2)) * ξ j := by
    intro j
    rw [twoBlockDiag, matMulEuc_diagonal_apply]
    unfold eucGrad twoBlockVec
    rw [PiLp.toLp_apply, hfv, ContinuousLinearMap.smul_apply, smul_eq_mul,
      coordUDeriv_apply_single r c hb hξ j]
    change (if j.1 < r then b else c) *
      (lam * v_val / (2 * u) *
        (if j.1 < r then -2 * (b - c) * Z / (b * R ^ 2) * ξ j
         else 2 * (b - c) * Y / (b * R ^ 2) * ξ j)) = _
    by_cases hj : j.1 < r
    · simp only [if_pos hj]
      field_simp
    · simp only [if_neg hj]
      field_simp
  have hinner : inner ℝ
      (matMulEuc (twoBlockDiag n r b c)
        (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ)) (‖ξ‖⁻¹ • ξ) =
      (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * Y +
        (lam * v_val * (b - c) * c * Y / (b * u * R ^ 2)) * Z) * ‖ξ‖⁻¹ := by
    rw [euc_inner_eq, ← sum_block1_add_block2 r]
    have hs1 : ∑ j ∈ block1 n r,
        matMulEuc (twoBlockDiag n r b c)
          (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) j * (‖ξ‖⁻¹ • ξ) j =
        (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ‖ξ‖⁻¹) * Y := by
      calc ∑ j ∈ block1 n r,
              matMulEuc (twoBlockDiag n r b c)
                (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) j * (‖ξ‖⁻¹ • ξ) j
          = ∑ j ∈ block1 n r,
              (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ‖ξ‖⁻¹) * (ξ j) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [block1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [hBg j, if_pos hj, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ‖ξ‖⁻¹) * Y := by
              rw [← Finset.mul_sum]
              rfl
    have hs2 : ∑ j ∈ block2 n r,
        matMulEuc (twoBlockDiag n r b c)
          (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) j * (‖ξ‖⁻¹ • ξ) j =
        ((lam * v_val * (b - c) * c * Y / (b * u * R ^ 2)) * ‖ξ‖⁻¹) * Z := by
      calc ∑ j ∈ block2 n r,
              matMulEuc (twoBlockDiag n r b c)
                (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) j * (‖ξ‖⁻¹ • ξ) j
          = ∑ j ∈ block2 n r,
              ((lam * v_val * (b - c) * c * Y / (b * u * R ^ 2)) * ‖ξ‖⁻¹) * (ξ j) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [block2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hnot : ¬ j.1 < r := Nat.not_lt_of_ge hj
              rw [hBg j, if_neg hnot, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = ((lam * v_val * (b - c) * c * Y / (b * u * R ^ 2)) * ‖ξ‖⁻¹) * Z := by
              rw [← Finset.mul_sum]
              rfl
    rw [hs1, hs2]
    ring
  rw [twoBlockDiag, matMulEuc_diagonal_apply]
  unfold projB explicitF
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change twoBlockVec n r b c i *
      (matMulEuc (twoBlockDiag n r b c)
        (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ) i -
        inner ℝ (matMulEuc (twoBlockDiag n r b c)
          (eucGrad (fun y : Euc n => phi0 r h s (coordU r b c y)) ξ)) (‖ξ‖⁻¹ • ξ) *
          (‖ξ‖⁻¹ * ξ i)) =
    if i.1 < r then -(lam * v_val * (b - c) * b * Z / R ^ 2) * ξ i
    else (lam * v_val * (b - c) * c * Y / R ^ 2) * ξ i
  rw [hBg i, hinner]
  have hinv_sq : ‖ξ‖⁻¹ * (‖ξ‖⁻¹ * ξ i) = R⁻¹ * ξ i := by
    calc ‖ξ‖⁻¹ * (‖ξ‖⁻¹ * ξ i) = (‖ξ‖ ^ 2)⁻¹ * ξ i := by
          rw [← inv_pow]
          ring
      _ = R⁻¹ * ξ i := by rw [hnorm_sq]
  have hcYbZ_pos : 0 < c * Y + b * Z := by
    have h1 : u * (b * R) = c * Y + b * Z := div_mul_cancel₀ _ (mul_ne_zero hb0 hR0)
    rw [← h1]
    exact mul_pos hu_pos (mul_pos hb hR_pos)
  have hcYbZ_ne : c * Y + b * Z ≠ 0 := hcYbZ_pos.ne'
  have hu_def : u = (c * Y + b * Z) / (b * R) := rfl
  have hY_eq : Y = R - Z := by linarith
  unfold twoBlockVec
  by_cases hi : i.1 < r
  · simp only [if_pos hi]
    calc b * (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ξ i -
          (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * Y +
            lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * Z) *
            ‖ξ‖⁻¹ * (‖ξ‖⁻¹ * ξ i))
        = b * (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * ξ i -
          (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * Y +
            lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * Z) * (R⁻¹ * ξ i)) := by
          rw [mul_assoc _ ‖ξ‖⁻¹, hinv_sq]
      _ = -(lam * v_val * (b - c) * b * Z / R ^ 2) * ξ i := by
          rw [hu_def, hY_eq]
          have hcYbZ' : c * (R - Z) + b * Z ≠ 0 := by rwa [← hY_eq]
          field_simp
          ring
  · simp only [if_neg hi]
    calc c * (lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * ξ i -
          (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * Y +
            lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * Z) *
            ‖ξ‖⁻¹ * (‖ξ‖⁻¹ * ξ i))
        = c * (lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * ξ i -
          (-(lam * v_val * (b - c) * Z / (u * R ^ 2)) * Y +
            lam * v_val * (b - c) * c * Y / (b * u * R ^ 2) * Z) * (R⁻¹ * ξ i)) := by
          rw [mul_assoc _ ‖ξ‖⁻¹, hinv_sq]
      _ = lam * v_val * (b - c) * c * Y / R ^ 2 * ξ i := by
          rw [hu_def, hY_eq]
          have hcYbZ' : c * (R - Z) + b * Z ≠ 0 := by rwa [← hY_eq]
          field_simp
          ring

private noncomputable def explicitFDiagDeriv {n : ℕ}
    (r : ℕ) (b c h s : ℝ) (i : Fin n) (ξ : Euc n) : ℝ :=
  let u := coordU r b c ξ
  let v := phi0 r h s u
  let w := wFn s u
  let lam := lamFn r h s u
  let Y := coordY r ξ
  let Z := coordZ r ξ
  let R := coordR ξ
  if i.1 < r then
    -(lam * v * (b - c) * b * Z / R ^ 2) +
      (4 * lam * v * (b - c) * b * Z / R ^ 3 +
        v * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) * (ξ i) ^ 2
  else
    (lam * v * (b - c) * c * Y / R ^ 2) +
      (-4 * lam * v * (b - c) * c * Y / R ^ 3 +
        v * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 / (b * u * R ^ 4)) * (ξ i) ^ 2

private lemma hasFDerivAt_explicitF_and_diag {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (i : Fin n) {ξ : Euc n} (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ (explicitF r b c h s i) ξ ∧
      fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ)) =
        explicitFDiagDeriv r b c h s i ξ := by
  have hb0 : b ≠ 0 := hb.ne'
  have hR_pos : 0 < coordR ξ := coordR_pos hξ
  have hR0 : coordR ξ ≠ 0 := hR_pos.ne'
  have hR20 : (coordR ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  have hu_pos : 0 < coordU r b c ξ := coordU_pos r hb hc hξ
  have hu0 : coordU r b c ξ ≠ 0 := hu_pos.ne'
  have hpsi : HasFDerivAt (fun y : Euc n => psiFn r h s (coordU r b c y))
      (psiDeriv r h s (coordU r b c ξ) • coordUDeriv r b c ξ) ξ :=
    (hasDerivAt_psiFn r h hs hu_pos).comp_hasFDerivAt ξ (hasFDerivAt_coordU r c hb hξ)
  have hR : HasFDerivAt coordR (sumSqCLM Finset.univ ξ) ξ :=
    hasFDerivAt_sum_sq Finset.univ ξ
  have hR2 : HasFDerivAt (fun y : Euc n => (coordR y) ^ 2)
      ((2 * coordR ξ) • sumSqCLM Finset.univ ξ) ξ := by
    convert hR.fun_mul hR using 1
    · ext y; exact sq (coordR y)
    · ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  have hproj : HasFDerivAt (fun y : Euc n => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  by_cases hi : i.1 < r
  · have hF_eq : explicitF r b c h s i =
        fun y : Euc n =>
          -(((psiFn r h s (coordU r b c y) * ((b - c) * b * coordZ r y)) / (coordR y) ^ 2)) *
            y i := by
      ext y
      unfold explicitF psiFn
      rw [if_pos hi]
      ring
    have hZ : HasFDerivAt (fun y : Euc n => (b - c) * b * coordZ r y)
        (((b - c) * b) • sumSqCLM (block2 n r) ξ) ξ :=
      (hasFDerivAt_sum_sq (block2 n r) ξ).const_smul ((b - c) * b)
    have hnum := hpsi.fun_mul hZ
    have hquot := (hasFDerivAt_fun_div hnum hR2 hR20).fun_neg
    have htot := hquot.fun_mul hproj
    rw [hF_eq]
    refine ⟨htot.differentiableAt, ?_⟩
    rw [htot.fderiv]
    have hi2 : i ∉ block2 n r := by simp [block2]; omega
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, PiLp.single_eq_same, sumSqCLM_apply_single,
      Finset.mem_univ, if_true, if_neg hi2, coordUDeriv_apply_single r c hb hξ i, if_pos hi]
    unfold explicitFDiagDeriv psiDeriv psiFn
    rw [if_pos hi]
    dsimp only
    set u := coordU r b c ξ
    set v_val := phi0 r h s u
    set w := wFn s u
    set lam := lamFn r h s u
    set Z := coordZ r ξ
    set R := coordR ξ
    field_simp
    ring
  · have hF_eq : explicitF r b c h s i =
        fun y : Euc n =>
          ((psiFn r h s (coordU r b c y) * ((b - c) * c * coordY r y)) / (coordR y) ^ 2) *
            y i := by
      ext y
      unfold explicitF psiFn
      rw [if_neg hi]
      ring
    have hY : HasFDerivAt (fun y : Euc n => (b - c) * c * coordY r y)
        (((b - c) * c) • sumSqCLM (block1 n r) ξ) ξ :=
      (hasFDerivAt_sum_sq (block1 n r) ξ).const_smul ((b - c) * c)
    have hnum := hpsi.fun_mul hY
    have hquot := hasFDerivAt_fun_div hnum hR2 hR20
    have htot := hquot.fun_mul hproj
    rw [hF_eq]
    refine ⟨htot.differentiableAt, ?_⟩
    rw [htot.fderiv]
    have hi1 : i ∉ block1 n r := by simp [block1, hi]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, PiLp.single_eq_same, sumSqCLM_apply_single,
      Finset.mem_univ, if_true, if_neg hi1, coordUDeriv_apply_single r c hb hξ i, if_neg hi]
    unfold explicitFDiagDeriv psiDeriv psiFn
    rw [if_neg hi]
    dsimp only
    set u := coordU r b c ξ
    set v_val := phi0 r h s u
    set w := wFn s u
    set lam := lamFn r h s u
    set Y := coordY r ξ
    set R := coordR ξ
    field_simp
    ring

private lemma residual_eq_twoBlockPsi_div_coordR {n r : ℕ} (hr : r ≤ n)
    {b c : ℝ} (m₁ m₂ φ a h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) {ξ : Euc n} (hξ : ξ ≠ 0) :
    let v_val := phi0 r h s (coordU r b c ξ);
    let θ : Euc n := ‖ξ‖⁻¹ • ξ;
    let divF := ∑ i : Fin n,
      fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ));
    -divF / v_val + a * (φ - 2 * matQuad (twoBlockDiag n r m₁ m₂) θ) / ‖ξ‖ ^ 2 =
      twoBlockPsi r (n - r) b c m₁ m₂ φ a h s (coordZ r ξ / coordR ξ) / coordR ξ := by
  dsimp only
  set u := coordU r b c ξ
  set v_val := phi0 r h s u
  set w := wFn s u
  set lam := lamFn r h s u
  set Y := coordY r ξ
  set Z := coordZ r ξ
  set R := coordR ξ
  set t := Z / R
  have hb0 : b ≠ 0 := hb.ne'
  have hR_pos : 0 < R := coordR_pos hξ
  have hR0 : R ≠ 0 := hR_pos.ne'
  have hu_pos : 0 < u := coordU_pos r hb hc hξ
  have hu0 : u ≠ 0 := hu_pos.ne'
  have hv0 : v_val ≠ 0 := (phi0_pos r h hs hu_pos).ne'
  have hYZ : Y + Z = R := coordY_add_coordZ r ξ
  have hY_eq : Y = R - Z := by linarith
  have hdiv : ∑ i : Fin n,
      fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ)) =
      -(r : ℝ) * (lam * v_val * (b - c) * b * Z / R ^ 2) +
        (4 * lam * v_val * (b - c) * b * Z / R ^ 3 +
          v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) * Y +
        (((n - r : ℕ) : ℝ) * (lam * v_val * (b - c) * c * Y / R ^ 2) +
          (-4 * lam * v_val * (b - c) * c * Y / R ^ 3 +
            v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 / (b * u * R ^ 4)) *
            Z) := by
    have hcongr : ∑ i : Fin n,
        fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ)) =
        ∑ i : Fin n, explicitFDiagDeriv r b c h s i ξ :=
      Finset.sum_congr rfl fun i _ => (hasFDerivAt_explicitF_and_diag r h hb hc hs i hξ).2
    rw [hcongr, ← sum_block1_add_block2 r]
    have hs1 : ∑ i ∈ block1 n r, explicitFDiagDeriv r b c h s i ξ =
        -(r : ℝ) * (lam * v_val * (b - c) * b * Z / R ^ 2) +
          (4 * lam * v_val * (b - c) * b * Z / R ^ 3 +
            v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) * Y := by
      calc ∑ i ∈ block1 n r, explicitFDiagDeriv r b c h s i ξ
          = ∑ i ∈ block1 n r,
              (-(lam * v_val * (b - c) * b * Z / R ^ 2) +
                (4 * lam * v_val * (b - c) * b * Z / R ^ 3 +
                  v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) *
                  (ξ i) ^ 2) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [block1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              unfold explicitFDiagDeriv
              rw [if_pos hi]
        _ = -(r : ℝ) * (lam * v_val * (b - c) * b * Z / R ^ 2) +
              (4 * lam * v_val * (b - c) * b * Z / R ^ 3 +
                v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) * Y := by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_block1 hr, nsmul_eq_mul,
                ← Finset.mul_sum]
              dsimp only [Y, coordY]
              ring
    have hs2 : ∑ i ∈ block2 n r, explicitFDiagDeriv r b c h s i ξ =
        ((n - r : ℕ) : ℝ) * (lam * v_val * (b - c) * c * Y / R ^ 2) +
          (-4 * lam * v_val * (b - c) * c * Y / R ^ 3 +
            v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 / (b * u * R ^ 4)) *
            Z := by
      calc ∑ i ∈ block2 n r, explicitFDiagDeriv r b c h s i ξ
          = ∑ i ∈ block2 n r,
              ((lam * v_val * (b - c) * c * Y / R ^ 2) +
                (-4 * lam * v_val * (b - c) * c * Y / R ^ 3 +
                  v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 /
                    (b * u * R ^ 4)) * (ξ i) ^ 2) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [block2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hnot : ¬ i.1 < r := Nat.not_lt_of_ge hi
              unfold explicitFDiagDeriv
              rw [if_neg hnot]
        _ = ((n - r : ℕ) : ℝ) * (lam * v_val * (b - c) * c * Y / R ^ 2) +
              (-4 * lam * v_val * (b - c) * c * Y / R ^ 3 +
                v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 /
                  (b * u * R ^ 4)) * Z := by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_block2 hr, nsmul_eq_mul,
                ← Finset.mul_sum]
              dsimp only [Z, coordZ]
    rw [hs1, hs2]
  have hmQ : matQuad (twoBlockDiag n r m₁ m₂) (‖ξ‖⁻¹ • ξ) = m₁ * (1 - t) + m₂ * t := by
    rw [twoBlockDiag, matQuad_diagonal, ← sum_block1_add_block2 r]
    have hnorm_sq : (‖ξ‖⁻¹) ^ 2 = R⁻¹ := by
      rw [inv_pow, norm_sq_eq_coordR]
    have hm1 : ∑ i ∈ block1 n r, twoBlockVec n r m₁ m₂ i * ((‖ξ‖⁻¹ • ξ) i) ^ 2 =
        m₁ * R⁻¹ * Y := by
      calc ∑ i ∈ block1 n r, twoBlockVec n r m₁ m₂ i * ((‖ξ‖⁻¹ • ξ) i) ^ 2
          = ∑ i ∈ block1 n r, (m₁ * (‖ξ‖⁻¹) ^ 2) * (ξ i) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [block1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [twoBlockVec, if_pos hi, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = m₁ * R⁻¹ * Y := by
              rw [← Finset.mul_sum, hnorm_sq]
              rfl
    have hm2 : ∑ i ∈ block2 n r, twoBlockVec n r m₁ m₂ i * ((‖ξ‖⁻¹ • ξ) i) ^ 2 =
        m₂ * R⁻¹ * Z := by
      calc ∑ i ∈ block2 n r, twoBlockVec n r m₁ m₂ i * ((‖ξ‖⁻¹ • ξ) i) ^ 2
          = ∑ i ∈ block2 n r, (m₂ * (‖ξ‖⁻¹) ^ 2) * (ξ i) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [block2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hnot : ¬ i.1 < r := Nat.not_lt_of_ge hi
              simp only [twoBlockVec, if_neg hnot, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = m₂ * R⁻¹ * Z := by
              rw [← Finset.mul_sum, hnorm_sq]
              rfl
    rw [hm1, hm2]
    dsimp only [t]
    rw [hY_eq]
    field_simp
  have hu_def : u = (c * Y + b * Z) / (b * R) := rfl
  have ht_def : t = Z / R := rfl
  have hu_t : (c * (1 - t) + b * t) / b = u := by
    rw [hu_def, ht_def, hY_eq]
    field_simp
  have hpsi_t : twoBlockPsi r (n - r) b c m₁ m₂ φ a h s t =
      lam * (b - c) * ((r : ℝ) * b * t - ((n - r : ℕ) : ℝ) * c * (1 - t)) -
        (4 * lam + lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * (1 - t) * t +
        a * (φ - 2 * (m₁ * (1 - t) + m₂ * t)) := by
    unfold twoBlockPsi
    dsimp only
    rw [hu_t]
    rfl
  rw [hdiv, hmQ, norm_sq_eq_coordR, hpsi_t]
  change -(-(r : ℝ) * (lam * v_val * (b - c) * b * Z / R ^ 2) +
        (4 * lam * v_val * (b - c) * b * Z / R ^ 3 +
          v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * Z ^ 2 / (u * R ^ 4)) * Y +
        (((n - r : ℕ) : ℝ) * (lam * v_val * (b - c) * c * Y / R ^ 2) +
          (-4 * lam * v_val * (b - c) * c * Y / R ^ 3 +
            v_val * (lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * c * Y ^ 2 / (b * u * R ^ 4)) *
            Z)) / v_val +
      a * (φ - 2 * (m₁ * (1 - t) + m₂ * t)) / R =
    (lam * (b - c) * ((r : ℝ) * b * t - ((n - r : ℕ) : ℝ) * c * (1 - t)) -
        (4 * lam + lam ^ 2 - h * (1 - w ^ 2)) * (b - c) ^ 2 * (1 - t) * t +
        a * (φ - 2 * (m₁ * (1 - t) + m₂ * t))) / R
  have hcYbZ_pos : 0 < c * Y + b * Z := by
    have h1 : u * (b * R) = c * Y + b * Z := div_mul_cancel₀ _ (mul_ne_zero hb0 hR0)
    rw [← h1]
    exact mul_pos hu_pos (mul_pos hb hR_pos)
  rw [hu_def, ht_def, hY_eq]
  have hcYbZ' : c * (R - Z) + b * Z ≠ 0 := by
    rw [← hY_eq]
    exact hcYbZ_pos.ne'
  field_simp
  ring

/-! ### Section 5: Continuity on `{0}ᶜ` and master `SatisfiesPointwiseFourier` theorem -/

private lemma continuousOn_coordY {n : ℕ} (r : ℕ) :
    ContinuousOn (coordY r : Euc n → ℝ) ({0}ᶜ) :=
  continuousOn_finsetSum (block1 n r) fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).continuousOn

private lemma continuousOn_coordZ {n : ℕ} (r : ℕ) :
    ContinuousOn (coordZ r : Euc n → ℝ) ({0}ᶜ) :=
  continuousOn_finsetSum (block2 n r) fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).continuousOn

private lemma continuousOn_coordR {n : ℕ} :
    ContinuousOn (coordR : Euc n → ℝ) ({0}ᶜ) :=
  continuousOn_finsetSum Finset.univ fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).continuousOn

private lemma continuousOn_coordU {n : ℕ} (r : ℕ) {b : ℝ} (c : ℝ) (hb : 0 < b) :
    ContinuousOn (coordU r b c : Euc n → ℝ) ({0}ᶜ) := by
  refine ((continuousOn_const.mul (continuousOn_coordY r)).add
    (continuousOn_const.mul (continuousOn_coordZ r))).div
    (continuousOn_const.mul continuousOn_coordR) ?_
  intro ξ hξ
  exact (mul_pos hb (coordR_pos (Set.mem_compl_singleton_iff.mp hξ))).ne'

private lemma continuousOn_phi0_coordU {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    ContinuousOn (fun ξ : Euc n => phi0 r h s (coordU r b c ξ)) ({0}ᶜ) := by
  have hu := continuousOn_coordU (n := n) r c hb
  have h1 : ContinuousOn (fun ξ : Euc n => (coordU r b c ξ) ^ (((r : ℝ) / 2 + h) / 2)) ({0}ᶜ) :=
    hu.rpow_const fun ξ hξ =>
      Or.inl (coordU_pos r hb hc (Set.mem_compl_singleton_iff.mp hξ)).ne'
  have h1us : ContinuousOn (fun ξ : Euc n => 1 + coordU r b c ξ / s) ({0}ᶜ) :=
    continuousOn_const.add (hu.div continuousOn_const fun _ _ => hs.ne')
  have h2 : ContinuousOn (fun ξ : Euc n => (1 + coordU r b c ξ / s) ^ (-h)) ({0}ᶜ) :=
    h1us.rpow_const fun ξ hξ => Or.inl <| by
      have hu_pos := coordU_pos r hb hc (Set.mem_compl_singleton_iff.mp hξ)
      positivity
  exact h1.mul h2

private lemma continuousOn_wFn_coordU {n : ℕ} (r : ℕ) {b c s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    ContinuousOn (fun ξ : Euc n => wFn s (coordU r b c ξ)) ({0}ᶜ) := by
  have hu := continuousOn_coordU (n := n) r c hb
  refine (continuousOn_const.sub hu).div (continuousOn_const.add hu) ?_
  intro ξ hξ
  have hu_pos := coordU_pos r hb hc (Set.mem_compl_singleton_iff.mp hξ)
  linarith

private lemma continuousOn_lamFn_coordU {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    ContinuousOn (fun ξ : Euc n => lamFn r h s (coordU r b c ξ)) ({0}ᶜ) :=
  continuousOn_const.add
    (continuousOn_const.mul (continuousOn_wFn_coordU r hb hc hs))

private lemma continuousOn_explicitF {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (i : Fin n) :
    ContinuousOn (explicitF r b c h s i : Euc n → ℝ) ({0}ᶜ) := by
  have hlam := continuousOn_lamFn_coordU (n := n) r h hb hc hs
  have hv := continuousOn_phi0_coordU (n := n) r h hb hc hs
  have hR2 : ContinuousOn (fun ξ : Euc n => (coordR ξ) ^ 2) ({0}ᶜ) :=
    continuousOn_coordR.pow 2
  have hR2_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), (coordR ξ) ^ 2 ≠ 0 := fun ξ hξ =>
    pow_ne_zero 2 (coordR_pos (Set.mem_compl_singleton_iff.mp hξ)).ne'
  have hxi : ContinuousOn (fun ξ : Euc n => ξ i) ({0}ᶜ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  by_cases hi : i.1 < r
  · have heq : (explicitF r b c h s i : Euc n → ℝ) =
        fun ξ => -(lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) *
          (b - c) * b * coordZ r ξ / (coordR ξ) ^ 2) * ξ i := by
      ext ξ; unfold explicitF; rw [if_pos hi]
    rw [heq]
    exact ((((((hlam.mul hv).mul continuousOn_const).mul continuousOn_const).mul
      (continuousOn_coordZ r)).div hR2 hR2_ne).neg).mul hxi
  · have heq : (explicitF r b c h s i : Euc n → ℝ) =
        fun ξ => (lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) *
          (b - c) * c * coordY r ξ / (coordR ξ) ^ 2) * ξ i := by
      ext ξ; unfold explicitF; rw [if_neg hi]
    rw [heq]
    exact (((((hlam.mul hv).mul continuousOn_const).mul continuousOn_const).mul
      (continuousOn_coordY r)).div hR2 hR2_ne).mul hxi

private lemma continuousOn_fderiv_explicitF {n : ℕ} (r : ℕ) {b c : ℝ} (h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (i : Fin n) :
    ContinuousOn
      (fun ξ : Euc n => fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ)))
      ({0}ᶜ) := by
  have hlam := continuousOn_lamFn_coordU (n := n) r h hb hc hs
  have hv := continuousOn_phi0_coordU (n := n) r h hb hc hs
  have hw := continuousOn_wFn_coordU (n := n) r hb hc hs
  have hu := continuousOn_coordU (n := n) r c hb
  have hR := continuousOn_coordR (n := n)
  have hxi2 : ContinuousOn (fun ξ : Euc n => (ξ i) ^ 2) ({0}ᶜ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).continuousOn
  have hR_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), coordR ξ ≠ 0 := fun ξ hξ =>
    (coordR_pos (Set.mem_compl_singleton_iff.mp hξ)).ne'
  have hu_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), coordU r b c ξ ≠ 0 := fun ξ hξ =>
    (coordU_pos r hb hc (Set.mem_compl_singleton_iff.mp hξ)).ne'
  let cOn (v : ℝ) : ContinuousOn (fun _ : Euc n => v) ({0}ᶜ) := continuousOn_const
  have hdiag : ContinuousOn (explicitFDiagDeriv r b c h s i : Euc n → ℝ) ({0}ᶜ) := by
    by_cases hi : i.1 < r
    · have heq : (explicitFDiagDeriv r b c h s i : Euc n → ℝ) = fun ξ =>
          -(lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) * (b - c) * b *
              coordZ r ξ / (coordR ξ) ^ 2) +
            (4 * lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) * (b - c) * b *
                coordZ r ξ / (coordR ξ) ^ 3 +
              phi0 r h s (coordU r b c ξ) *
                ((lamFn r h s (coordU r b c ξ)) ^ 2 -
                  h * (1 - (wFn s (coordU r b c ξ)) ^ 2)) *
                (b - c) ^ 2 * (coordZ r ξ) ^ 2 /
                (coordU r b c ξ * (coordR ξ) ^ 4)) * (ξ i) ^ 2 := by
        ext ξ; unfold explicitFDiagDeriv; rw [if_pos hi]
      rw [heq]
      have ht1 := (((((hlam.mul hv).mul (cOn (b - c))).mul (cOn b)).mul
        (continuousOn_coordZ r)).div (hR.pow 2) (fun ξ hξ => pow_ne_zero 2 (hR_ne ξ hξ))).neg
      have ht2 := ((((((cOn 4).mul hlam).mul hv).mul (cOn (b - c))).mul
        (cOn b)).mul (continuousOn_coordZ r)).div (hR.pow 3)
        (fun ξ hξ => pow_ne_zero 3 (hR_ne ξ hξ))
      have hbr := (hlam.pow 2).sub ((cOn h).mul ((cOn 1).sub (hw.pow 2)))
      have ht3 := (((hv.mul hbr).mul (cOn ((b - c) ^ 2))).mul ((continuousOn_coordZ r).pow 2)).div
        (hu.mul (hR.pow 4))
        (fun ξ hξ => mul_ne_zero (hu_ne ξ hξ) (pow_ne_zero 4 (hR_ne ξ hξ)))
      exact ht1.add ((ht2.add ht3).mul hxi2)
    · have heq : (explicitFDiagDeriv r b c h s i : Euc n → ℝ) = fun ξ =>
          (lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) * (b - c) * c *
              coordY r ξ / (coordR ξ) ^ 2) +
            (-4 * lamFn r h s (coordU r b c ξ) * phi0 r h s (coordU r b c ξ) * (b - c) * c *
                coordY r ξ / (coordR ξ) ^ 3 +
              phi0 r h s (coordU r b c ξ) *
                ((lamFn r h s (coordU r b c ξ)) ^ 2 -
                  h * (1 - (wFn s (coordU r b c ξ)) ^ 2)) *
                (b - c) ^ 2 * c * (coordY r ξ) ^ 2 /
                (b * coordU r b c ξ * (coordR ξ) ^ 4)) * (ξ i) ^ 2 := by
        ext ξ; unfold explicitFDiagDeriv; rw [if_neg hi]
      rw [heq]
      have ht1 := ((((hlam.mul hv).mul (cOn (b - c))).mul (cOn c)).mul
        (continuousOn_coordY r)).div (hR.pow 2) (fun ξ hξ => pow_ne_zero 2 (hR_ne ξ hξ))
      have ht2 := ((((((cOn (-4)).mul hlam).mul hv).mul (cOn (b - c))).mul
        (cOn c)).mul (continuousOn_coordY r)).div (hR.pow 3)
        (fun ξ hξ => pow_ne_zero 3 (hR_ne ξ hξ))
      have hbr := (hlam.pow 2).sub ((cOn h).mul ((cOn 1).sub (hw.pow 2)))
      have ht3 := ((((hv.mul hbr).mul (cOn ((b - c) ^ 2))).mul (cOn c)).mul
        ((continuousOn_coordY r).pow 2)).div
        (((cOn b).mul hu).mul (hR.pow 4))
        (fun ξ hξ => mul_ne_zero (mul_ne_zero hb.ne' (hu_ne ξ hξ))
          (pow_ne_zero 4 (hR_ne ξ hξ)))
      exact ht1.add ((ht2.add ht3).mul hxi2)
  refine hdiag.congr fun ξ hξ => ?_
  exact (hasFDerivAt_explicitF_and_diag r h hb hc hs i
    (Set.mem_compl_singleton_iff.mp hξ)).2

private lemma continuousOn_norm_projB_sq {n : ℕ} (d : Fin n → ℝ)
    {g : Euc n → Euc n} (hg : ∀ i : Fin n, ContinuousOn (fun ξ : Euc n => g ξ i) ({0}ᶜ)) :
    ContinuousOn (fun ξ : Euc n => ‖projB (Matrix.diagonal d) (‖ξ‖⁻¹ • ξ) (g ξ)‖ ^ 2) ({0}ᶜ) := by
  have hinv : ContinuousOn (fun ξ : Euc n => ‖ξ‖⁻¹) ({0}ᶜ) :=
    continuous_norm.continuousOn.inv₀ fun ξ hξ =>
      norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.mp hξ)
  have hθ : ∀ j : Fin n, ContinuousOn (fun ξ : Euc n => (‖ξ‖⁻¹ • ξ) j) ({0}ᶜ) := fun j =>
    hinv.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
  have hBg : ∀ j : Fin n,
      ContinuousOn (fun ξ : Euc n => matMulEuc (Matrix.diagonal d) (g ξ) j) ({0}ᶜ) := by
    intro j
    have heq : (fun ξ : Euc n => matMulEuc (Matrix.diagonal d) (g ξ) j) =
        fun ξ => d j * g ξ j := by
      ext ξ; exact matMulEuc_diagonal_apply d (g ξ) j
    rw [heq]
    exact continuousOn_const.mul (hg j)
  have hinner : ContinuousOn
      (fun ξ : Euc n => inner ℝ (matMulEuc (Matrix.diagonal d) (g ξ)) (‖ξ‖⁻¹ • ξ)) ({0}ᶜ) := by
    have heq : (fun ξ : Euc n => inner ℝ (matMulEuc (Matrix.diagonal d) (g ξ)) (‖ξ‖⁻¹ • ξ)) =
        fun ξ => ∑ j : Fin n, matMulEuc (Matrix.diagonal d) (g ξ) j * (‖ξ‖⁻¹ • ξ) j := by
      ext ξ; exact euc_inner_eq _ _
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun j _ => (hBg j).mul (hθ j)
  have heq_norm : (fun ξ : Euc n => ‖projB (Matrix.diagonal d) (‖ξ‖⁻¹ • ξ) (g ξ)‖ ^ 2) =
      fun ξ => ∑ i : Fin n,
        (matMulEuc (Matrix.diagonal d) (g ξ) i -
          inner ℝ (matMulEuc (Matrix.diagonal d) (g ξ)) (‖ξ‖⁻¹ • ξ) * (‖ξ‖⁻¹ • ξ) i) ^ 2 := by
    ext ξ
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [heq_norm]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    ((hBg i).sub (hinner.mul (hθ i))).pow 2

private lemma satisfiesPointwiseFourier_twoBlock {n r : ℕ} (hr : r ≤ n)
    {b c : ℝ} (m₁ m₂ φ a h : ℝ) {s : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hpsi : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ twoBlockPsi r (n - r) b c m₁ m₂ φ a h s t) :
    SatisfiesPointwiseFourier φ a (twoBlockDiag n r b c)
      (twoBlockDiag n r (b - m₁) (c - m₂)) := by
  unfold SatisfiesPointwiseFourier
  dsimp only
  have hm_eq : twoBlockDiag n r b c - twoBlockDiag n r (b - m₁) (c - m₂) =
      twoBlockDiag n r m₁ m₂ := by
    rw [twoBlockDiag_sub]
    congr 1 <;> ring
  intro χ hχ_smooth hχ_comp hχ_zero
  rw [hm_eq]
  set B := twoBlockDiag n r b c
  set m := twoBlockDiag n r m₁ m₂
  set vFn : Euc n → ℝ := fun ξ => phi0 r h s (coordU r b c ξ)
  set wFnX : Euc n → ℝ := fun ξ => χ ξ / vFn ξ
  set qFnX : Euc n → ℝ := fun ξ => (χ ξ) ^ 2 / vFn ξ
  set integrand : Euc n → ℝ := fun ξ =>
    if ξ = 0 then 0
    else
      let θ : Euc n := ‖ξ‖⁻¹ • ξ
      let gradχ : Euc n := WithLp.toLp 2 fun i => fderiv ℝ χ ξ (EuclideanSpace.single i 1)
      let Bgrad : Euc n := matMulEuc B gradχ
      let projBgrad : Euc n := Bgrad - inner ℝ Bgrad θ • θ
      ‖projBgrad‖ ^ 2 + a * (φ - 2 * matQuad m θ) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2
  change Integrable integrand volume ∧ 0 ≤ ∫ ξ, integrand ξ ∂volume
  have hχ_diff : Differentiable ℝ χ := hχ_smooth.differentiable (by simp)
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_fderiv_cont : ∀ i : Fin n,
      Continuous (fun ξ : Euc n => fderiv ℝ χ ξ (EuclideanSpace.single i (1 : ℝ))) := fun i =>
    (hχ_smooth.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk
        (show Continuous (fun _ : Euc n => EuclideanSpace.single i (1 : ℝ)) from continuous_const))
  have hK_closed : IsClosed (tsupport χ) := isClosed_tsupport χ
  have hχ_vanish : ∀ x : Euc n, x ∉ tsupport χ → χ x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport hx
  have hw_tsupp : tsupport wFnX ⊆ tsupport χ := by
    rw [tsupport, ← hK_closed.closure_eq]
    refine closure_mono (Function.support_subset_iff'.2 fun x hx => ?_)
    simp [wFnX, hχ_vanish x hx]
  have hq_tsupp : tsupport qFnX ⊆ tsupport χ := by
    rw [tsupport, ← hK_closed.closure_eq]
    refine closure_mono (Function.support_subset_iff'.2 fun x hx => ?_)
    simp [qFnX, hχ_vanish x hx]
  have h0q : (0 : Euc n) ∉ tsupport qFnX := fun h0 => hχ_zero (hq_tsupp h0)
  have hv_pos : ∀ {ξ : Euc n}, ξ ≠ 0 → 0 < vFn ξ := fun hξ =>
    phi0_pos r h hs (coordU_pos r hb hc hξ)
  have hfw : ∀ {ξ : Euc n}, ξ ≠ 0 →
      HasFDerivAt wFnX
        (((vFn ξ)⁻¹) • fderiv ℝ χ ξ -
          (χ ξ / (vFn ξ) ^ 2) •
            ((lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
              coordUDeriv r b c ξ)) ξ := by
    intro ξ hξ
    exact hasFDerivAt_fun_div (hχ_diff ξ).hasFDerivAt
      (hasFDerivAt_vFn r h hb hc hs hξ) (hv_pos hξ).ne'
  have hfq : ∀ {ξ : Euc n}, ξ ≠ 0 →
      HasFDerivAt qFnX
        (((vFn ξ)⁻¹) • ((2 * χ ξ) • fderiv ℝ χ ξ) -
          ((χ ξ) ^ 2 / (vFn ξ) ^ 2) •
            ((lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
              coordUDeriv r b c ξ)) ξ := by
    intro ξ hξ
    have hχ2 : HasFDerivAt (fun y : Euc n => (χ y) ^ 2) ((2 * χ ξ) • fderiv ℝ χ ξ) ξ := by
      convert (hχ_diff ξ).hasFDerivAt.fun_mul (hχ_diff ξ).hasFDerivAt using 1
      · ext y; exact sq (χ y)
      · ext u
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
    exact hasFDerivAt_fun_div hχ2 (hasFDerivAt_vFn r h hb hc hs hξ) (hv_pos hξ).ne'
  have hq_diff : ∀ x : Euc n, DifferentiableAt ℝ qFnX x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact (HasFDerivAt.of_notMem_tsupport ℝ h0q).differentiableAt
    · exact (hfq hx).differentiableAt
  let cOn (v : ℝ) : ContinuousOn (fun _ : Euc n => v) ({0}ᶜ) := continuousOn_const
  have hvDeriv_cont : ∀ i : Fin n,
      ContinuousOn
        (fun ξ : Euc n =>
          ((lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
            coordUDeriv r b c ξ) (EuclideanSpace.single i (1 : ℝ))) ({0}ᶜ) := by
    intro i
    have h1 : ContinuousOn
        (fun ξ : Euc n => lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ))
        ({0}ᶜ) :=
      ((continuousOn_lamFn_coordU r h hb hc hs).mul
        (continuousOn_phi0_coordU r h hb hc hs)).div
        ((cOn 2).mul (continuousOn_coordU r c hb))
        (fun ξ hξ => mul_ne_zero two_ne_zero
          (coordU_pos r hb hc (Set.mem_compl_singleton_iff.mp hξ)).ne')
    have h2 : ContinuousOn
        (fun ξ : Euc n => coordUDeriv r b c ξ (EuclideanSpace.single i (1 : ℝ))) ({0}ᶜ) := by
      have hR2_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), b * (coordR ξ) ^ 2 ≠ 0 := fun ξ hξ =>
        mul_ne_zero hb.ne' (pow_ne_zero 2
          (coordR_pos (Set.mem_compl_singleton_iff.mp hξ)).ne')
      have hxi : ContinuousOn (fun ξ : Euc n => ξ i) ({0}ᶜ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
      by_cases hi : i.1 < r
      · have hform2 : ContinuousOn
            (fun ξ : Euc n => -2 * (b - c) * coordZ r ξ / (b * (coordR ξ) ^ 2) * ξ i) ({0}ᶜ) :=
          ((((cOn (-2 * (b - c))).mul (continuousOn_coordZ r)).div
            ((cOn b).mul (continuousOn_coordR.pow 2)) hR2_ne).mul hxi)
        refine hform2.congr fun ξ hξ => ?_
        rw [coordUDeriv_apply_single r c hb (Set.mem_compl_singleton_iff.mp hξ) i, if_pos hi]
      · have hform2 : ContinuousOn
            (fun ξ : Euc n => 2 * (b - c) * coordY r ξ / (b * (coordR ξ) ^ 2) * ξ i) ({0}ᶜ) :=
          ((((cOn (2 * (b - c))).mul (continuousOn_coordY r)).div
            ((cOn b).mul (continuousOn_coordR.pow 2)) hR2_ne).mul hxi)
        refine hform2.congr fun ξ hξ => ?_
        rw [coordUDeriv_apply_single r c hb (Set.mem_compl_singleton_iff.mp hξ) i, if_neg hi]
    exact h1.mul h2
  have hw_grad_cont : ∀ i : Fin n,
      ContinuousOn (fun ξ : Euc n => eucGrad wFnX ξ i) ({0}ᶜ) := by
    intro i
    have hv := continuousOn_phi0_coordU (n := n) r h hb hc hs
    have hv_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), vFn ξ ≠ 0 := fun ξ hξ =>
      (hv_pos (Set.mem_compl_singleton_iff.mp hξ)).ne'
    have hform : ContinuousOn
        (fun ξ : Euc n =>
          (vFn ξ)⁻¹ * fderiv ℝ χ ξ (EuclideanSpace.single i (1 : ℝ)) -
            (χ ξ / (vFn ξ) ^ 2) *
              (((lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
                coordUDeriv r b c ξ) (EuclideanSpace.single i (1 : ℝ)))) ({0}ᶜ) :=
      ((hv.inv₀ hv_ne).mul (hχ_fderiv_cont i).continuousOn).sub
        ((hχ_cont.continuousOn.div (hv.pow 2)
          (fun ξ hξ => pow_ne_zero 2 (hv_ne ξ hξ))).mul (hvDeriv_cont i))
    refine hform.congr fun ξ hξ => ?_
    unfold eucGrad
    rw [PiLp.toLp_apply, (hfw (Set.mem_compl_singleton_iff.mp hξ)).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hq_fderiv_cont : ∀ i : Fin n,
      ContinuousOn
        (fun ξ : Euc n => fderiv ℝ qFnX ξ (EuclideanSpace.single i (1 : ℝ))) ({0}ᶜ) := by
    intro i
    have hv := continuousOn_phi0_coordU (n := n) r h hb hc hs
    have hv_ne : ∀ ξ ∈ ({0}ᶜ : Set (Euc n)), vFn ξ ≠ 0 := fun ξ hξ =>
      (hv_pos (Set.mem_compl_singleton_iff.mp hξ)).ne'
    have hform : ContinuousOn
        (fun ξ : Euc n =>
          (vFn ξ)⁻¹ * ((2 * χ ξ) * fderiv ℝ χ ξ (EuclideanSpace.single i (1 : ℝ))) -
            ((χ ξ) ^ 2 / (vFn ξ) ^ 2) *
              (((lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
                coordUDeriv r b c ξ) (EuclideanSpace.single i (1 : ℝ)))) ({0}ᶜ) :=
      ((hv.inv₀ hv_ne).mul
        (((cOn 2).mul hχ_cont.continuousOn).mul (hχ_fderiv_cont i).continuousOn)).sub
        (((hχ_cont.pow 2).continuousOn.div (hv.pow 2)
          (fun ξ hξ => pow_ne_zero 2 (hv_ne ξ hξ))).mul (hvDeriv_cont i))
    refine hform.congr fun ξ hξ => ?_
    rw [(hfq (Set.mem_compl_singleton_iff.mp hξ)).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hq_cont : ContinuousOn qFnX ({0}ᶜ) :=
    (hχ_cont.pow 2).continuousOn.div (continuousOn_phi0_coordU r h hb hc hs)
      fun ξ hξ => (hv_pos (Set.mem_compl_singleton_iff.mp hξ)).ne'
  have hmQ_cont : ContinuousOn
      (fun ξ : Euc n => matQuad m (‖ξ‖⁻¹ • ξ)) ({0}ᶜ) := by
    have hinv : ContinuousOn (fun ξ : Euc n => ‖ξ‖⁻¹) ({0}ᶜ) :=
      continuous_norm.continuousOn.inv₀ fun ξ hξ =>
        norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.mp hξ)
    have heq : (fun ξ : Euc n => matQuad m (‖ξ‖⁻¹ • ξ)) =
        fun ξ => ∑ i : Fin n, twoBlockVec n r m₁ m₂ i * (‖ξ‖⁻¹ * ξ i) ^ 2 := by
      ext ξ
      have hm_diag : m = Matrix.diagonal (twoBlockVec n r m₁ m₂) := rfl
      rw [hm_diag, matQuad_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      (cOn (twoBlockVec n r m₁ m₂ i)).mul
        ((hinv.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn).pow 2)
  have hU_cont : ContinuousOn
      (fun ξ : Euc n => a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2) ({0}ᶜ) :=
    (((cOn a).mul
      ((cOn φ).sub ((cOn 2).mul hmQ_cont))).mul
      (hχ_cont.pow 2).continuousOn).div ((continuous_norm.pow 2).continuousOn)
      (fun ξ hξ => pow_ne_zero 2
        (norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.mp hξ)))
  have hint_integrand : Integrable integrand volume := by
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero ?_ ?_
    · have h1 : ContinuousOn
          (fun ξ : Euc n => ‖projB B (‖ξ‖⁻¹ • ξ) (eucGrad χ ξ)‖ ^ 2) ({0}ᶜ) :=
        continuousOn_norm_projB_sq (twoBlockVec n r b c)
          (fun i => (hχ_fderiv_cont i).continuousOn)
      refine (h1.add hU_cont).congr fun ξ hξ => ?_
      have hne : ξ ≠ 0 := Set.mem_compl_singleton_iff.mp hξ
      simp only [integrand, if_neg hne]
      rfl
    · intro x hx
      by_cases hx0 : x = 0
      · simp [integrand, hx0]
      · have hfx0 : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hx
        have hgx0 : (WithLp.toLp 2 fun i : Fin n => fderiv ℝ χ x (EuclideanSpace.single i 1)) =
            (0 : Euc n) := by
          ext i
          simp [PiLp.toLp_apply, hfx0]
        have hBg0 : matMulEuc B (0 : Euc n) = 0 := by
          ext i
          simp [B, twoBlockDiag, matMulEuc_diagonal_apply]
        simp [integrand, if_neg hx0, hgx0, hBg0, hχ_vanish x hx]
  refine ⟨hint_integrand, ?_⟩
  set term1 : Euc n → ℝ := fun ξ =>
    if ξ = 0 then 0 else (vFn ξ) ^ 2 * ‖projB B (‖ξ‖⁻¹ • ξ) (eucGrad wFnX ξ)‖ ^ 2
  set termU : Euc n → ℝ := fun ξ =>
    if ξ = 0 then 0 else a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2
  set termF : Fin n → Euc n → ℝ := fun i ξ =>
    explicitF r b c h s i ξ * fderiv ℝ qFnX ξ (EuclideanSpace.single i (1 : ℝ))
  set termDiv : Fin n → Euc n → ℝ := fun i ξ =>
    fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ)) * qFnX ξ
  have hint_term1 : Integrable term1 volume := by
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero ?_ ?_
    · refine (((continuousOn_phi0_coordU r h hb hc hs).pow 2).mul
        (continuousOn_norm_projB_sq (twoBlockVec n r b c) hw_grad_cont)).congr fun ξ hξ => ?_
      have hne : ξ ≠ 0 := Set.mem_compl_singleton_iff.mp hξ
      simp only [term1, if_neg hne]
      rfl
    · intro x hx
      by_cases hx0 : x = 0
      · simp [term1, hx0]
      · have hnotw : x ∉ tsupport wFnX := fun hw => hx (hw_tsupp hw)
        have hfw0 : fderiv ℝ wFnX x = 0 := fderiv_of_notMem_tsupport ℝ hnotw
        have hgw0 : eucGrad wFnX x = 0 := by
          ext i; simp [eucGrad, PiLp.toLp_apply, hfw0]
        have hBg0 : matMulEuc B (0 : Euc n) = 0 := by
          ext i; simp [B, twoBlockDiag, matMulEuc_diagonal_apply]
        simp [term1, if_neg hx0, hgw0, projB, hBg0]
  have hint_termU : Integrable termU volume := by
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero ?_ ?_
    · refine hU_cont.congr fun ξ hξ => ?_
      simp [termU, Set.mem_compl_singleton_iff.mp hξ]
    · intro x hx
      by_cases hx0 : x = 0
      · simp [termU, hx0]
      · simp [termU, if_neg hx0, hχ_vanish x hx]
  have hint_termF : ∀ i : Fin n, Integrable (termF i) volume := by
    intro i
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero
      ((continuousOn_explicitF r h hb hc hs i).mul (hq_fderiv_cont i)) ?_
    intro x hx
    have hnotq : x ∉ tsupport qFnX := fun hq => hx (hq_tsupp hq)
    simp [termF, fderiv_of_notMem_tsupport ℝ hnotq]
  have hint_termDiv : ∀ i : Fin n, Integrable (termDiv i) volume := by
    intro i
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero
      ((continuousOn_fderiv_explicitF r h hb hc hs i).mul hq_cont) ?_
    intro x hx
    simp [termDiv, qFnX, hχ_vanish x hx]
  have hint_Fq : ∀ i : Fin n,
      Integrable (fun ξ : Euc n => explicitF r b c h s i ξ * qFnX ξ) volume := by
    intro i
    refine integrable_of_continuousOn_compl_zero hχ_comp hK_closed hχ_zero
      ((continuousOn_explicitF r h hb hc hs i).mul hq_cont) ?_
    intro x hx
    simp [qFnX, hχ_vanish x hx]
  have hibp : ∀ i : Fin n, ∫ ξ, termF i ξ ∂volume = -∫ ξ, termDiv i ξ ∂volume := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint_termDiv i) (hint_termF i) (hint_Fq i) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := fun h0 => h0q (h0 ▸ hx)
      exact (hasFDerivAt_explicitF_and_diag r h hb hc hs i hx0).1
    · intro x _
      exact hq_diff x
  have hpt_decomp : integrand =
      fun ξ : Euc n => term1 ξ + ((∑ i : Fin n, termF i ξ) + termU ξ) := by
    ext ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hsum0 : ∑ i : Fin n, termF i 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [termF, explicitF_zero]
      simp [integrand, term1, termU, hsum0]
    · have hv_ne : vFn ξ ≠ 0 := (hv_pos hξ).ne'
      have hvD : fderiv ℝ vFn ξ =
          (lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) •
            coordUDeriv r b c ξ :=
        (hasFDerivAt_vFn r h hb hc hs hξ).fderiv
      have hgχ : ∀ i : Fin n,
          eucGrad χ ξ i =
            vFn ξ * eucGrad wFnX ξ i + (χ ξ / vFn ξ) * eucGrad vFn ξ i := by
        intro i
        unfold eucGrad
        simp only [PiLp.toLp_apply, (hfw hξ).fderiv, hvD,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        set A : ℝ := fderiv ℝ χ ξ (EuclideanSpace.single i (1 : ℝ))
        set GV : ℝ := (lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) *
          coordUDeriv r b c ξ (EuclideanSpace.single i (1 : ℝ))
        simp only [div_eq_mul_inv, ← inv_pow]
        calc A = (vFn ξ * (vFn ξ)⁻¹) * A - (vFn ξ * (vFn ξ)⁻¹) * (χ ξ * (vFn ξ)⁻¹ * GV) +
                  (χ ξ * (vFn ξ)⁻¹) * GV := by
                rw [mul_inv_cancel₀ hv_ne]
                ring
          _ = vFn ξ * ((vFn ξ)⁻¹ * A - (χ ξ * (vFn ξ)⁻¹ ^ 2) * GV) +
                (χ ξ * (vFn ξ)⁻¹) * GV := by ring
      have hgq : ∀ i : Fin n,
          eucGrad qFnX ξ i =
            (2 * χ ξ) * eucGrad wFnX ξ i + (χ ξ / vFn ξ) ^ 2 * eucGrad vFn ξ i := by
        intro i
        unfold eucGrad
        simp only [PiLp.toLp_apply, (hfq hξ).fderiv, (hfw hξ).fderiv, hvD,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        set A : ℝ := fderiv ℝ χ ξ (EuclideanSpace.single i (1 : ℝ))
        set GV : ℝ := (lamFn r h s (coordU r b c ξ) * vFn ξ / (2 * coordU r b c ξ)) *
          coordUDeriv r b c ξ (EuclideanSpace.single i (1 : ℝ))
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
      have hpol := pointwise_ground_state_polarization (twoBlockVec n r b c) hξ hv_ne
        (eucGrad χ ξ) (eucGrad wFnX ξ) (eucGrad vFn ξ) (eucGrad qFnX ξ) hgχ hgq
      have hsumF : ∑ i : Fin n,
          (matMulEuc B (projB B (‖ξ‖⁻¹ • ξ) (eucGrad vFn ξ))) i * eucGrad qFnX ξ i =
          ∑ i : Fin n, termF i ξ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [matMulEuc_projB_gradV_eq_explicitF r h hb hc hs hξ i]
        rfl
      have hB_diag : B = Matrix.diagonal (twoBlockVec n r b c) := rfl
      simp only [integrand, term1, termU, if_neg hξ]
      change ‖projB B (‖ξ‖⁻¹ • ξ) (eucGrad χ ξ)‖ ^ 2 +
          a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2 =
        (vFn ξ) ^ 2 * ‖projB B (‖ξ‖⁻¹ • ξ) (eucGrad wFnX ξ)‖ ^ 2 +
          ((∑ i : Fin n, termF i ξ) +
            a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) * (χ ξ) ^ 2 / ‖ξ‖ ^ 2)
      rw [hB_diag] at hsumF ⊢
      dsimp only at hpol
      rw [hpol, hsumF]
      ring
  have hint_sumF : Integrable (fun ξ : Euc n => ∑ i : Fin n, termF i ξ) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hint_termF i)
  have hint_sumFU : Integrable (fun ξ : Euc n => (∑ i : Fin n, termF i ξ) + termU ξ) volume :=
    hint_sumF.fun_add hint_termU
  have hint_sumDiv : Integrable (fun ξ : Euc n => ∑ i : Fin n, termDiv i ξ) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hint_termDiv i)
  have hint_eq : ∫ ξ, integrand ξ ∂volume =
      (∫ ξ, term1 ξ ∂volume) +
        ∫ ξ, (termU ξ - ∑ i : Fin n, termDiv i ξ) ∂volume := by
    rw [hpt_decomp, integral_add hint_term1 hint_sumFU,
      integral_add hint_sumF hint_termU,
      integral_finsetSum Finset.univ (fun i _ => hint_termF i)]
    have hsum_ibp : ∑ i : Fin n, ∫ ξ, termF i ξ ∂volume =
        -∫ ξ, (∑ i : Fin n, termDiv i ξ) ∂volume := by
      calc ∑ i : Fin n, ∫ ξ, termF i ξ ∂volume
          = ∑ i : Fin n, (-∫ ξ, termDiv i ξ ∂volume) :=
              Finset.sum_congr rfl fun i _ => hibp i
        _ = -(∑ i : Fin n, ∫ ξ, termDiv i ξ ∂volume) :=
              Finset.sum_neg_distrib (fun i : Fin n => ∫ ξ, termDiv i ξ ∂volume)
        _ = -∫ ξ, (∑ i : Fin n, termDiv i ξ) ∂volume := by
              rw [integral_finsetSum Finset.univ (fun i _ => hint_termDiv i)]
    rw [hsum_ibp, integral_sub hint_termU hint_sumDiv]
    ring
  rw [hint_eq]
  refine add_nonneg (integral_nonneg fun ξ => ?_) (integral_nonneg fun ξ => ?_)
  · by_cases hξ : ξ = 0
    · simp [term1, hξ]
    · simp only [term1, if_neg hξ]
      positivity
  · by_cases hξ : ξ = 0
    · have h0 : termU 0 - ∑ i : Fin n, termDiv i 0 = 0 := by
        have hsum0 : ∑ i : Fin n, termDiv i 0 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [termDiv, qFnX, hχ_vanish 0 hχ_zero]
        simp [termU, hsum0]
      simp [hξ, h0]
    · have hres : -(∑ i : Fin n,
            fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ))) / vFn ξ +
          a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) / ‖ξ‖ ^ 2 =
          twoBlockPsi r (n - r) b c m₁ m₂ φ a h s (coordZ r ξ / coordR ξ) / coordR ξ :=
        residual_eq_twoBlockPsi_div_coordR hr m₁ m₂ φ a h hb hc hs hξ
      have hrew : termU ξ - ∑ i : Fin n, termDiv i ξ =
          (-(∑ i : Fin n,
              fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ))) / vFn ξ +
            a * (φ - 2 * matQuad m (‖ξ‖⁻¹ • ξ)) / ‖ξ‖ ^ 2) * (χ ξ) ^ 2 := by
        have hsum_q : ∑ i : Fin n, termDiv i ξ =
            (∑ i : Fin n,
              fderiv ℝ (explicitF r b c h s i) ξ (EuclideanSpace.single i (1 : ℝ))) * qFnX ξ := by
          rw [Finset.sum_mul]
        rw [hsum_q]
        simp only [termU, if_neg hξ, qFnX, div_eq_mul_inv]
        ring
      rw [hrew, hres]
      have hR_pos : 0 < coordR ξ := coordR_pos hξ
      have hZ_nonneg : 0 ≤ coordZ r ξ := coordZ_nonneg r ξ
      have hZ_le : coordZ r ξ ≤ coordR ξ := by
        have := coordY_nonneg r ξ
        have := coordY_add_coordZ r ξ
        linarith
      have ht_mem : coordZ r ξ / coordR ξ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hZ_nonneg hR_pos.le, (div_le_one hR_pos).2 hZ_le⟩
      have hpsi_nonneg := hpsi (coordZ r ξ / coordR ξ) ht_mem
      exact mul_nonneg (div_nonneg hpsi_nonneg hR_pos.le) (sq_nonneg (χ ξ))

/-! ### Section 6: Unified two-block `PointwiseCriticalData` constructor -/

private lemma exists_twoBlockCriticalData
    {n r : ℕ} (hr_le : r ≤ n) (hr_pos : 0 < r) (hk_pos : 0 < n - r)
    {b₀ : ℝ} (h : ℝ) {s M : ℝ}
    (hb₀_pos : 0 < b₀) (hb₀_lt : b₀ < 1 / 2) (hs_pos : 0 < s)
    (hpsi0 :
      let k := n - r
      let a₀ := (k : ℝ) + (1 - b₀) * (r : ℝ)
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < twoBlockPsi r k b₀ 0 b₀ (a₀ / (k : ℝ)) 1 a₀ h s t)
    (hM :
      let k := n - r
      (r : ℝ) * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * (r : ℝ) ^ 2 / (k : ℝ) <
        M * ((r : ℝ) * b₀)) :
    ∃ D : PointwiseCriticalData n,
      (∀ v : Euc n, v ≠ 0 → 0 < matQuad D.B v) ∧
      (∀ v : Euc n, v ≠ 0 → matQuad D.Bζ v < 0) ∧
      D.Nsq < M * D.φ * ((n : ℝ) * D.φ - D.a) := by
  set k : ℕ := n - r
  have hrk : (r : ℝ) + (k : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hr_le
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
  have hk_ne : (k : ℝ) ≠ 0 := hk_rpos.ne'
  set a₀ : ℝ := (k : ℝ) + (1 - b₀) * (r : ℝ)
  set m₂ : ℝ := a₀ / (k : ℝ)
  have ha₀_pos : 0 < a₀ := by
    have : 0 < 1 - b₀ := by linarith
    positivity
  have hm₂_pos : 0 < m₂ := div_pos ha₀_pos hk_rpos
  set aFn : ℝ → ℝ := fun ε => (n : ℝ) - ((r : ℝ) * (b₀ - ε) + (k : ℝ) * ε)
  set NsqFn : ℝ → ℝ := fun ε =>
    ((r : ℝ) * (-ε) ^ 2 + (k : ℝ) * (ε - m₂) ^ 2) -
      ((r : ℝ) * (b₀ - ε) ^ 2 + (k : ℝ) * ε ^ 2) - aFn ε
  set Φ : ℝ → ℝ → ℝ := fun ε t =>
    twoBlockPsi r k (b₀ - ε) ε b₀ m₂ 1 (aFn ε) h s t
  have haFn0 : aFn 0 = a₀ := by
    dsimp only [aFn, a₀]
    rw [← hrk]
    ring
  have hNsq0_eq : NsqFn 0 =
      (r : ℝ) * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * (r : ℝ) ^ 2 / (k : ℝ) := by
    dsimp only [NsqFn, m₂]
    rw [haFn0]
    dsimp only [a₀]
    field_simp
    ring
  have hNsq0_pos : 0 < NsqFn 0 := by
    rw [hNsq0_eq]
    have hquad : 0 < 1 - b₀ - b₀ ^ 2 := by nlinarith
    have h1 : 0 < (r : ℝ) * (1 - b₀ - b₀ ^ 2) := mul_pos hr_rpos hquad
    have h2 : 0 ≤ (1 - b₀) ^ 2 * (r : ℝ) ^ 2 / (k : ℝ) := by positivity
    linarith
  have hδ : 0 < b₀ / 2 := half_pos hb₀_pos
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Icc 0 (b₀ / 2) ×ˢ Set.Icc 0 1) := by
    let S : Set (ℝ × ℝ) := Set.Icc 0 (b₀ / 2) ×ˢ Set.Icc 0 1
    let cOn (v : ℝ) : ContinuousOn (fun _ : ℝ × ℝ => v) S := continuousOn_const
    have hb_cont : ContinuousOn (fun p : ℝ × ℝ => b₀ - p.1) S :=
      (cOn b₀).sub continuous_fst.continuousOn
    have hb_ne : ∀ p ∈ S, b₀ - p.1 ≠ 0 := by
      intro p hp
      have := hp.1.2
      linarith
    have hu_cont : ContinuousOn
        (fun p : ℝ × ℝ => (p.1 * (1 - p.2) + (b₀ - p.1) * p.2) / (b₀ - p.1)) S :=
      ((continuous_fst.continuousOn.mul ((cOn 1).sub continuous_snd.continuousOn)).add
        (hb_cont.mul continuous_snd.continuousOn)).div hb_cont hb_ne
    have hsu_ne : ∀ p ∈ S,
        s + (p.1 * (1 - p.2) + (b₀ - p.1) * p.2) / (b₀ - p.1) ≠ 0 := by
      intro p hp
      have hε0 : 0 ≤ p.1 := hp.1.1
      have hε1 : p.1 ≤ b₀ / 2 := hp.1.2
      have ht0 : 0 ≤ p.2 := hp.2.1
      have ht1 : p.2 ≤ 1 := hp.2.2
      have hb_pos : 0 < b₀ - p.1 := by linarith
      have hnum_nonneg : 0 ≤ p.1 * (1 - p.2) + (b₀ - p.1) * p.2 :=
        add_nonneg (mul_nonneg hε0 (by linarith)) (mul_nonneg hb_pos.le ht0)
      have hu_nonneg : 0 ≤ (p.1 * (1 - p.2) + (b₀ - p.1) * p.2) / (b₀ - p.1) :=
        div_nonneg hnum_nonneg hb_pos.le
      linarith
    have hw_cont := ((cOn s).sub hu_cont).div
      ((cOn s).add hu_cont) hsu_ne
    have hlam_cont := (cOn ((r : ℝ) / 2)).add ((cOn h).mul hw_cont)
    have ha_cont : ContinuousOn (fun p : ℝ × ℝ => aFn p.1) S := by
      dsimp only [aFn]
      exact (cOn (n : ℝ)).sub
        (((cOn (r : ℝ)).mul hb_cont).add
          ((cOn (k : ℝ)).mul continuous_fst.continuousOn))
    have ht : ContinuousOn (fun p : ℝ × ℝ => p.2) S := continuous_snd.continuousOn
    have h1mt := (cOn 1).sub ht
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1) S := continuous_fst.continuousOn
    have hbmc := hb_cont.sub hc
    have hterm1 := (hlam_cont.mul hbmc).mul
      ((((cOn (r : ℝ)).mul hb_cont).mul ht).sub
        (((cOn (k : ℝ)).mul hc).mul h1mt))
    have hterm2 := ((((((cOn 4).mul hlam_cont).add (hlam_cont.pow 2)).sub
      ((cOn h).mul ((cOn 1).sub (hw_cont.pow 2)))).mul
      (hbmc.pow 2)).mul h1mt).mul ht
    have hterm3 := ha_cont.mul
      ((cOn 1).sub
        ((cOn 2).mul
          (((cOn b₀).mul h1mt).add ((cOn m₂).mul ht))))
    exact (hterm1.sub hterm2).add hterm3
  have hΦ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Φ 0 t := by
    intro t ht
    dsimp only [Φ]
    rw [sub_zero, haFn0]
    exact hpsi0 t ht
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hε₀_Φ⟩ :=
    exists_pos_eps_of_continuousOn_Icc hδ hΦ_cont hΦ0
  let cR (v : ℝ) : Continuous (fun _ : ℝ => v) := continuous_const
  have ha_cont : Continuous aFn := by
    dsimp only [aFn]
    exact (cR (n : ℝ)).sub
      (((cR (r : ℝ)).mul ((cR b₀).sub continuous_id)).add
        ((cR (k : ℝ)).mul continuous_id))
  have hNsq_cont : Continuous NsqFn := by
    dsimp only [NsqFn]
    exact ((((cR (r : ℝ)).mul (continuous_id.neg.pow 2)).add
      ((cR (k : ℝ)).mul ((continuous_id.sub (cR m₂)).pow 2))).sub
      (((cR (r : ℝ)).mul (((cR b₀).sub continuous_id).pow 2)).add
        ((cR (k : ℝ)).mul (continuous_id.pow 2)))).sub ha_cont
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    exists_pos_eps_of_continuousAt_zero ha_cont.continuousAt (haFn0.symm ▸ ha₀_pos)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    exists_pos_eps_of_continuousAt_zero hNsq_cont.continuousAt hNsq0_pos
  set gapFn : ℝ → ℝ := fun ε => M * ((n : ℝ) - aFn ε) - NsqFn ε
  have hgap_cont : Continuous gapFn :=
    ((cR M).mul ((cR (n : ℝ)).sub ha_cont)).sub hNsq_cont
  have hgap0 : 0 < gapFn 0 := by
    dsimp only [gapFn]
    rw [haFn0, hNsq0_eq]
    have hna : (n : ℝ) - a₀ = (r : ℝ) * b₀ := by
      dsimp only [a₀]
      rw [← hrk]
      ring
    rw [hna]
    exact sub_pos.2 hM
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ :=
    exists_pos_eps_of_continuousAt_zero hgap_cont.continuousAt hgap0
  set ε : ℝ := min (min ε₀ (m₂ / 2)) (min ε₁ (min ε₂ ε₃))
  have hε_pos : 0 < ε :=
    lt_min (lt_min hε₀_pos (half_pos hm₂_pos)) (lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos))
  have hε_le₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_lt_m₂ : ε < m₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hm₂_pos)
  have hε_le₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le₂ : ε ≤ ε₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_le₃ : ε ≤ ε₃ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hb_pos : 0 < b₀ - ε := by
    have : ε ≤ b₀ / 2 := hε_le₀.trans hε₀_le
    linarith
  have ha_pos : 0 < aFn ε := hε₁ ε hε_pos.le hε_le₁
  have hNsq_pos : 0 < NsqFn ε := hε₂ ε hε_pos.le hε_le₂
  have hgap_pos : 0 < gapFn ε := hε₃ ε hε_pos.le hε_le₃
  set B := twoBlockDiag n r (b₀ - ε) ε
  set Bζ := twoBlockDiag n r ((b₀ - ε) - b₀) (ε - m₂)
  have htrB : Matrix.trace B = (n : ℝ) * 1 - aFn ε := by
    rw [trace_twoBlockDiag hr_le]
    dsimp only [aFn, k]
    ring
  have htrBζ : Matrix.trace Bζ = -aFn ε := by
    rw [trace_twoBlockDiag hr_le]
    change (r : ℝ) * (b₀ - ε - b₀) + (k : ℝ) * (ε - a₀ / (k : ℝ)) = -aFn ε
    dsimp only [aFn, a₀]
    have hkm : (k : ℝ) * (ε - ((k : ℝ) + (1 - b₀) * (r : ℝ)) / (k : ℝ)) =
        (k : ℝ) * ε - ((k : ℝ) + (1 - b₀) * (r : ℝ)) := by
      field_simp
    rw [hkm, ← hrk]
    ring
  have hnormal : matFrobNormSq Bζ - matFrobNormSq B = aFn ε * 1 + NsqFn ε := by
    rw [matFrobNormSq_twoBlockDiag hr_le, matFrobNormSq_twoBlockDiag hr_le]
    change ((r : ℝ) * (b₀ - ε - b₀) ^ 2 + (k : ℝ) * (ε - m₂) ^ 2) -
        ((r : ℝ) * (b₀ - ε) ^ 2 + (k : ℝ) * ε ^ 2) =
      aFn ε * 1 + NsqFn ε
    dsimp only [NsqFn]
    ring
  have hfourier : SatisfiesPointwiseFourier 1 (aFn ε) B Bζ :=
    satisfiesPointwiseFourier_twoBlock hr_le b₀ m₂ 1 (aFn ε) h hb_pos hε_pos hs_pos
      (fun t ht => (hε₀_Φ ε hε_pos.le hε_le₀ t ht).le)
  refine ⟨{
    φ := 1
    a := aFn ε
    Nsq := NsqFn ε
    B := B
    Bζ := Bζ
    hφ := one_pos
    ha := ha_pos
    hNsq := hNsq_pos.le
    hB_symm := isSymm_twoBlockDiag n r (b₀ - ε) ε
    hBζ_symm := isSymm_twoBlockDiag n r (b₀ - ε - b₀) (ε - m₂)
    htrB := htrB
    htrBζ := htrBζ
    hnormal := hnormal
    hfourier := hfourier
  }, ?_, ?_, ?_⟩
  · intro v hv
    exact matQuad_twoBlockDiag_pos hb_pos hε_pos hv
  · intro v hv
    have hd1 : (b₀ - ε) - b₀ < 0 := by linarith
    have hd2 : ε - m₂ < 0 := by linarith
    exact matQuad_twoBlockDiag_neg hd1 hd2 hv
  · dsimp only [gapFn] at hgap_pos
    simp only [mul_one]
    exact sub_pos.1 hgap_pos

/-! ### Section 7: Algebraic positivity for Part 1 (`n ≥ 74`) and Part 2 (`1/2` optimality) -/

private lemma part1_psi_zero_pos {r : ℕ} (hr : 53 ≤ r) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let a₀ : ℝ := 21 + (51 / 100 : ℝ) * (r : ℝ)
    0 < twoBlockPsi r 21 (49 / 100) 0 (49 / 100) (a₀ / 21) 1 a₀ (21 / 2) (1 / 14) u := by
  dsimp only
  have hu0 : 0 ≤ u := hu.1
  set d : ℝ := (r : ℝ) - 53
  have hd0 : 0 ≤ d := by
    have hr_cast : (53 : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hr
    dsimp only [d]
    linarith
  have hr_eq : (r : ℝ) = 53 + d := by dsimp only [d]; ring
  have hden_pos : 0 < (1 / 14 : ℝ) + u := by linarith
  have hden_ne : (1 / 14 : ℝ) + u ≠ 0 := hden_pos.ne'
  have hsos : ((1 / 14 : ℝ) + u) ^ 2 *
      twoBlockPsi r 21 (49 / 100) 0 (49 / 100)
        ((21 + (51 / 100 : ℝ) * (r : ℝ)) / 21) 1
        (21 + (51 / 100 : ℝ) * (r : ℝ)) (21 / 2) (1 / 14) u =
      75 * (u ^ 2 - (151 / 1000 : ℝ) * u + 3 / 500) ^ 2 +
        (1 / 2 : ℝ) * (u - 8 / 125) ^ 2 +
        (3749 / 24500000 + (841 / 3430000 : ℝ) * u + (81 / 490000 : ℝ) * u ^ 2 +
          (29 / 2800 : ℝ) * u ^ 3 + (229 / 125 : ℝ) * u ^ 4) +
        d * (51 / 980000 + (280291 / 27440000 : ℝ) * u + (118849 / 392000 : ℝ) * u ^ 2 +
          (94291 / 35000 : ℝ) * u ^ 3 + (21609 / 5000 : ℝ) * u ^ 4) +
        d ^ 2 * ((9871 / 54880000 : ℝ) * u + (8377 / 1568000 : ℝ) * u ^ 2 +
          (767 / 17500 : ℝ) * u ^ 3 + (2401 / 40000 : ℝ) * u ^ 4) := by
    unfold twoBlockPsi
    dsimp only
    have hu_simp : (0 * (1 - u) + 49 / 100 * u) / (49 / 100 : ℝ) = u := by ring
    rw [hu_simp, hr_eq]
    set S : ℝ := (1 / 14 : ℝ) + u
    set w : ℝ := ((1 / 14 : ℝ) - u) / S
    have hw : w * S = (1 / 14 : ℝ) - u := div_mul_cancel₀ _ hden_ne
    calc _
        = S * (((53 + d) / 2) * S + (21 / 2) * (w * S)) * (49 / 100) *
              ((53 + d) * (49 / 100) * u) -
            (4 * S * (((53 + d) / 2) * S + (21 / 2) * (w * S)) +
              (((53 + d) / 2) * S + (21 / 2) * (w * S)) ^ 2 -
              (21 / 2) * (S ^ 2 - (w * S) ^ 2)) * (49 / 100) ^ 2 * (1 - u) * u +
            S ^ 2 * (21 + (51 / 100 : ℝ) * (53 + d)) *
              (1 - 2 * (49 / 100 * (1 - u) +
                ((21 + (51 / 100 : ℝ) * (53 + d)) / 21) * u)) := by ring
      _ = _ := by
          rw [hw]
          dsimp only [S]
          ring
  have hrhs_pos : 0 < ((1 / 14 : ℝ) + u) ^ 2 *
      twoBlockPsi r 21 (49 / 100) 0 (49 / 100)
        ((21 + (51 / 100 : ℝ) * (r : ℝ)) / 21) 1
        (21 + (51 / 100 : ℝ) * (r : ℝ)) (21 / 2) (1 / 14) u := by
    rw [hsos]
    positivity
  have hsq_pos : 0 < ((1 / 14 : ℝ) + u) ^ 2 := sq_pos_of_pos hden_pos
  exact pos_of_mul_pos_right hrhs_pos hsq_pos.le

private lemma part2_psi_zero_pos {l : ℕ} (hl : 30 ≤ l) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let r : ℕ := l ^ 2
    let k : ℕ := l ^ 3
    let b₀ : ℝ := 1 / 2 - 1 / (l : ℝ)
    let a₀ : ℝ := (k : ℝ) + (1 - b₀) * (r : ℝ)
    0 < twoBlockPsi r k b₀ 0 b₀ (a₀ / (k : ℝ)) 1 a₀ 0 1 t := by
  dsimp only
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  set d : ℝ := (l : ℝ) - 30
  have hd0 : 0 ≤ d := by
    have hl_cast : (30 : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hl
    dsimp only [d]
    linarith
  have hl_eq : (l : ℝ) = 30 + d := by dsimp only [d]; ring
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
  set b₀ : ℝ := 1 / 2 - 1 / (l : ℝ)
  have hb₀_pos : 0 < b₀ := by
    dsimp only [b₀]
    rw [hl_eq]
    have : 0 < (30 : ℝ) + d := by linarith
    have : 1 / ((30 : ℝ) + d) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hb₀_ne : b₀ ≠ 0 := hb₀_pos.ne'
  set rR : ℝ := ((l ^ 2 : ℕ) : ℝ)
  set kR : ℝ := ((l ^ 3 : ℕ) : ℝ)
  have hrR : rR = (l : ℝ) ^ 2 := by simp [rR]
  have hkR : kR = (l : ℝ) ^ 3 := by simp [kR]
  have hkR_ne : kR ≠ 0 := by rw [hkR]; exact pow_ne_zero 3 hl_ne
  set a₀ : ℝ := kR + (1 - b₀) * rR
  have ha₀_pos : 0 < a₀ := by
    have : 0 < 1 - b₀ := by
      dsimp only [b₀]
      have : 0 < 1 / (l : ℝ) := one_div_pos.2 hl_pos
      linarith
    have : 0 < rR := by rw [hrR]; positivity
    have : 0 < kR := by rw [hkR]; positivity
    positivity
  set brack0 : ℝ := b₀ ^ 2 * (rR / 2) * (rR / 2 - 4) - a₀ * (2 * a₀ / kR - 1)
  have hpsi_decomp : twoBlockPsi (l ^ 2) (l ^ 3) b₀ 0 b₀ (a₀ / kR) 1 a₀ 0 1 t =
      a₀ * (2 / (l : ℝ)) * (1 - t) + t * brack0 +
        t ^ 2 * (b₀ ^ 2 * (rR / 2) * (4 + rR / 2)) := by
    unfold twoBlockPsi
    dsimp only [brack0, b₀]
    change ((rR / 2 + 0 * ((1 - (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) /
            (1 / 2 - 1 / (l : ℝ))) /
          (1 + (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) / (1 / 2 - 1 / (l : ℝ))))) *
        ((1 / 2 - 1 / (l : ℝ)) - 0) *
        (rR * (1 / 2 - 1 / (l : ℝ)) * t - kR * 0 * (1 - t)) -
      (4 * (rR / 2 + 0 * ((1 - (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) /
              (1 / 2 - 1 / (l : ℝ))) /
            (1 + (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) / (1 / 2 - 1 / (l : ℝ))))) +
        (rR / 2 + 0 * ((1 - (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) /
              (1 / 2 - 1 / (l : ℝ))) /
            (1 + (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) / (1 / 2 - 1 / (l : ℝ))))) ^ 2 -
        0 * (1 - ((1 - (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) / (1 / 2 - 1 / (l : ℝ))) /
          (1 + (0 * (1 - t) + (1 / 2 - 1 / (l : ℝ)) * t) / (1 / 2 - 1 / (l : ℝ)))) ^ 2)) *
        ((1 / 2 - 1 / (l : ℝ)) - 0) ^ 2 * (1 - t) * t +
      a₀ * (1 - 2 * ((1 / 2 - 1 / (l : ℝ)) * (1 - t) + a₀ / kR * t))) = _
    simp only [zero_mul, add_zero, sub_zero]
    field_simp
    ring
  have hbrack_id : (l : ℝ) ^ 3 * brack0 =
      d ^ 7 / 16 + (95 / 8 : ℝ) * d ^ 6 + (1909 / 2 : ℝ) * d ^ 5 +
        (83847 / 2 : ℝ) * d ^ 4 + 1080941 * d ^ 3 + 16225288 * d ^ 2 +
        129427080 * d + 411775200 := by
    dsimp only [brack0, a₀, b₀]
    rw [hrR, hkR, hl_eq]
    have h30d : (30 : ℝ) + d ≠ 0 := by linarith
    field_simp
    ring
  have hbrack_pos : 0 < brack0 := by
    have hl3_pos : 0 < (l : ℝ) ^ 3 := pow_pos hl_pos 3
    have hprod_pos : 0 < (l : ℝ) ^ 3 * brack0 := by
      rw [hbrack_id]
      positivity
    exact pos_of_mul_pos_right hprod_pos hl3_pos.le
  rw [hpsi_decomp]
  have hterm3_nonneg : 0 ≤ t ^ 2 * (b₀ ^ 2 * (rR / 2) * (4 + rR / 2)) := by
    have : 0 ≤ rR := by rw [hrR]; positivity
    positivity
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [sub_zero, mul_one, zero_mul, sq, add_zero]
    exact mul_pos ha₀_pos (div_pos zero_lt_two hl_pos)
  · have h1 : 0 ≤ a₀ * (2 / (l : ℝ)) * (1 - t) :=
      mul_nonneg (mul_nonneg ha₀_pos.le (by positivity)) (by linarith)
    have h2 : 0 < t * brack0 := mul_pos ht_pos hbrack_pos
    linarith

private lemma part2_nsq_zero_bound {l : ℕ} (hl : 30 ≤ l) {ε : ℝ}
    (hε : 0 < ε) (hl_gt : 10 / ε < (l : ℝ)) :
    let r : ℕ := l ^ 2
    let k : ℕ := l ^ 3
    let b₀ : ℝ := 1 / 2 - 1 / (l : ℝ)
    (r : ℝ) * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * (r : ℝ) ^ 2 / (k : ℝ) <
      (1 / 2 + ε) * ((r : ℝ) * b₀) := by
  dsimp only
  set d : ℝ := (l : ℝ) - 30
  have hd0 : 0 ≤ d := by
    have hl_cast : (30 : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hl
    dsimp only [d]
    linarith
  have hl_eq : (l : ℝ) = 30 + d := by dsimp only [d]; ring
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  set b₀ : ℝ := 1 / 2 - 1 / (l : ℝ)
  have hb₀_pos : 0 < b₀ := by
    dsimp only [b₀]
    rw [hl_eq]
    have : 1 / ((30 : ℝ) + d) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  set rR : ℝ := ((l ^ 2 : ℕ) : ℝ)
  set kR : ℝ := ((l ^ 3 : ℕ) : ℝ)
  have hrR : rR = (l : ℝ) ^ 2 := by simp [rR]
  have hkR : kR = (l : ℝ) ^ 3 := by simp [kR]
  have hid : (l : ℝ) *
      ((1 / 2 + 10 / (l : ℝ)) * (rR * b₀) -
        (rR * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * rR ^ 2 / kR)) =
      (9 / 4 : ℝ) * d ^ 2 + 125 * d + 1724 := by
    dsimp only [b₀]
    rw [hrR, hkR, hl_eq]
    have h30d : (30 : ℝ) + d ≠ 0 := by linarith
    field_simp
    ring
  have hlt1 : rR * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * rR ^ 2 / kR <
      (1 / 2 + 10 / (l : ℝ)) * (rR * b₀) := by
    have hprod_pos : 0 < (l : ℝ) *
        ((1 / 2 + 10 / (l : ℝ)) * (rR * b₀) -
          (rR * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * rR ^ 2 / kR)) := by
      rw [hid]
      positivity
    exact sub_pos.1 (pos_of_mul_pos_right hprod_pos hl_pos.le)
  have h10_lt : 10 / (l : ℝ) < ε := by
    rw [div_lt_iff₀' hl_pos]
    exact (div_lt_iff₀ hε).1 hl_gt
  have hrb_pos : 0 < rR * b₀ := by
    rw [hrR]
    exact mul_pos (sq_pos_of_pos hl_pos) hb₀_pos
  exact hlt1.trans (mul_lt_mul_of_pos_right (by linarith) hrb_pos)

/-! ### Section 8: Proof of `thm_7_1_pointwise_optimality` -/

theorem thm_7_1_pointwise_optimality :
    (∀ n : ℕ, 74 ≤ n → ∃ D : PointwiseCriticalData n,
      (∀ v : Euc n, v ≠ 0 → 0 < matQuad D.B v) ∧
      (∀ v : Euc n, v ≠ 0 → matQuad D.Bζ v < 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (D : PointwiseCriticalData n),
      2 ≤ n ∧
      (∀ v : Euc n, 0 ≤ matQuad D.B v) ∧
      (∀ v : Euc n, matQuad D.Bζ v ≤ 0) ∧
      D.Nsq < (1 / 2 + ε) * D.φ * ((n : ℝ) * D.φ - D.a)) := by
  constructor
  · intro n hn
    set r : ℕ := n - 21
    have hr_le : r ≤ n := Nat.sub_le n 21
    have hr53 : 53 ≤ r := by omega
    have hr_pos : 0 < r := by omega
    have hk_eq : n - r = 21 := by omega
    have hk_pos : 0 < n - r := by omega
    set b₀ : ℝ := 49 / 100
    set Nsq₀ : ℝ :=
      (r : ℝ) * (1 - b₀ - b₀ ^ 2) + (1 - b₀) ^ 2 * (r : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)
    set M : ℝ := Nsq₀ / ((r : ℝ) * b₀) + 1
    have hrb_pos : 0 < (r : ℝ) * b₀ := by
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
      dsimp only [b₀]
      positivity
    have hM : Nsq₀ < M * ((r : ℝ) * b₀) := by
      dsimp only [M]
      rw [add_mul, div_mul_cancel₀ _ hrb_pos.ne', one_mul]
      exact lt_add_of_pos_right Nsq₀ hrb_pos
    obtain ⟨D, hB, hBζ, _⟩ :=
      exists_twoBlockCriticalData (M := M) hr_le hr_pos hk_pos (21 / 2)
        (by norm_num [b₀] : (0 : ℝ) < b₀)
        (by norm_num [b₀] : b₀ < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 14)
        (fun t ht => by
          rw [hk_eq]
          have hb1 : 1 - b₀ = 51 / 100 := by norm_num [b₀]
          rw [hb1]
          simpa [b₀] using part1_psi_zero_pos hr53 ht)
        (by
          dsimp only
          exact hM)
    exact ⟨D, hB, hBζ⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (10 / ε)
    set l : ℕ := max 30 m
    have hl30 : 30 ≤ l := le_max_left 30 m
    have hl_gt : 10 / ε < (l : ℝ) :=
      lt_of_lt_of_le hm (Nat.cast_le.2 (le_max_right 30 m))
    set r : ℕ := l ^ 2
    set k : ℕ := l ^ 3
    set n : ℕ := r + k
    have hn2 : 2 ≤ n := by
      have : 30 ^ 2 ≤ r := Nat.pow_le_pow_left hl30 2
      omega
    have hr_le : r ≤ n := Nat.le_add_right r k
    have hr_pos : 0 < r := by
      have : 0 < l := by omega
      exact Nat.pow_pos this
    have hk_eq : n - r = k := Nat.add_sub_cancel_left r k
    have hk_pos : 0 < n - r := by
      rw [hk_eq]
      have : 0 < l := by omega
      exact Nat.pow_pos this
    set b₀ : ℝ := 1 / 2 - 1 / (l : ℝ)
    have hl_rpos : (0 : ℝ) < (l : ℝ) := by
      have : (30 : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hl30
      linarith
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀]
      have hl30' : (30 : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hl30
      have : 1 / (l : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hl_rpos (by norm_num)]
        linarith
      linarith
    have hb₀_lt : b₀ < 1 / 2 := by
      dsimp only [b₀]
      have : 0 < 1 / (l : ℝ) := one_div_pos.2 hl_rpos
      linarith
    obtain ⟨D, hB, hBζ, hNsq_lt⟩ :=
      exists_twoBlockCriticalData (M := 1 / 2 + ε) hr_le hr_pos hk_pos 0
        hb₀_pos hb₀_lt one_pos
        (fun t ht => by
          rw [hk_eq]
          exact part2_psi_zero_pos hl30 ht)
        (by
          dsimp only
          rw [hk_eq]
          exact part2_nsq_zero_bound hl30 hε hl_gt)
    refine ⟨n, D, hn2, ?_, ?_, hNsq_lt⟩
    · intro v
      by_cases hv : v = 0
      · subst hv
        unfold matQuad
        simp
      · exact (hB v hv).le
    · intro v
      by_cases hv : v = 0
      · subst hv
        unfold matQuad
        simp
      · exact (hBζ v hv).le

end MSS251.Opt74

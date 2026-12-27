/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Proofs.ConicalFCP

@[expose] public section

/-!
# MSS251.Witness.ConicalFCPWitness

Concrete kernel-checked geometric witnesses for the compared theorems:
- `thm_3_6_gaussian_slice` (Theorem 3.6, `n = 1, d = 6, σ = 1`),
- `volume_second_diff_le_codim4` (eq. `gc:eq:profiles`, `n = 1, d = 5`),
- `fcp_codim_le4` (codim `≤ 4` FCP, `n = 1, d = 5, M = 2`),
- `cor_3_7_conical_fcp` (Corollary 3.7, `n = 1, d = 6, M = 2`),
- `cor_3_7_conical_cover_countable` (countable overlapping origin-centered conical cover, `n = 1, d = 6`),
- `rem_3_8a_low_rank_wall_span_fcp` (Remark 3.8(a), `n = 1, d = 6, dim U = 1 ≤ 4`).

Uses the concrete 2-cell half-space conical partition `K₀ = {z | 0 ≤ z 1}`, `K₁ = {z | z 1 ≤ 0}`
of `B^d` (`d = 5, 6`) with `1`-plane `P = span {e_0}` and wall-normal subspace `U = span {e_1}`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set MSS251.GaussianSlice MSS251.InverseProfiles MSS251.ConicalFCP

namespace MSS251.WitnessConical

/-- Two complementary closed half-space cones in `ℝ^d` (`d ≥ 2`) split along coordinate `1`. -/
def halfCone {d : ℕ} (hd : 2 ≤ d) : Fin 2 → Set (Euc d)
  | ⟨0, _⟩ => {z : Euc d | 0 ≤ z ⟨1, by omega⟩}
  | ⟨1, _⟩ => {z : Euc d | z ⟨1, by omega⟩ ≤ 0}

/-- Standard coordinate `1`-plane `span {e_0}` in `ℝ^d` (`d ≥ 2`). -/
noncomputable def lineE0 {d : ℕ} (hd : 2 ≤ d) : Submodule ℝ (Euc d) :=
  Submodule.span ℝ {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)}

/-- Standard wall-normal `1`-plane `span {e_1}` in `ℝ^d` (`d ≥ 2`). -/
noncomputable def lineE1 {d : ℕ} (hd : 2 ≤ d) : Submodule ℝ (Euc d) :=
  Submodule.span ℝ {EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ)}

lemma halfCone_isClosed {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) : IsClosed (halfCone hd i) := by
  fin_cases i
  · exact isClosed_le continuous_const ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous)
  · exact isClosed_le ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous) continuous_const

lemma halfCone_convex {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) : Convex ℝ (halfCone hd i) := by
  fin_cases i
  · intro x hx y hy a b ha hb _
    change 0 ≤ a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · intro x hx y hy a b ha hb _
    change a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩ ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

lemma halfCone_isCone {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) :
    ∀ c : ℝ, 0 ≤ c → ∀ z : Euc d, z ∈ halfCone hd i → c • z ∈ halfCone hd i := by
  intro c hc z hz
  fin_cases i
  · change 0 ≤ c * z ⟨1, by omega⟩
    exact mul_nonneg hc hz
  · change c * z ⟨1, by omega⟩ ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hc hz

lemma halfCone_partition {d : ℕ} (hd : 2 ≤ d) :
    IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1)
      (fun i => halfCone hd i ∩ Metric.closedBall (0 : Euc d) 1) := by
  refine ⟨fun i => ⟨(halfCone_isClosed hd i).inter Metric.isClosed_closedBall,
    (halfCone_convex hd i).inter (convex_closedBall _ _), inter_subset_right⟩, ?_, fun i j hne => ?_⟩
  · ext z
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, _, hz⟩; exact hz
    · intro hz
      rcases le_total 0 (z ⟨1, by omega⟩) with h | h
      · exact ⟨⟨0, by omega⟩, h, hz⟩
      · exact ⟨⟨1, by omega⟩, h, hz⟩
  · let H : Submodule ℝ (Euc d) := LinearMap.ker (EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).toLinearMap
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ) ∈ H :=
        htop ▸ Submodule.mem_top
      change (EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ)) ⟨1, by omega⟩ = 0 at hmem
      simp at hmem
    have hsub : (halfCone hd i ∩ Metric.closedBall (0 : Euc d) 1) ∩
        (halfCone hd j ∩ Metric.closedBall (0 : Euc d) 1) ⊆ (H : Set (Euc d)) := by
      intro z ⟨⟨hi, _⟩, ⟨hj, _⟩⟩
      change z ⟨1, by omega⟩ = 0
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact le_antisymm hj hi
      · exact le_antisymm hi hj
      · exact absurd rfl hne
    exact measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne)

lemma finrank_lineE0 {d : ℕ} (hd : 2 ≤ d) : Module.finrank ℝ (lineE0 hd) = 1 := by
  apply finrank_span_singleton
  intro h0
  have := congrArg (fun v : Euc d => v ⟨0, by omega⟩) h0
  simp at this

lemma finrank_lineE1 {d : ℕ} (hd : 2 ≤ d) : Module.finrank ℝ (lineE1 hd) = 1 := by
  apply finrank_span_singleton
  intro h0
  have := congrArg (fun v : Euc d => v ⟨1, by omega⟩) h0
  simp at this

lemma halfCone_cylindrical_E1 {d : ℕ} (hd : 2 ≤ d) :
    ∀ i : Fin 2, ∀ z ∈ Metric.closedBall (0 : Euc d) 1, ∀ y ∈ (lineE1 hd)ᗮ,
      z + y ∈ Metric.closedBall (0 : Euc d) 1 →
      (z ∈ halfCone hd i ∩ Metric.closedBall (0 : Euc d) 1 ↔
        z + y ∈ halfCone hd i ∩ Metric.closedBall (0 : Euc d) 1) := by
  intro i z hz y hy hzy
  have hy1 : y ⟨1, by omega⟩ = 0 := by
    have hmem : EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ) ∈ lineE1 hd :=
      Submodule.subset_span (Set.mem_singleton _)
    have h0 : inner ℝ (EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ)) y = 0 :=
      (Submodule.mem_orthogonal (lineE1 hd) _).mp hy _ hmem
    simpa [EuclideanSpace.inner_single_left] using h0
  simp only [mem_inter_iff, hz, hzy, and_true]
  fin_cases i
  · change 0 ≤ z ⟨1, by omega⟩ ↔ 0 ≤ (z + y) ⟨1, by omega⟩
    have : (z + y) ⟨1, by omega⟩ = z ⟨1, by omega⟩ := by
      change z ⟨1, by omega⟩ + y ⟨1, by omega⟩ = z ⟨1, by omega⟩; rw [hy1, add_zero]
    rw [this]
  · change z ⟨1, by omega⟩ ≤ 0 ↔ (z + y) ⟨1, by omega⟩ ≤ 0
    have : (z + y) ⟨1, by omega⟩ = z ⟨1, by omega⟩ := by
      change z ⟨1, by omega⟩ + y ⟨1, by omega⟩ = z ⟨1, by omega⟩; rw [hy1, add_zero]
    rw [this]

/-- Concrete witness for Theorem 3.6 (`ip:thm:gaussian-slice`) at `n = 1, d = 6, σ = 1`. -/
theorem witness_thm_3_6 :
    ∃ W : Submodule ℝ (Euc 6), W ≤ (lineE0 (by omega : 2 ≤ 6))ᗮ ∧ Module.finrank ℝ W = 1 ∧
      ∀ (e : Euc 5 ≃ₗᵢ[ℝ] Wᗮ),
        centeredGaussian 6 1 (halfCone (by omega : 2 ≤ 6) 0) ≤
          centeredGaussian 5 1 {x : Euc 5 | (e x : Euc 6) ∈ halfCone (by omega : 2 ≤ 6) 0} :=
  thm_3_6_gaussian_slice (d := 6) (n := 1) le_rfl (by omega)
    (halfCone_isClosed (by omega) 0) (halfCone_convex (by omega) 0)
    (finrank_lineE0 (by omega)) zero_lt_one

/-- Concrete witness for `volume_second_diff_le_codim4` at `n = 1, d = 5, t = 1/2, h = 1/4`. -/
theorem witness_volume_second_diff :
    (volume ((halfCone (by omega : 2 ≤ 5) 0 ∩ Metric.closedBall (0 : Euc 5) 1) ∩
        Metric.closedBall (0 : Euc 5) (Real.sqrt ((1 : ℝ) / 2 + 1 / 4)))).toReal -
    2 * (volume ((halfCone (by omega : 2 ≤ 5) 0 ∩ Metric.closedBall (0 : Euc 5) 1) ∩
        Metric.closedBall (0 : Euc 5) (Real.sqrt ((1 : ℝ) / 2)))).toReal +
    (volume ((halfCone (by omega : 2 ≤ 5) 0 ∩ Metric.closedBall (0 : Euc 5) 1) ∩
        Metric.closedBall (0 : Euc 5) (Real.sqrt ((1 : ℝ) / 2 - 1 / 4)))).toReal ≤
      Real.pi ^ 2 * maxParallelSection 1 (lineE0 (by omega : 2 ≤ 5))
        (halfCone (by omega : 2 ≤ 5) 0 ∩ Metric.closedBall (0 : Euc 5) 1) * ((1 : ℝ) / 4) ^ 2 :=
  volume_second_diff_le_codim4 (n := 1) le_rfl
    ((halfCone_isClosed (by omega) 0).inter Metric.isClosed_closedBall)
    ((halfCone_convex (by omega) 0).inter (convex_closedBall _ _))
    inter_subset_right (finrank_lineE0 (by omega)) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness for `fcp_codim_le4` at `n = 1, d = 5, M = 2`. -/
theorem witness_fcp_codim_le4 :
    omega 1 ≤ ∑ i : Fin 2, maxParallelSection 1 (lineE0 (by omega : 2 ≤ 5))
      (halfCone (by omega : 2 ≤ 5) i ∩ Metric.closedBall (0 : Euc 5) 1) :=
  fcp_codim_le4 (n := 1) (d := 5) (M := 2) le_rfl (by omega) (by omega)
    (halfCone_partition (by omega)) (fun _ => lineE0 (by omega))
    (fun _ => finrank_lineE0 (by omega))

/-- Concrete witness for Corollary 3.7 (`cor_3_7_conical_fcp`) at `n = 1, d = 6, M = 2`. -/
theorem witness_cor_3_7 :
    omega 1 ≤ ∑ i : Fin 2, maxParallelSection 1 (lineE0 (by omega : 2 ≤ 6))
      (halfCone (by omega : 2 ≤ 6) i ∩ Metric.closedBall (0 : Euc 6) 1) :=
  cor_3_7_conical_fcp (n := 1) (d := 6) (M := 2) le_rfl (by omega)
    (halfCone_isClosed (by omega)) (halfCone_convex (by omega)) (halfCone_isCone (by omega))
    (halfCone_partition (by omega)) (fun _ => lineE0 (by omega))
    (fun _ => finrank_lineE0 (by omega))

/-- Concrete witness for `cor_3_7_conical_cover_countable` at `n = 1, d = 6`. -/
theorem witness_cor_3_7_countable :
    ENNReal.ofReal (omega 1) ≤
      ∑' i : ℕ, ENNReal.ofReal (maxParallelSection 1 (lineE0 (by omega : 2 ≤ 6))
        ((if i = 0 then halfCone (by omega : 2 ≤ 6) 0 else halfCone (by omega : 2 ≤ 6) 1) ∩
          Metric.closedBall (0 : Euc 6) 1)) :=
  cor_3_7_conical_cover_countable (n := 1) (d := 6) le_rfl (by omega)
    (fun i => by split_ifs <;> exact halfCone_isClosed (by omega) _)
    (fun i => by split_ifs <;> exact halfCone_convex (by omega) _)
    (fun i => by split_ifs <;> exact halfCone_isCone (by omega) _)
    (fun z _ => by
      rcases le_total 0 (z ⟨1, by omega⟩) with h | h
      · exact mem_iUnion.mpr ⟨0, by change 0 ≤ z ⟨1, by omega⟩; exact h⟩
      · exact mem_iUnion.mpr ⟨1, by change z ⟨1, by omega⟩ ≤ 0; exact h⟩)
    (fun _ => lineE0 (by omega)) (fun _ => finrank_lineE0 (by omega))

/-- Concrete witness for Remark 3.8(a) (`rem_3_8a_low_rank_wall_span_fcp`) at `n = 1, d = 6`. -/
theorem witness_rem_3_8a :
    omega 1 ≤ ∑ i : Fin 2, maxParallelSection 1 (lineE0 (by omega : 2 ≤ 6))
      (halfCone (by omega : 2 ≤ 6) i ∩ Metric.closedBall (0 : Euc 6) 1) :=
  rem_3_8a_low_rank_wall_span_fcp (n := 1) (d := 6) (M := 2) le_rfl (by omega)
    (halfCone_partition (by omega)) (lineE1 (by omega))
    (by rw [finrank_lineE1 (by omega)]; omega)
    (halfCone_cylindrical_E1 (by omega))
    (fun _ => lineE0 (by omega)) (fun _ => finrank_lineE0 (by omega))

end MSS251.WitnessConical

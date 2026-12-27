-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Paper.Statements
public import MSS251.Witness.ConicalFCPWitness

@[expose] public section

/-!
# MSS251.Witness.CuttingRankWitness

Concrete kernel-checked geometric witnesses for the two new Stage-3 compared theorems:
- `witness_thm_9_1` (`MSS251.thm_9_1_cutting_rank_fcp`, `n = 1, d = 6, M = 2`, 2-cell half-space
  partition of `B^6` with cutting rank `1 ≤ 5`),
- `witness_thm_8_7` (`MSS251.thm_8_7_hinge_realization`, `n = 2, d = 6`, single-cut binary tree
  splitting `B^6` along `e₂`, with `2`-plane `P = span {e₀, e₁}` and 1-bag tree decomposition
  realizing both the unit-normal embedding in `ℝ⁶` and the unconditional area lower bound `ω₂`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set MSS251.WitnessConical

namespace MSS251.WitnessCuttingRank

/-- Concrete witness for Theorem 9.1 (`thm_9_1_cutting_rank_fcp`) at `n = 1, d = 6, M = 2`. -/
theorem witness_thm_9_1 :
    omega 1 ≤ ∑ i : Fin 2, maxParallelSection 1 (lineE0 (by omega : 2 ≤ 6))
      (halfCone (by omega : 2 ≤ 6) i ∩ Metric.closedBall (0 : Euc 6) 1) := by
  refine MSS251.thm_9_1_cutting_rank_fcp (n := 1) (d := 6) (M := 2) le_rfl (by omega)
    (halfCone_partition (by omega)) (fun _ => lineE0 (by omega))
    (fun _ => finrank_lineE0 (by omega)) (fun i _ => ?_)
  let e1 : Euc 6 := EuclideanSpace.single (⟨1, by omega⟩ : Fin 6) (1 : ℝ)
  fin_cases i
  · refine ⟨1, fun _ => -e1, fun _ => 0, ?_, ?_⟩
    · calc
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun _ : Fin 1 => -e1))
          ≤ Fintype.card (Fin 1) := finrank_span_le_card _
        _ = 1 := Fintype.card_fin 1
        _ ≤ 1 + 4 := by omega
    · ext z
      simp only [halfCone, mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_one, e1,
        inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul, neg_nonpos]
      exact and_comm
  · refine ⟨1, fun _ => e1, fun _ => 0, ?_, ?_⟩
    · calc
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun _ : Fin 1 => e1))
          ≤ Fintype.card (Fin 1) := finrank_span_le_card _
        _ = 1 := Fintype.card_fin 1
        _ ≤ 1 + 4 := by omega
    · ext z
      simp only [halfCone, mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_one, e1,
        EuclideanSpace.inner_single_left, map_one, one_mul]
      exact and_comm

/-- Standard coordinate `2`-plane `span {e₀, e₁}` in `ℝ⁶`. -/
noncomputable def planeE01 : Submodule ℝ (Euc 6) :=
  Submodule.span ℝ
    (Set.range (fun j : Fin 2 => EuclideanSpace.single (⟨j.val, by omega⟩ : Fin 6) (1 : ℝ)))

lemma finrank_planeE01 : Module.finrank ℝ planeE01 = 2 := by
  have horth : Orthonormal ℝ (fun j : Fin 2 => EuclideanSpace.single (⟨j.val, by omega⟩ : Fin 6) (1 : ℝ)) := by
    refine ⟨fun j => by simp, fun i j hij => ?_⟩
    dsimp only
    rw [EuclideanSpace.inner_single_left]
    have hne : (⟨i.val, by omega⟩ : Fin 6) ≠ ⟨j.val, by omega⟩ := fun h =>
      hij (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hne]
  rw [planeE01, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- Single-cut binary hyperplane-cut tree of `B⁶` splitting along `e₂ · z = 0`. -/
noncomputable def singleCutTree6 : BinaryCutTree 6 :=
  .node (EuclideanSpace.single (⟨2, by omega⟩ : Fin 6) (1 : ℝ)) (by simp) 0 .leaf .leaf

/-- Concrete witness for unconditional Theorem 8.7 (`thm_8_7_hinge_realization`) at `n = 2, d = 6`:
both the `ℝ⁶` unit-normal realization and the area lower bound `ω₂ ≤ ∑_i A_P(K_i)` hold. -/
theorem witness_thm_8_7 :
    (∃ u' : singleCutTree6.InternalNode → Euc (2 + 4),
      (∀ k, ‖u' k‖ = 1) ∧
      (∀ i : singleCutTree6.Leaf,
        ∀ k ∈ singleCutTree6.anc i, ∀ l ∈ singleCutTree6.anc i,
          inner ℝ (u' k) (u' l) = inner ℝ (singleCutTree6.normal k) (singleCutTree6.normal l))) ∧
    omega 2 ≤ ∑ i : singleCutTree6.Leaf,
      maxParallelSection 2 planeE01 (singleCutTree6.cellSubset i (singleCutTree6.anc i)) := by
  have h87 := (MSS251.thm_8_7_hinge_realization (n := 2) (d := 6) le_rfl (by omega)
    singleCutTree6 (fun _ => planeE01) (fun _ => finrank_planeE01)
    (fun i => singleCutTree6.anc i) (fun _ => Finset.Subset.rfl)).2
  refine h87 ⟨?_, ?_⟩
  · refine
      { B := 1
        hB := Nat.one_pos
        G_tree := ⊥
        h_tree := ⟨SimpleGraph.Connected.mk fun u v => by
            have huv : u = v := Subsingleton.elim u v
            subst huv; exact ⟨SimpleGraph.Walk.nil⟩,
          fun v p hp => by
            cases p with
            | nil => exact hp.ne_nil rfl
            | cons h _ => exact h⟩
        bag := fun _ => Finset.univ
        cover_vert := fun _ => ⟨0, Finset.mem_univ _⟩
        cover_edge := fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
        connected_occ := fun _ t₁ t₂ _ _ => by
          have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
          subst ht
          exact ⟨SimpleGraph.Walk.nil, fun t ht' => by simp [Finset.mem_univ]⟩ }
  · intro _
    dsimp only
    have hcard : Module.finrank ℝ
        (Submodule.span ℝ
          ((fun k => singleCutTree6.normal k) ''
            ((Finset.univ : Finset singleCutTree6.InternalNode) : Set singleCutTree6.InternalNode))) ≤
        1 := by
      have hsub : ((fun k => singleCutTree6.normal k) ''
            ((Finset.univ : Finset singleCutTree6.InternalNode) : Set singleCutTree6.InternalNode)) ⊆
          {EuclideanSpace.single (⟨2, by omega⟩ : Fin 6) (1 : ℝ)} := by
        rintro _ ⟨k, _, rfl⟩
        cases k with
        | root => rfl
        | inLeft k => nomatch k
        | inRight k => nomatch k
      have hne0 : (EuclideanSpace.single (⟨2, by omega⟩ : Fin 6) (1 : ℝ)) ≠ 0 := by
        intro h0
        have := congrArg (fun v : Euc 6 => v ⟨2, by omega⟩) h0
        simp at this
      calc
        Module.finrank ℝ (Submodule.span ℝ _)
          ≤ Module.finrank ℝ (Submodule.span ℝ {EuclideanSpace.single (⟨2, by omega⟩ : Fin 6) (1 : ℝ)}) :=
            Submodule.finrank_mono (Submodule.span_mono hsub)
        _ = 1 := finrank_span_singleton hne0
    omega

end MSS251.WitnessCuttingRank

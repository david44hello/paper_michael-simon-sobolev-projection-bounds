/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.TreeCert

@[expose] public section

/-!
# Concrete Kernel-Checked Witness for Theorem 3.4 (`ip:thm:tree-cert`)

The 4-star tree `K_{1,4}` on `Fin 5` (center `0`, leaves `1, 2, 3, 4`) with uniform leaf
probabilities `1/4`, balanced scalar currents `(1, -1, 0, 0)`, and regular-tetrahedron balanced
forces in `ℝ^3` satisfies every hypothesis of Theorem 3.4 simultaneously and attains a strictly
positive exterior norm `D_0 = 1`.
-/

namespace MSS251

open scoped BigOperators

namespace Witness34

/-- The 4-star graph `K_{1,4}` on `Fin 5` with center `0` and leaves `1, 2, 3, 4`. -/
def star4 : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ <;> tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

instance : DecidableRel star4.Adj := by
  intro u v
  unfold star4
  infer_instance

lemma star4_connected : star4.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases hu : u = 0
  · subst hu
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (show star4.Adj 0 v from Or.inl ⟨rfl, hv⟩)
  · by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Adj.reachable (show star4.Adj u 0 from Or.inr ⟨rfl, hu⟩)
    · exact (SimpleGraph.Adj.reachable (show star4.Adj u 0 from Or.inr ⟨rfl, hu⟩)).trans
        (SimpleGraph.Adj.reachable (show star4.Adj 0 v from Or.inl ⟨rfl, hv⟩))

lemma star4_acyclic : star4.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  have hnd := hp.support_nodup
  cases p with
  | nil => simp at hlen
  | @cons a b c hab q =>
    cases q with
    | nil => simp at hlen
    | @cons b' c' d hbc r =>
      cases r with
      | nil => simp at hlen
      | @cons c'' d' e hcd s =>
        have hsupp : s.support = d' :: s.support.tail := by cases s <;> rfl
        have htail : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
            (SimpleGraph.Walk.cons hcd s))).support.tail =
            b :: c' :: d' :: s.support.tail := by
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_cons, hsupp]
          rfl
        rw [htail] at hnd
        have hab' : (v = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ v ≠ 0) := hab
        have hbc' : (b = 0 ∧ c' ≠ 0) ∨ (c' = 0 ∧ b ≠ 0) := hbc
        have hcd' : (c' = 0 ∧ d' ≠ 0) ∨ (d' = 0 ∧ c' ≠ 0) := hcd
        rcases hab' with ⟨hv0, hb0⟩ | ⟨hb0, hv0⟩
        · rcases hbc' with ⟨hb0', _⟩ | ⟨hc0, _⟩
          · exact hb0 hb0'
          · have hend : v ∈ d' :: s.support.tail := by
              rw [← hsupp]; exact SimpleGraph.Walk.end_mem_support s
            rw [List.nodup_cons, List.nodup_cons] at hnd
            have h0mem : (0 : Fin 5) ∈ d' :: s.support.tail := hv0 ▸ hend
            exact hnd.2.1 (hc0 ▸ h0mem)
        · rcases hbc' with ⟨_, hc0⟩ | ⟨_, hb0'⟩
          · rcases hcd' with ⟨hc0', _⟩ | ⟨hd0, _⟩
            · exact hc0 hc0'
            · rw [List.nodup_cons] at hnd
              have hmem : b ∈ c' :: d' :: s.support.tail := by
                simp [hb0, hd0]
              exact hnd.1 hmem
          · exact hb0' hb0

lemma star4_neighborFinset_zero : star4.neighborFinset 0 = {1, 2, 3, 4} := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  fin_cases x <;> simp [star4]

lemma star4_neighborFinset_nonzero (v : Fin 5) (hv : v ≠ 0) : star4.neighborFinset v = {0} := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  fin_cases v <;> fin_cases x <;> simp_all [star4]

lemma star4_degree_zero : star4.degree 0 = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, star4_neighborFinset_zero]
  decide

lemma star4_degree_nonzero (v : Fin 5) (hv : v ≠ 0) : star4.degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, star4_neighborFinset_nonzero v hv]
  decide

lemma star4_leaves : leaves star4 = {1, 2, 3, 4} := by
  ext x
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases x
  · simp [star4_degree_zero]
  · simp [star4_degree_nonzero 1 (by decide)]
  · simp [star4_degree_nonzero 2 (by decide)]
  · simp [star4_degree_nonzero 3 (by decide)]
  · simp [star4_degree_nonzero 4 (by decide)]

lemma star4_isDegFourTree : IsDegFourTree star4 := by
  refine ⟨⟨star4_connected, star4_acyclic⟩, ?_, ?_⟩
  · rw [star4_leaves]; decide
  · intro v
    by_cases hv : v = 0
    · subst hv; rw [star4_degree_zero]
    · rw [star4_degree_nonzero v hv]; omega

/-- Uniform leaf probability `η = (0, 1/4, 1/4, 1/4, 1/4)`. -/
noncomputable def etaStar4 : Fin 5 → ℝ := fun v => if v = 0 then 0 else 1 / 4

lemma etaStar4_isPosLeafProb : IsPosLeafProb star4 etaStar4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [star4_degree_zero] at hv
    · simp [etaStar4, hv0]
  · intro v hv
    by_cases hv0 : v = 0
    · simp [etaStar4, hv0]
    · exact absurd (star4_degree_nonzero v hv0) hv
  · rw [star4_leaves]
    norm_num [etaStar4]

/-- Balanced scalar leaf current `x = (0, 1, -1, 0, 0)`. -/
def xStar4 : Fin 5 → ℝ
  | 1 => 1
  | 2 => -1
  | _ => 0

lemma xStar4_isBalanced : IsBalancedLeafCurrent star4 xStar4 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · exact absurd (star4_degree_nonzero v hv0) hv
  · rw [star4_leaves]
    norm_num [xStar4]

/-- Regular-tetrahedron balanced leaf forces in `ℝ^3`. -/
noncomputable def FStar4 : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 (1 : ℝ)
  | 2 => EuclideanSpace.single 1 (1 : ℝ)
  | 3 => EuclideanSpace.single 2 (1 : ℝ)
  | 4 => -(EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) +
      EuclideanSpace.single 2 (1 : ℝ))

lemma FStar4_isBalanced : IsBalancedLeafForce star4 FStar4 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · exact absurd (star4_degree_nonzero v hv0) hv
  · rw [star4_leaves]
    simp [FStar4, add_assoc]

/-- Canonical neighbor enumeration at the unique degree-4 vertex `0` of `star4`. -/
def eStar4 : ∀ i : Fin 5, star4.degree i = 4 → (Fin 4 ≃ star4.neighborFinset i) := by
  intro i hi
  have hi0 : i = 0 := by
    by_contra h
    have := star4_degree_nonzero i h
    omega
  subst hi0
  refine
    { toFun := fun r => ⟨r.succ, by rw [star4_neighborFinset_zero]; fin_cases r <;> decide⟩
      invFun := fun x =>
        match x.1, x.2 with
        | 1, _ => 0
        | 2, _ => 1
        | 3, _ => 2
        | 4, _ => 3
        | 0, h => absurd (star4_neighborFinset_zero ▸ h) (by decide)
      left_inv := by intro r; fin_cases r <;> rfl
      right_inv := by
        intro ⟨x, hx⟩
        fin_cases x
        · exact absurd (star4_neighborFinset_zero ▸ hx) (by decide)
        · rfl
        · rfl
        · rfl
        · rfl }

lemma star4_branchSet_zero (k : Fin 5) (hk : k ≠ 0) : branchSet star4 0 k = {k} := by
  ext w
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ b _ hab _ =>
      have h1 : (k = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ k ≠ 0) := hab.1
      rcases h1 with ⟨hk0, _⟩ | ⟨rfl, _⟩
      · exact absurd hk0 hk
      · exfalso
        exact hab.2 ⟨by simp [Sym2.eq_swap], hk⟩
  · rintro rfl
    exact SimpleGraph.Reachable.refl w

/-- Non-degeneracy check: on the witness `star4`, `D_0 = 1 > 0`. -/
theorem witness_extNorm_eq_one :
    vertexExtNorm star4 FStar4 eStar4 0 = 1 := by
  have hdeg : star4.degree 0 = 4 := star4_degree_zero
  simp only [vertexExtNorm, hdeg, ↓reduceDIte]
  have hgram : vertexGramMatrix star4 FStar4 0 (eStar4 0 hdeg) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext r s
    simp only [vertexGramMatrix, Matrix.of_apply, vecTreeCurrent]
    have he : (eStar4 0 hdeg (Fin.castSucc r)).1 = (Fin.castSucc r).succ := rfl
    have hes : (eStar4 0 hdeg (Fin.castSucc s)).1 = (Fin.castSucc s).succ := rfl
    rw [he, hes]
    rw [star4_branchSet_zero _ (Fin.succ_ne_zero _), star4_branchSet_zero _ (Fin.succ_ne_zero _)]
    simp only [Finset.sum_singleton]
    fin_cases r <;> fin_cases s <;>
      simp [FStar4, EuclideanSpace.inner_single_left]
  rw [hgram, Matrix.det_one, Real.sqrt_one]

end Witness34

end MSS251

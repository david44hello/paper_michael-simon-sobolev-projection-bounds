/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.TreeCert
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

public section

/-!
# Proof of Theorem 3.4 (`ip:thm:tree-cert`, `proj_lift.tex:276–370`)

Complete proof from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
of:
- Part (a): positive definiteness of every `A_i` and telescoping quadratic form inequality,
- Part (b): subtree Bellman bound (`ip:eq:tree-bellman`), centroid root bound
  (`ip:eq:tree-centroid`), and inverse-determinant budget `≤ 1/24 < 27/(64 π^2)`,
- Strict ball consequence (`ip:eq:tree-strict-ball`): `18√2 (∑ √D_i)^2 ≤ R^3` and `8π < 18√2`.
-/

namespace MSS251

open scoped BigOperators Matrix

namespace TreeCertProof

/-! ### Section 1: Finite tree branch partition combinatorics -/

section TreeCombinatorics

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_branchSet_self (T : SimpleGraph V) (u v : V) : v ∈ branchSet T u v := by
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact SimpleGraph.Reachable.refl v

lemma not_mem_branchSet_other {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    u ∉ branchSet T u v := by
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hnot : ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  exact fun hreach => hnot hreach.symm

lemma branchSet_disjoint {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    Disjoint (branchSet T u v) (branchSet T v u) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
  have hsym : s(v, u) = s(u, v) := Sym2.eq_swap
  rw [hsym] at hw2
  have hreach : (T.deleteEdges {s(u, v)}).Reachable v u := hw1.trans hw2.symm
  exact not_mem_branchSet_other hT huv (by
    simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hreach)

lemma branchSet_union {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    branchSet T u v ∪ branchSet T v u = Finset.univ := by
  ext w
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, branchSet, Finset.mem_filter, true_and,
    SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  obtain ⟨p⟩ := hT.connected v w
  let q := p.toPath
  by_cases he : s(u, v) ∈ q.1.edges
  · right
    cases hq : q.1 with
    | nil => simp [hq] at he
    | @cons a b c hab r =>
      have hnd := q.2.support_nodup
      rw [hq] at hnd he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | hmem
      · have hb : b = u := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨huv', _⟩ | ⟨hub, _⟩
          · exact absurd huv' huv.ne
          · exact hub.symm
        subst hb
        refine ⟨r, fun hmem' => ?_⟩
        have hv : v ∈ r.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges r hmem'
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hv
      · exfalso
        have hv : v ∈ r.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges r hmem
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hv
  · left
    exact ⟨q.1, he⟩

lemma branchSet_subset_of_adj {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    branchSet T v w ⊆ branchSet T u v := by
  intro z hz
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.reachable_deleteEdges_iff_exists_walk] at hz ⊢
  obtain ⟨p, hp⟩ := hz
  have hvnot : v ∉ p.support := by
    intro hvp
    let htake := p.takeUntil v hvp
    have hnot_e : s(v, w) ∉ htake.edges := fun hm => hp (p.edges_takeUntil_subset_edges hvp hm)
    have hreach : (T.deleteEdges {s(v, w)}).Reachable w v :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨htake, hnot_e⟩
    exact not_mem_branchSet_other hT hvw (by
      simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hreach)
  refine ⟨SimpleGraph.Walk.cons hvw p, ?_⟩
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
  refine ⟨?_, fun hm => hvnot (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hm)⟩
  intro hEq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact huv.ne h1
  · exact hwu h2.symm

lemma branchSet_ssubset_of_adj {T : SimpleGraph V} (hT : T.IsTree) {u v w : V}
    (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    branchSet T v w ⊂ branchSet T u v := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨branchSet_subset_of_adj hT huv hvw hwu, fun hEq => ?_⟩
  have hv : v ∈ branchSet T u v := mem_branchSet_self T u v
  rw [← hEq] at hv
  exact not_mem_branchSet_other hT hvw hv

lemma branchSet_neighbors_disjoint {T : SimpleGraph V} (hT : T.IsTree) {i j₁ j₂ : V}
    (hj₁ : T.Adj i j₁) (hj₂ : T.Adj i j₂) (hne : j₁ ≠ j₂) :
    Disjoint (branchSet T i j₁) (branchSet T i j₂) := by
  have hsub : branchSet T i j₂ ⊆ branchSet T j₁ i :=
    branchSet_subset_of_adj hT hj₁.symm hj₂ hne.symm
  exact (branchSet_disjoint hT hj₁).mono_right hsub

lemma branchSet_neighbors_union {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (i : V) :
    (T.neighborFinset i).biUnion (fun j => branchSet T i j) = Finset.univ.erase i := by
  ext w
  simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨j, hij, hw⟩ hwi
    subst hwi
    exact not_mem_branchSet_other hT hij hw
  · intro hwi
    obtain ⟨p⟩ := hT.connected i w
    let q := p.toPath
    cases hq : q.1 with
    | nil => exact absurd rfl hwi
    | @cons a b c hab r =>
      refine ⟨b, hab, ?_⟩
      simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      have hnd := q.2.support_nodup
      rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact ⟨r, fun hm => hnd.1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges r hm)⟩

lemma branchSet_split {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    branchSet T u v = insert v (((T.neighborFinset v).erase u).biUnion (fun w => branchSet T v w)) := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hz
    by_cases hzv : z = v
    · exact Or.inl hzv
    · right
      have hmem : z ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩
      rw [← branchSet_neighbors_union hT v, Finset.mem_biUnion] at hmem
      obtain ⟨w, hvw, hwz⟩ := hmem
      rw [SimpleGraph.mem_neighborFinset] at hvw
      have hwu : w ≠ u := by
        rintro rfl
        exact Finset.disjoint_left.mp (branchSet_disjoint hT huv) hz hwz
      exact ⟨w, ⟨hwu, hvw⟩, hwz⟩
  · rintro (hzv | ⟨w, ⟨hwu, hvw⟩, hwz⟩)
    · rw [hzv]; exact mem_branchSet_self T u v
    · exact branchSet_subset_of_adj hT huv hvw hwu hwz

lemma branchSet_leaf {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u ℓ : V}
    (huℓ : T.Adj u ℓ) (hdeg : T.degree ℓ = 1) :
    branchSet T u ℓ = {ℓ} := by
  rw [branchSet_split hT huℓ]
  have hempty : (T.neighborFinset ℓ).erase u = ∅ := by
    rw [← Finset.card_eq_zero,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T ℓ u).mpr huℓ.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  simp [hempty]

lemma exists_leaf_in_branchSet {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∀ {u v : V}, T.Adj u v → ∃ ℓ ∈ branchSet T u v, T.degree ℓ = 1 := by
  intro u v huv
  suffices ∀ n : ℕ, ∀ (u v : V), T.Adj u v → (branchSet T u v).card = n →
      ∃ ℓ ∈ branchSet T u v, T.degree ℓ = 1 from this _ u v huv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v huv hcard
    by_cases hdeg : T.degree v = 1
    · exact ⟨v, mem_branchSet_self T u v, hdeg⟩
    · have hpos : 0 < T.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr huv.symm⟩
      have hge2 : 2 ≤ T.degree v := by omega
      have hne : ((T.neighborFinset v).erase u).Nonempty := by
        rw [← Finset.card_pos,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T v u).mpr huv.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        omega
      obtain ⟨w, hw⟩ := hne
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      have hlt : (branchSet T v w).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (branchSet_ssubset_of_adj hT huv hw.2 hw.1)
      obtain ⟨ℓ, hℓ, hℓdeg⟩ := ih _ hlt v w hw.2 rfl
      exact ⟨ℓ, branchSet_subset_of_adj hT huv hw.2 hw.1 hℓ, hℓdeg⟩

/-! ### Section 2: `branchMass` and `treeCurrent` identities -/

lemma sum_eta_univ {T : SimpleGraph V} [DecidableRel T.Adj] {η : V → ℝ}
    (hη : IsPosLeafProb T η) : ∑ v : V, η v = 1 := by
  rw [← hη.2.2, leaves]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hη.2.1 v hv

lemma branchMass_pos {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η : V → ℝ}
    (hη : IsPosLeafProb T η) {u v : V} (huv : T.Adj u v) :
    0 < branchMass T η u v := by
  obtain ⟨ℓ, hℓ, hdeg⟩ := exists_leaf_in_branchSet hT huv
  have hnonneg : ∀ w ∈ branchSet T u v, 0 ≤ η w := by
    intro w _
    by_cases hw : T.degree w = 1
    · exact le_of_lt (hη.1 w hw)
    · rw [hη.2.1 w hw]
  exact Finset.sum_pos' hnonneg ⟨ℓ, hℓ, hη.1 ℓ hdeg⟩

lemma branchMass_add_symm {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η : V → ℝ}
    (hη : IsPosLeafProb T η) {u v : V} (huv : T.Adj u v) :
    branchMass T η u v + branchMass T η v u = 1 := by
  unfold branchMass
  rw [← Finset.sum_union (branchSet_disjoint hT huv), branchSet_union hT huv]
  exact sum_eta_univ hη

lemma branchMass_lt_one {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η : V → ℝ}
    (hη : IsPosLeafProb T η) {u v : V} (huv : T.Adj u v) :
    branchMass T η u v < 1 := by
  have h1 := branchMass_add_symm hT hη huv
  have h2 := branchMass_pos hT hη huv.symm
  linarith

lemma branchMass_split {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η : V → ℝ}
    (hη : IsPosLeafProb T η) {u v : V} (huv : T.Adj u v) (hv : T.degree v ≠ 1) :
    branchMass T η u v = ∑ w ∈ (T.neighborFinset v).erase u, branchMass T η v w := by
  unfold branchMass
  rw [branchSet_split hT huv, Finset.sum_insert, hη.2.1 v hv, zero_add]
  · rw [Finset.sum_biUnion]
    intro w₁ hw₁ w₂ hw₂ hne
    have h1 := (Finset.mem_erase.mp (Finset.mem_coe.mp hw₁)).2
    have h2 := (Finset.mem_erase.mp (Finset.mem_coe.mp hw₂)).2
    exact branchSet_neighbors_disjoint hT ((SimpleGraph.mem_neighborFinset T v w₁).mp h1)
      ((SimpleGraph.mem_neighborFinset T v w₂).mp h2) hne
  · simp only [Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_exists,
      not_and]
    intro w hw
    exact not_mem_branchSet_other hT hw.2

lemma sum_branchMass_neighbors {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {η : V → ℝ} (hη : IsPosLeafProb T η) {i : V} (hi : T.degree i ≠ 1) :
    ∑ j ∈ T.neighborFinset i, branchMass T η i j = 1 := by
  unfold branchMass
  rw [← Finset.sum_biUnion, branchSet_neighbors_union hT i]
  · have h := sum_eta_univ hη
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hη.2.1 i hi, zero_add] at h
    exact h
  · intro j₁ hj₁ j₂ hj₂ hne
    exact branchSet_neighbors_disjoint hT
      ((SimpleGraph.mem_neighborFinset T i j₁).mp (Finset.mem_coe.mp hj₁))
      ((SimpleGraph.mem_neighborFinset T i j₂).mp (Finset.mem_coe.mp hj₂)) hne

lemma sum_x_univ {T : SimpleGraph V} [DecidableRel T.Adj] {x : V → ℝ}
    (hx : IsBalancedLeafCurrent T x) : ∑ v : V, x v = 0 := by
  rw [← hx.2, leaves]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hx.1 v hv

lemma treeCurrent_symm {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {x : V → ℝ}
    (hx : IsBalancedLeafCurrent T x) {u v : V} (huv : T.Adj u v) :
    treeCurrent T x v u = -treeCurrent T x u v := by
  have h : treeCurrent T x u v + treeCurrent T x v u = 0 := by
    unfold treeCurrent
    rw [← Finset.sum_union (branchSet_disjoint hT huv), branchSet_union hT huv]
    exact sum_x_univ hx
  linarith

lemma sum_treeCurrent_neighbors {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {x : V → ℝ} (hx : IsBalancedLeafCurrent T x) {i : V} (hi : T.degree i ≠ 1) :
    ∑ j ∈ T.neighborFinset i, treeCurrent T x i j = 0 := by
  unfold treeCurrent
  rw [← Finset.sum_biUnion, branchSet_neighbors_union hT i]
  · have h := sum_x_univ hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hx.1 i hi, zero_add] at h
    exact h
  · intro j₁ hj₁ j₂ hj₂ hne
    exact branchSet_neighbors_disjoint hT
      ((SimpleGraph.mem_neighborFinset T i j₁).mp (Finset.mem_coe.mp hj₁))
      ((SimpleGraph.mem_neighborFinset T i j₂).mp (Finset.mem_coe.mp hj₂)) hne

end TreeCombinatorics

/-! ### Section 3: Algebra of `oddWeight`, `g`, `PosDef`, and degree-3 nonnegativity -/

noncomputable def gWeight (m : ℝ) : ℝ := m * (1 - m) / (1 - 2 * m)

lemma oddWeight_add_symm {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    oddWeight m + oddWeight (1 - m) = 0 := by
  unfold oddWeight
  have h1 : 1 - (1 - m) = m := by ring
  rw [h1]
  ring

lemma oddWeight_le_inv {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    oddWeight m ≤ 1 / m := by
  unfold oddWeight
  have h : 0 < 1 / (1 - m) := div_pos one_pos (by linarith)
  linarith

lemma oddWeight_nonneg {m : ℝ} (hm0 : 0 < m) (hmhalf : m ≤ 1 / 2) :
    0 ≤ oddWeight m := by
  unfold oddWeight
  have h1m : 0 < 1 - m := by linarith
  rw [sub_nonneg, div_le_div_iff₀ h1m hm0]
  linarith

lemma oddWeight_pos {m : ℝ} (hm0 : 0 < m) (hmhalf : m < 1 / 2) :
    0 < oddWeight m := by
  unfold oddWeight
  have h1m : 0 < 1 - m := by linarith
  rw [sub_pos, div_lt_div_iff₀ h1m hm0]
  linarith

lemma gWeight_pos {m : ℝ} (hm0 : 0 < m) (hmhalf : m < 1 / 2) : 0 < gWeight m := by
  unfold gWeight
  exact div_pos (mul_pos hm0 (by linarith)) (by linarith)

lemma oddWeight_eq_inv_gWeight {m : ℝ} (hm0 : 0 < m) (hmhalf : m < 1 / 2) :
    oddWeight m = 1 / gWeight m := by
  unfold oddWeight gWeight
  have h1m : 1 - m ≠ 0 := by linarith
  have h2m : 1 - 2 * m ≠ 0 := by linarith
  have hm' : m ≠ 0 := ne_of_gt hm0
  field_simp
  ring

lemma oddWeight_one_sub_eq_neg_inv_gWeight {m : ℝ} (hm0 : 0 < m) (hmhalf : m < 1 / 2) :
    oddWeight (1 - m) = -(1 / gWeight m) := by
  have h1 := oddWeight_add_symm (ne_of_gt hm0) (by linarith : m ≠ 1)
  have h2 := oddWeight_eq_inv_gWeight hm0 hmhalf
  linarith

lemma gWeight_superadd2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1 / 2) :
    gWeight a + gWeight b < gWeight (a + b) := by
  unfold gWeight
  have h1 : 1 - 2 * a ≠ 0 := by linarith
  have h2 : 1 - 2 * b ≠ 0 := by linarith
  have h3 : 1 - 2 * (a + b) ≠ 0 := by linarith
  have h1p : 0 < 1 - 2 * a := by linarith
  have h2p : 0 < 1 - 2 * b := by linarith
  have h3p : 0 < 1 - 2 * (a + b) := by linarith
  have h3eq : 1 - 2 * (a + b) = 1 - 2 * a - 2 * b := by ring
  have h3' : 1 - 2 * a - 2 * b ≠ 0 := by linarith
  rw [← sub_pos]
  have hid : (a + b) * (1 - (a + b)) / (1 - 2 * (a + b)) -
      (a * (1 - a) / (1 - 2 * a) + b * (1 - b) / (1 - 2 * b)) =
      (a * b / (1 - 2 * a) + b * a / (1 - 2 * b)) / (1 - 2 * (a + b)) := by
    have hD : (1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b) ≠ 0 := by positivity
    apply mul_right_cancel₀ hD
    have hc1 : (a + b) * (1 - (a + b)) / (1 - 2 * (a + b)) *
        ((1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b)) =
        (a + b) * (1 - (a + b)) * (1 - 2 * a) * (1 - 2 * b) := by
      rw [mul_assoc (1 - 2 * (a + b)), ← mul_assoc, div_mul_cancel₀ _ h3]; ring
    have hc2 : a * (1 - a) / (1 - 2 * a) *
        ((1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b)) =
        a * (1 - a) * (1 - 2 * (a + b)) * (1 - 2 * b) := by
      have : (1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b) =
          (1 - 2 * a) * ((1 - 2 * (a + b)) * (1 - 2 * b)) := by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ h1]; ring
    have hc3 : b * (1 - b) / (1 - 2 * b) *
        ((1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b)) =
        b * (1 - b) * (1 - 2 * (a + b)) * (1 - 2 * a) := by
      have : (1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b) =
          (1 - 2 * b) * ((1 - 2 * (a + b)) * (1 - 2 * a)) := by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ h2]; ring
    have hc4 : (a * b / (1 - 2 * a) + b * a / (1 - 2 * b)) / (1 - 2 * (a + b)) *
        ((1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b)) =
        a * b * (1 - 2 * b) + b * a * (1 - 2 * a) := by
      have hsub1 : (a * b / (1 - 2 * a) + b * a / (1 - 2 * b)) / (1 - 2 * (a + b)) *
          ((1 - 2 * (a + b)) * (1 - 2 * a) * (1 - 2 * b)) =
          (a * b / (1 - 2 * a) + b * a / (1 - 2 * b)) * ((1 - 2 * a) * (1 - 2 * b)) := by
        rw [mul_assoc (1 - 2 * (a + b)), ← mul_assoc, div_mul_cancel₀ _ h3]
      rw [hsub1, add_mul]
      have ha_t : a * b / (1 - 2 * a) * ((1 - 2 * a) * (1 - 2 * b)) = a * b * (1 - 2 * b) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1]
      have hb_t : b * a / (1 - 2 * b) * ((1 - 2 * a) * (1 - 2 * b)) = b * a * (1 - 2 * a) := by
        rw [mul_comm (1 - 2 * a), ← mul_assoc, div_mul_cancel₀ _ h2]
      rw [ha_t, hb_t]
    rw [sub_mul, hc1, add_mul (a * (1 - a) / (1 - 2 * a)), hc2, hc3, hc4]
    ring
  rw [hid]
  positivity

lemma gWeight_superadd3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c < 1 / 2) :
    gWeight a + gWeight b + gWeight c < gWeight (a + b + c) := by
  have h1 := gWeight_superadd2 ha hb (by linarith)
  have h2 := gWeight_superadd2 (add_pos ha hb) hc (by linarith)
  linarith

/-- Degree-3 vertex quadratic form nonnegativity. -/
lemma quad3_nonneg {m₁ m₂ m₃ x₁ x₂ x₃ : ℝ}
    (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < m₃) (hsum : m₁ + m₂ + m₃ = 1)
    (hx : x₁ + x₂ + x₃ = 0) :
    0 ≤ oddWeight m₁ * x₁ ^ 2 + oddWeight m₂ * x₂ ^ 2 + oddWeight m₃ * x₃ ^ 2 := by
  have quad3_case : ∀ {a b c u v w : ℝ}, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      u + v + w = 0 → 1 / 2 < c →
      0 ≤ oddWeight a * u ^ 2 + oddWeight b * v ^ 2 + oddWeight c * w ^ 2 := by
    intro a b c u v w ha hb hc hs hxu hc2
    have hab : a + b < 1 / 2 := by linarith
    have hc_eq : c = 1 - (a + b) := by linarith
    have hw_eq : w = -(u + v) := by linarith
    rw [hc_eq, hw_eq, oddWeight_eq_inv_gWeight ha (by linarith),
      oddWeight_eq_inv_gWeight hb (by linarith),
      oddWeight_one_sub_eq_neg_inv_gWeight (add_pos ha hb) hab]
    have hga : 0 < gWeight a := gWeight_pos ha (by linarith)
    have hgb : 0 < gWeight b := gWeight_pos hb (by linarith)
    have hgab : gWeight a + gWeight b < gWeight (a + b) := gWeight_superadd2 ha hb hab
    have hgt : 0 < gWeight (a + b) := by linarith
    have hcs : (u + v) ^ 2 / (gWeight a + gWeight b) ≤ u ^ 2 / gWeight a + v ^ 2 / gWeight b := by
      rw [div_le_iff₀ (add_pos hga hgb)]
      have hsq : 0 ≤ (gWeight b * u - gWeight a * v) ^ 2 / (gWeight a * gWeight b) := by positivity
      have hid : (u ^ 2 / gWeight a + v ^ 2 / gWeight b) * (gWeight a + gWeight b) - (u + v) ^ 2 =
          (gWeight b * u - gWeight a * v) ^ 2 / (gWeight a * gWeight b) := by
        field_simp; ring
      linarith
    have hmono : (u + v) ^ 2 / gWeight (a + b) ≤ (u + v) ^ 2 / (gWeight a + gWeight b) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hga hgb) (le_of_lt hgab)
    have : 1 / gWeight a * u ^ 2 + 1 / gWeight b * v ^ 2 + -(1 / gWeight (a + b)) * (-(u + v)) ^ 2 =
        u ^ 2 / gWeight a + v ^ 2 / gWeight b - (u + v) ^ 2 / gWeight (a + b) := by ring
    linarith
  by_cases hc1 : 1 / 2 < m₁
  · have := quad3_case (u := x₂) (v := x₃) (w := x₁) h2 h3 h1 (by linarith) (by linarith) hc1
    linarith
  · by_cases hc2 : 1 / 2 < m₂
    · have := quad3_case (u := x₁) (v := x₃) (w := x₂) h1 h3 h2 (by linarith) (by linarith) hc2
      linarith
    · by_cases hc3 : 1 / 2 < m₃
      · exact quad3_case h1 h2 h3 hsum hx hc3
      · push Not at hc1 hc2 hc3
        have hf1 := oddWeight_nonneg h1 hc1
        have hf2 := oddWeight_nonneg h2 hc2
        have hf3 := oddWeight_nonneg h3 hc3
        positivity

/-- Degree-4 vertex quadratic form strict positivity for nonzero balanced currents. -/
lemma quad4_pos {m₀ m₁ m₂ m₃ x₀ x₁ x₂ x₃ : ℝ}
    (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < m₃) (hsum : m₀ + m₁ + m₂ + m₃ = 1)
    (hx : x₀ + x₁ + x₂ + x₃ = 0) (hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) :
    0 < oddWeight m₀ * x₀ ^ 2 + oddWeight m₁ * x₁ ^ 2 + oddWeight m₂ * x₂ ^ 2 +
      oddWeight m₃ * x₃ ^ 2 := by
  have quad4_large : ∀ {a b c d u v w z : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d →
      a + b + c + d = 1 → u + v + w + z = 0 → (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) → 1 / 2 < d →
      0 < oddWeight a * u ^ 2 + oddWeight b * v ^ 2 + oddWeight c * w ^ 2 + oddWeight d * z ^ 2 := by
    intro a b c d u v w z ha hb hc hd hs hxu hnz hd2
    have habc : a + b + c < 1 / 2 := by linarith
    have hd_eq : d = 1 - (a + b + c) := by linarith
    have hz_eq : z = -(u + v + w) := by linarith
    rw [hd_eq, hz_eq, oddWeight_eq_inv_gWeight ha (by linarith),
      oddWeight_eq_inv_gWeight hb (by linarith), oddWeight_eq_inv_gWeight hc (by linarith),
      oddWeight_one_sub_eq_neg_inv_gWeight (by linarith) habc]
    have hga : 0 < gWeight a := gWeight_pos ha (by linarith)
    have hgb : 0 < gWeight b := gWeight_pos hb (by linarith)
    have hgc : 0 < gWeight c := gWeight_pos hc (by linarith)
    have hsup : gWeight a + gWeight b + gWeight c < gWeight (a + b + c) :=
      gWeight_superadd3 ha hb hc habc
    have hgs : 0 < gWeight a + gWeight b + gWeight c := by linarith
    have hgt : 0 < gWeight (a + b + c) := by linarith
    -- Cauchy-Schwarz: `(u+v+w)^2 ≤ (ga+gb+gc) * (u^2/ga + v^2/gb + w^2/gc)`
    have hcs : (u + v + w) ^ 2 ≤ (gWeight a + gWeight b + gWeight c) *
        (u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c) := by
      have hsq : 0 ≤ (gWeight b * u - gWeight a * v) ^ 2 / (gWeight a * gWeight b) +
          (gWeight c * v - gWeight b * w) ^ 2 / (gWeight b * gWeight c) +
          (gWeight a * w - gWeight c * u) ^ 2 / (gWeight c * gWeight a) := by positivity
      have hid : (gWeight a + gWeight b + gWeight c) *
          (u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c) - (u + v + w) ^ 2 =
          (gWeight b * u - gWeight a * v) ^ 2 / (gWeight a * gWeight b) +
          (gWeight c * v - gWeight b * w) ^ 2 / (gWeight b * gWeight c) +
          (gWeight a * w - gWeight c * u) ^ 2 / (gWeight c * gWeight a) := by
        field_simp; ring
      linarith
    have hpos_sum : 0 < u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c := by
      have huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
        rcases hnz with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · by_contra hall
          push_neg at hall
          exact h (by linarith)
      rcases huvw with h | h | h
      · have : 0 < u ^ 2 / gWeight a := div_pos (sq_pos_of_ne_zero h) hga
        have : 0 ≤ v ^ 2 / gWeight b := by positivity
        have : 0 ≤ w ^ 2 / gWeight c := by positivity
        linarith
      · have : 0 ≤ u ^ 2 / gWeight a := by positivity
        have : 0 < v ^ 2 / gWeight b := div_pos (sq_pos_of_ne_zero h) hgb
        have : 0 ≤ w ^ 2 / gWeight c := by positivity
        linarith
      · have : 0 ≤ u ^ 2 / gWeight a := by positivity
        have : 0 ≤ v ^ 2 / gWeight b := by positivity
        have : 0 < w ^ 2 / gWeight c := div_pos (sq_pos_of_ne_zero h) hgc
        linarith
    have hlt : (u + v + w) ^ 2 < gWeight (a + b + c) *
        (u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c) :=
      lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hsup hpos_sum)
    have hdiv : (u + v + w) ^ 2 / gWeight (a + b + c) <
        u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c :=
      (div_lt_iff₀ hgt).mpr (by linarith)
    have hid2 : 1 / gWeight a * u ^ 2 + 1 / gWeight b * v ^ 2 + 1 / gWeight c * w ^ 2 +
        -(1 / gWeight (a + b + c)) * (-(u + v + w)) ^ 2 =
        u ^ 2 / gWeight a + v ^ 2 / gWeight b + w ^ 2 / gWeight c -
        (u + v + w) ^ 2 / gWeight (a + b + c) := by ring
    linarith
  by_cases hc0 : 1 / 2 < m₀
  · have := quad4_large (u := x₁) (v := x₂) (w := x₃) (z := x₀) h1 h2 h3 h0 (by linarith) (by linarith)
      (by rcases hne with h | h | h | h <;> tauto) hc0; linarith
  · by_cases hc1 : 1 / 2 < m₁
    · have := quad4_large (u := x₀) (v := x₂) (w := x₃) (z := x₁) h0 h2 h3 h1 (by linarith) (by linarith)
        (by rcases hne with h | h | h | h <;> tauto) hc1; linarith
    · by_cases hc2 : 1 / 2 < m₂
      · have := quad4_large (u := x₀) (v := x₁) (w := x₃) (z := x₂) h0 h1 h3 h2 (by linarith) (by linarith)
          (by rcases hne with h | h | h | h <;> tauto) hc2; linarith
      · by_cases hc3 : 1 / 2 < m₃
        · exact quad4_large h0 h1 h2 h3 hsum hx hne hc3
        · push Not at hc0 hc1 hc2 hc3
          -- All `m_r ≤ 1/2`, and since all 4 are `> 0` and sum to 1, at most ONE equals `1/2`.
          have hf0 := oddWeight_nonneg h0 hc0
          have hf1 := oddWeight_nonneg h1 hc1
          have hf2 := oddWeight_nonneg h2 hc2
          have hf3 := oddWeight_nonneg h3 hc3
          -- So if the sum were `≤ 0`, each term is `0`, forcing at least 3 of `x_r` to be 0, hence all 4!
          by_contra hle
          push Not at hle
          have hzero : ∀ {m x : ℝ}, 0 ≤ oddWeight m → oddWeight m * x ^ 2 ≤ 0 →
              0 < m → m < 1 / 2 → x = 0 := by
            intro m x _ hmul hm0 hmhalf
            have hfp := oddWeight_pos hm0 hmhalf
            have hx2 : x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul hfp
            exact sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg x))
          have ht0 : oddWeight m₀ * x₀ ^ 2 ≤ 0 := by
            linarith [mul_nonneg hf1 (sq_nonneg x₁), mul_nonneg hf2 (sq_nonneg x₂),
              mul_nonneg hf3 (sq_nonneg x₃)]
          have ht1 : oddWeight m₁ * x₁ ^ 2 ≤ 0 := by
            linarith [mul_nonneg hf0 (sq_nonneg x₀), mul_nonneg hf2 (sq_nonneg x₂),
              mul_nonneg hf3 (sq_nonneg x₃)]
          have ht2 : oddWeight m₂ * x₂ ^ 2 ≤ 0 := by
            linarith [mul_nonneg hf0 (sq_nonneg x₀), mul_nonneg hf1 (sq_nonneg x₁),
              mul_nonneg hf3 (sq_nonneg x₃)]
          have ht3 : oddWeight m₃ * x₃ ^ 2 ≤ 0 := by
            linarith [mul_nonneg hf0 (sq_nonneg x₀), mul_nonneg hf1 (sq_nonneg x₁),
              mul_nonneg hf2 (sq_nonneg x₂)]
          by_cases hm0 : m₀ < 1 / 2
          · have hx0 := hzero hf0 ht0 h0 hm0
            by_cases hm1 : m₁ < 1 / 2
            · have hx1 := hzero hf1 ht1 h1 hm1
              by_cases hm2 : m₂ < 1 / 2
              · have hx2 := hzero hf2 ht2 h2 hm2
                have hx3 : x₃ = 0 := by linarith
                rcases hne with h | h | h | h
                · exact h hx0
                · exact h hx1
                · exact h hx2
                · exact h hx3
              · have hm3 : m₃ < 1 / 2 := by linarith
                have hx3 := hzero hf3 ht3 h3 hm3
                have hx2 : x₂ = 0 := by linarith
                rcases hne with h | h | h | h
                · exact h hx0
                · exact h hx1
                · exact h hx2
                · exact h hx3
            · have hm2 : m₂ < 1 / 2 := by linarith
              have hm3 : m₃ < 1 / 2 := by linarith
              have hx2 := hzero hf2 ht2 h2 hm2
              have hx3 := hzero hf3 ht3 h3 hm3
              have hx1 : x₁ = 0 := by linarith
              rcases hne with h | h | h | h
              · exact h hx0
              · exact h hx1
              · exact h hx2
              · exact h hx3
          · have hm1 : m₁ < 1 / 2 := by linarith
            have hm2 : m₂ < 1 / 2 := by linarith
            have hm3 : m₃ < 1 / 2 := by linarith
            have hx1 := hzero hf1 ht1 h1 hm1
            have hx2 := hzero hf2 ht2 h2 hm2
            have hx3 := hzero hf3 ht3 h3 hm3
            have hx0 : x₀ = 0 := by linarith
            rcases hne with h | h | h | h
            · exact h hx0
            · exact h hx1
            · exact h hx2
            · exact h hx3

/-- Explicit determinant of `diag(f₀, f₁, f₂) + f₃ • 1 1^T`. -/
lemma det_vertexMatrix_formula (f₀ f₁ f₂ f₃ : ℝ) :
    Matrix.det (Matrix.diagonal ![f₀, f₁, f₂] + Matrix.of (fun (_ _ : Fin 3) => f₃)) =
      f₀ * f₁ * f₂ + f₀ * f₁ * f₃ + f₀ * f₂ * f₃ + f₁ * f₂ * f₃ := by
  rw [Matrix.det_fin_three]
  simp [Matrix.diagonal, Matrix.of_apply]
  ring

lemma vertexMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (η : V → ℝ) (i : V)
    (e : Fin 4 ≃ T.neighborFinset i) :
    (vertexMatrix T η i e).IsHermitian := by
  ext r s
  by_cases h : r = s
  · subst h; simp [vertexMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  · simp [vertexMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]

lemma vertexMatrix_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (η : V → ℝ) (i : V)
    (e : Fin 4 ≃ T.neighborFinset i) (v : Fin 3 → ℝ) :
    dotProduct v ((vertexMatrix T η i e).mulVec v) =
      oddWeight (branchMass T η i (e 0)) * (v 0) ^ 2 +
      oddWeight (branchMass T η i (e 1)) * (v 1) ^ 2 +
      oddWeight (branchMass T η i (e 2)) * (v 2) ^ 2 +
      oddWeight (branchMass T η i (e 3)) * (-(v 0 + v 1 + v 2)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, vertexMatrix, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Fin.sum_univ_three]
  have hc0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  simp only [hc0, hc1, hc2, Fin.isValue, ite_true, Fin.reduceEq, ite_false, zero_add]
  ring

lemma sum_neighborFinset_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {i : V} (e : Fin 4 ≃ T.neighborFinset i)
    (f : V → ℝ) :
    ∑ j ∈ T.neighborFinset i, f j = f (e 0) + f (e 1) + f (e 2) + f (e 3) := by
  trans ∑ x : T.neighborFinset i, f x.1
  · exact (Finset.sum_coe_sort (T.neighborFinset i) (fun j => f j)).symm
  · have h := (Equiv.sum_comp e (fun j : T.neighborFinset i => f j.1)).symm
    rw [h, Fin.sum_univ_four]

lemma vertexMatrix_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η : V → ℝ}
    (hη : IsPosLeafProb T η) {i : V} (hi : T.degree i = 4)
    (e : Fin 4 ≃ T.neighborFinset i) :
    (vertexMatrix T η i e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨vertexMatrix_isHermitian T η i e, fun v hv => ?_⟩
  rw [star_trivial, vertexMatrix_quadForm]
  have hi1 : T.degree i ≠ 1 := by omega
  have hsum := sum_branchMass_neighbors hT hη hi1
  rw [sum_neighborFinset_equiv e] at hsum
  have hadj : ∀ r : Fin 4, T.Adj i (e r).1 := fun r => (SimpleGraph.mem_neighborFinset T i (e r).1).mp (e r).2
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ -(v 0 + v 1 + v 2) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext r
    fin_cases r <;> simp [hall]
  exact quad4_pos (branchMass_pos hT hη (hadj 0)) (branchMass_pos hT hη (hadj 1))
    (branchMass_pos hT hη (hadj 2)) (branchMass_pos hT hη (hadj 3)) hsum (by ring) hne

/-! ### Section 4: Part (a) — Telescoping identity & degree-4 bound -/

lemma vertexQuadForm_deg4_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η x : V → ℝ}
    (hx : IsBalancedLeafCurrent T x) {i : V} (hi : T.degree i = 4)
    (e : Fin 4 ≃ T.neighborFinset i) :
    dotProduct (vertexCurrentVec T x i e) ((vertexMatrix T η i e).mulVec (vertexCurrentVec T x i e)) =
      vertexQuadForm T η x i := by
  have hi1 : T.degree i ≠ 1 := by omega
  rw [vertexMatrix_quadForm, vertexQuadForm, if_neg hi1]
  rw [sum_neighborFinset_equiv e]
  have hbal := sum_treeCurrent_neighbors hT hx hi1
  rw [sum_neighborFinset_equiv e] at hbal
  simp only [vertexCurrentVec, Fin.castSucc_zero, Fin.castSucc_one]
  have h3 : treeCurrent T x i (e 3) =
      -(treeCurrent T x i (e 0) + treeCurrent T x i (e 1) + treeCurrent T x i (e 2)) := by
    linarith
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [hc2, h3]

lemma vertexQuadForm_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsDegFourTree T) {η x : V → ℝ}
    (hη : IsPosLeafProb T η) (hx : IsBalancedLeafCurrent T x) (i : V) :
    0 ≤ vertexQuadForm T η x i := by
  unfold vertexQuadForm
  split_ifs with h1
  · exact le_rfl
  · have hpos : 0 < T.degree i := by
      have hcard : 2 ≤ Fintype.card V := by
        calc 2 ≤ (leaves T).card := hT.2.1
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      obtain ⟨w, hwi⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      obtain ⟨p⟩ := hT.1.connected i w
      cases p with
      | nil => exact absurd rfl hwi
      | @cons _ b _ hab _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset T i b).mpr hab⟩
    have hle4 := hT.2.2 i
    have hdeg_cases : T.degree i = 2 ∨ T.degree i = 3 ∨ T.degree i = 4 := by omega
    rcases hdeg_cases with h2 | h3 | h4
    · have hcard : (T.neighborFinset i).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, h2]
      obtain ⟨j₁, j₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
      have hj₁ : T.Adj i j₁ := (SimpleGraph.mem_neighborFinset T i j₁).mp (hset ▸ Finset.mem_insert_self _ _)
      have hj₂ : T.Adj i j₂ := (SimpleGraph.mem_neighborFinset T i j₂).mp
        (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hm := sum_branchMass_neighbors hT.1 hη h1
      have hcur := sum_treeCurrent_neighbors hT.1 hx h1
      rw [hset, Finset.sum_pair hne] at hm hcur ⊢
      have hm2 : branchMass T η i j₂ = 1 - branchMass T η i j₁ := by linarith
      have hc2 : treeCurrent T x i j₂ = -treeCurrent T x i j₁ := by linarith
      rw [hm2, hc2]
      have hodd := oddWeight_add_symm (ne_of_gt (branchMass_pos hT.1 hη hj₁))
        (ne_of_lt (branchMass_lt_one hT.1 hη hj₁))
      have : oddWeight (branchMass T η i j₁) * treeCurrent T x i j₁ ^ 2 +
          oddWeight (1 - branchMass T η i j₁) * (-treeCurrent T x i j₁) ^ 2 =
          (oddWeight (branchMass T η i j₁) + oddWeight (1 - branchMass T η i j₁)) *
          treeCurrent T x i j₁ ^ 2 := by ring
      rw [this, hodd, zero_mul]
    · have hcard : (T.neighborFinset i).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, h3]
      obtain ⟨j₁, j₂, j₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
      have hj₁ : T.Adj i j₁ := (SimpleGraph.mem_neighborFinset T i j₁).mp (by rw [hset]; simp)
      have hj₂ : T.Adj i j₂ := (SimpleGraph.mem_neighborFinset T i j₂).mp (by rw [hset]; simp)
      have hj₃ : T.Adj i j₃ := (SimpleGraph.mem_neighborFinset T i j₃).mp (by rw [hset]; simp)
      have hm := sum_branchMass_neighbors hT.1 hη h1
      have hcur := sum_treeCurrent_neighbors hT.1 hx h1
      rw [hset, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hm hcur ⊢
      have hm' : branchMass T η i j₁ + branchMass T η i j₂ + branchMass T η i j₃ = 1 := by
        linarith [hm]
      have hcur' : treeCurrent T x i j₁ + treeCurrent T x i j₂ + treeCurrent T x i j₃ = 0 := by
        linarith [hcur]
      have hq3 := quad3_nonneg (branchMass_pos hT.1 hη hj₁) (branchMass_pos hT.1 hη hj₂)
        (branchMass_pos hT.1 hη hj₃) hm' hcur'
      linarith
    · have hcard : (T.neighborFinset i).card = 4 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, h4]
      let e : Fin 4 ≃ T.neighborFinset i := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
      have hposdef := vertexMatrix_posDef hT.1 hη h4 e
      have hq := vertexQuadForm_deg4_eq hT.1 hx h4 e (η := η)
      rw [vertexQuadForm, if_neg h1] at hq
      rw [← hq]
      by_cases hv0 : vertexCurrentVec T x i e = 0
      · rw [hv0]; simp
      · rw [Matrix.posDef_iff_dotProduct_mulVec] at hposdef
        exact le_of_lt (by simpa [star_trivial] using hposdef.2 hv0)

/-- Telescoping sum identity: `∑ i, Q_i(x) = ∑ ℓ ∈ leaves T, f(η_ℓ) x_ℓ^2`. -/
lemma sum_vertexQuadForm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η x : V → ℝ}
    (hη : IsPosLeafProb T η) (hx : IsBalancedLeafCurrent T x) :
    ∑ i : V, vertexQuadForm T η x i = ∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2 := by
  -- Full directed-edge sum vanishes by antisymmetry of `oddWeight (m) * c^2`.
  have hfull : ∑ i : V, ∑ j ∈ T.neighborFinset i,
      oddWeight (branchMass T η i j) * (treeCurrent T x i j) ^ 2 = 0 := by
    let g : V × V → ℝ := fun p =>
      if T.Adj p.1 p.2 then oddWeight (branchMass T η p.1 p.2) * (treeCurrent T x p.1 p.2) ^ 2
      else 0
    have h1 : (∑ i : V, ∑ j ∈ T.neighborFinset i,
        oddWeight (branchMass T η i j) * (treeCurrent T x i j) ^ 2) = ∑ p : V × V, g p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j hj => ?_
      · ext j; simp [SimpleGraph.mem_neighborFinset]
      · simp [g, (Finset.mem_filter.mp hj).2]
    have hswap : ∑ p : V × V, g p = ∑ p : V × V, g (Prod.swap p) :=
      (Equiv.sum_comp (Equiv.prodComm V V) g).symm
    have hadd : ∑ p : V × V, (g p + g (Prod.swap p)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨u, v⟩ _ => ?_
      by_cases huv : T.Adj u v
      · have hvu : T.Adj v u := huv.symm
        simp only [g, Prod.swap, if_pos huv, if_pos hvu]
        rw [treeCurrent_symm hT hx huv]
        have hms : branchMass T η v u = 1 - branchMass T η u v := by
          linarith [branchMass_add_symm hT hη huv]
        rw [hms]
        have hodd := oddWeight_add_symm (ne_of_gt (branchMass_pos hT hη huv))
          (ne_of_lt (branchMass_lt_one hT hη huv))
        calc oddWeight (branchMass T η u v) * treeCurrent T x u v ^ 2 +
            oddWeight (1 - branchMass T η u v) * (-treeCurrent T x u v) ^ 2
            = (oddWeight (branchMass T η u v) + oddWeight (1 - branchMass T η u v)) *
              treeCurrent T x u v ^ 2 := by ring
          _ = 0 := by rw [hodd, zero_mul]
      · have hvu : ¬ T.Adj v u := fun h => huv h.symm
        simp [g, huv, hvu]
    rw [Finset.sum_add_distrib] at hadd
    linarith
  -- Split the full sum into leaves and non-leaves.
  have hleaf_term : ∀ ℓ ∈ leaves T,
      ∑ j ∈ T.neighborFinset ℓ, oddWeight (branchMass T η ℓ j) * (treeCurrent T x ℓ j) ^ 2 =
        -(oddWeight (η ℓ) * (x ℓ) ^ 2) := by
    intro ℓ hℓ
    simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    have hcard : (T.neighborFinset ℓ).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hℓ]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have huℓ : T.Adj u ℓ := ((SimpleGraph.mem_neighborFinset T ℓ u).mp (hu ▸ Finset.mem_singleton_self u)).symm
    rw [hu, Finset.sum_singleton]
    have hbuℓ : branchSet T u ℓ = {ℓ} := branchSet_leaf hT huℓ hℓ
    have hmuℓ : branchMass T η u ℓ = η ℓ := by simp [branchMass, hbuℓ]
    have hcuℓ : treeCurrent T x u ℓ = x ℓ := by simp [treeCurrent, hbuℓ]
    have hmℓu : branchMass T η ℓ u = 1 - η ℓ := by
      linarith [branchMass_add_symm hT hη huℓ]
    have hcℓu : treeCurrent T x ℓ u = -x ℓ := by
      rw [treeCurrent_symm hT hx huℓ, hcuℓ]
    rw [hmℓu, hcℓu]
    have hη0 : 0 < η ℓ := hη.1 ℓ hℓ
    have hη1 : η ℓ < 1 := by rw [← hmuℓ]; exact branchMass_lt_one hT hη huℓ
    have hodd := oddWeight_add_symm (ne_of_gt hη0) (ne_of_lt hη1)
    have : oddWeight (1 - η ℓ) = -oddWeight (η ℓ) := by linarith
    rw [this]; ring
  have hsplit : (∑ i : V, ∑ j ∈ T.neighborFinset i,
      oddWeight (branchMass T η i j) * (treeCurrent T x i j) ^ 2) =
      (∑ i : V, vertexQuadForm T η x i) +
      ∑ ℓ ∈ leaves T, ∑ j ∈ T.neighborFinset ℓ,
        oddWeight (branchMass T η ℓ j) * (treeCurrent T x ℓ j) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => T.degree i = 1)]
    rw [add_comm]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => T.degree i = 1)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => T.degree i = 1), vertexQuadForm T η x i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [vertexQuadForm, hi]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [vertexQuadForm, hi]
  rw [Finset.sum_congr rfl hleaf_term, Finset.sum_neg_distrib] at hsplit
  linarith

/-! ### Section 5: Part (b) — Subtree Bellman bound & Centroid root bound -/

/-- Exact cleared-denominator subtree Bellman bound (`ip:eq:tree-bellman`, `proj_lift.tex:309–331`),
valid for all `a, b, c > 0` with `t = a + b + c ≤ 1/2` (including `t = 1/2`). -/
lemma tree_bellman_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a + b + c ≤ 1 / 2) :
    let t := a + b + c
    let detM := oddWeight a * oddWeight b * oddWeight c +
      oddWeight a * oddWeight b * oddWeight (1 - t) +
      oddWeight a * oddWeight c * oddWeight (1 - t) +
      oddWeight b * oddWeight c * oddWeight (1 - t)
    0 < detM ∧ detM⁻¹ ≤ (t ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 12 := by
  intro t detM
  set s := 1 - 2 * t with hs_def
  have hs : 0 ≤ s := by linarith
  have ht_pos : 0 < t := by linarith
  have ht_lt1 : t < 1 := by linarith
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hc1 : 0 < 1 - c := by linarith
  have ha2 : 0 < 1 - 2 * a := by linarith
  have hb2 : 0 < 1 - 2 * b := by linarith
  have hc2 : 0 < 1 - 2 * c := by linarith
  set D := a * (b + c) * (1 - 2 * b) * (1 - 2 * c) +
           b * (c + a) * (1 - 2 * c) * (1 - 2 * a) +
           c * (a + b) * (1 - 2 * a) * (1 - 2 * b)
  have hD_pos : 0 < D := by positivity
  -- Exact identity: `detM = D / (a*(1-a)*b*(1-b)*c*(1-c)*t*(1-t))`
  have hdet_eq : detM = D / (a * (1 - a) * b * (1 - b) * c * (1 - c) * t * (1 - t)) := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hc0 : c ≠ 0 := ne_of_gt hc
    have ht0 : t ≠ 0 := ne_of_gt ht_pos
    have ha1' : 1 - a ≠ 0 := ne_of_gt ha1
    have hb1' : 1 - b ≠ 0 := ne_of_gt hb1
    have hc1' : 1 - c ≠ 0 := ne_of_gt hc1
    have ht1' : 1 - t ≠ 0 := by linarith
    have h1t : 1 - (1 - t) = t := by ring
    dsimp only [detM, oddWeight, D]
    rw [h1t]
    field_simp
    dsimp only [t]
    ring
  have hden_pos : 0 < a * (1 - a) * b * (1 - b) * c * (1 - c) * t * (1 - t) := by positivity
  have hdet_pos : 0 < detM := by rw [hdet_eq]; exact div_pos hD_pos hden_pos
  refine ⟨hdet_pos, ?_⟩
  -- Rewrite target as `6 * a * b * c * t * (1-t) * (1-a) * (1-b) * (1-c) ≤ (a*b + b*c + c*a) * D`
  have htarget_eq : (t ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 12 = (a * b + b * c + c * a) / 6 := by
    dsimp only [t]; ring
  rw [htarget_eq, hdet_eq, inv_div, div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 6)]
  set q := a * b + b * c + c * a
  have hq_pos : 0 < q := by positivity
  -- Expansion of D in powers of `s = 1 - 2*t`:
  have hD_id : D = 2 * s ^ 2 * q + 6 * s * (t * q - a * b * c) + 4 * t * (a + b) * (b + c) * (c + a) := by
    dsimp only [D, s, t, q]; ring
  -- Elementary AM-GM inequalities: `9 * a * b * c ≤ t * q` and `3 * a * b * c * t ≤ q^2`
  have h9abc : 9 * a * b * c ≤ t * q := by
    have : t * q - 9 * a * b * c = a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by
      dsimp only [t, q]; ring
    have : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
    linarith
  have h3abct : 3 * a * b * c * t ≤ q ^ 2 := by
    have : q ^ 2 - 3 * a * b * c * t =
        ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2) / 2 := by
      dsimp only [t, q]; ring
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hprod_id : (a + b) * (b + c) * (c + a) = t * q - a * b * c := by
    dsimp only [t, q]; ring
  have hD_lb : (2 - 4 * t + 32 / 9 * t ^ 2) * q ≤ D := by
    have habc_nn : 0 ≤ a * b * c := by positivity
    have h1 : 2 / 3 * (t * q) ≤ t * q - a * b * c := by linarith
    have h2 : 8 / 9 * (t * q) ≤ (a + b) * (b + c) * (c + a) := by linarith
    have h3 : 2 * s ^ 2 + 4 * s * t + 32 / 9 * t ^ 2 = 2 - 4 * t + 32 / 9 * t ^ 2 := by
      dsimp only [s]; ring
    have h4 : 6 * s * (2 / 3 * (t * q)) ≤ 6 * s * (t * q - a * b * c) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h5 : 4 * t * (8 / 9 * (t * q)) ≤ 4 * t * ((a + b) * (b + c) * (c + a)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : (2 - 4 * t + 32 / 9 * t ^ 2) * q =
        2 * s ^ 2 * q + 6 * s * (2 / 3 * (t * q)) + 4 * t * (8 / 9 * (t * q)) := by
      rw [← h3]; ring
    linarith
  -- Upper bound on `(1-a)*(1-b)*(1-c) ≤ (1 - t/3)^3` (AM-GM for 3 positive reals)
  have h1abc : (1 - a) * (1 - b) * (1 - c) ≤ (1 - t / 3) ^ 3 := by
    set u := 1 - a; set v := 1 - b; set w := 1 - c
    have hu : 0 < u := ha1; have hv : 0 < v := hb1; have hw : 0 < w := hc1
    have hsum_uvw : u + v + w = 3 * (1 - t / 3) := by dsimp only [u, v, w, t]; ring
    have h27 : 27 * u * v * w ≤ (u + v + w) ^ 3 := by
      have hid : (u + v + w) ^ 3 - 27 * u * v * w =
          (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 +
          3 * (u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2) := by ring
      have hnn1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by positivity
      have hnn2 : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
      linarith
    rw [hsum_uvw] at h27
    have hpow : (3 * (1 - t / 3)) ^ 3 = 27 * (1 - t / 3) ^ 3 := by ring
    linarith
  -- Polynomial comparison: `2*(1-t)*(1 - t/3)^3 ≤ 2 - 4*t + 32/9 * t^2` on `[0, 1/2]`
  have hpoly : 2 * (1 - t) * (1 - t / 3) ^ 3 ≤ 2 - 4 * t + 32 / 9 * t ^ 2 := by
    have hid : (2 - 4 * t + 32 / 9 * t ^ 2) - 2 * (1 - t) * (1 - t / 3) ^ 3 =
        8 / 9 * t ^ 2 + 2 / 27 * t ^ 3 * (10 - t) := by ring
    have : 0 ≤ 8 / 9 * t ^ 2 + 2 / 27 * t ^ 3 * (10 - t) := by
      have : 0 ≤ 10 - t := by linarith
      positivity
    linarith
  have hnum_ub : a * (1 - a) * b * (1 - b) * c * (1 - c) * t * (1 - t) * 6 ≤
      2 * (1 - t) * (1 - t / 3) ^ 3 * q ^ 2 := by
    have hre : a * (1 - a) * b * (1 - b) * c * (1 - c) * t * (1 - t) * 6 =
        2 * (1 - t) * ((1 - a) * (1 - b) * (1 - c)) * (3 * a * b * c * t) := by ring
    rw [hre]
    have h1 : 2 * (1 - t) * ((1 - a) * (1 - b) * (1 - c)) ≤ 2 * (1 - t) * (1 - t / 3) ^ 3 :=
      mul_le_mul_of_nonneg_left h1abc (by linarith)
    have h2 : 0 ≤ 2 * (1 - t) * (1 - t / 3) ^ 3 := by
      have : 0 ≤ 1 - t / 3 := by linarith
      positivity
    have h3 : 0 ≤ 3 * a * b * c * t := by positivity
    exact mul_le_mul h1 h3abct h3 h2
  have hmid : 2 * (1 - t) * (1 - t / 3) ^ 3 * q ^ 2 ≤ (2 - 4 * t + 32 / 9 * t ^ 2) * q ^ 2 :=
    mul_le_mul_of_nonneg_right hpoly (sq_nonneg q)
  have hfin : (2 - 4 * t + 32 / 9 * t ^ 2) * q ^ 2 ≤ q * D := by
    have : (2 - 4 * t + 32 / 9 * t ^ 2) * q ^ 2 = q * ((2 - 4 * t + 32 / 9 * t ^ 2) * q) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hD_lb (le_of_lt hq_pos)
  linarith

/-- Helper: `det (vertexMatrix T η i e)` equals the symmetric elementary polynomial `e_3`
in the four branch odd-weights at `i`. -/
lemma det_vertexMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (η : V → ℝ) (i : V)
    (e : Fin 4 ≃ T.neighborFinset i) :
    Matrix.det (vertexMatrix T η i e) =
      oddWeight (branchMass T η i (e 0)) * oddWeight (branchMass T η i (e 1)) *
        oddWeight (branchMass T η i (e 2)) +
      oddWeight (branchMass T η i (e 0)) * oddWeight (branchMass T η i (e 1)) *
        oddWeight (branchMass T η i (e 3)) +
      oddWeight (branchMass T η i (e 0)) * oddWeight (branchMass T η i (e 2)) *
        oddWeight (branchMass T η i (e 3)) +
      oddWeight (branchMass T η i (e 1)) * oddWeight (branchMass T η i (e 2)) *
        oddWeight (branchMass T η i (e 3)) := by
  have heq : vertexMatrix T η i e =
      Matrix.diagonal ![oddWeight (branchMass T η i (e 0)),
        oddWeight (branchMass T η i (e 1)),
        oddWeight (branchMass T η i (e 2))] +
      Matrix.of (fun (_ _ : Fin 3) => oddWeight (branchMass T η i (e 3))) := by
    ext r s
    simp only [vertexMatrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;> simp
  rw [heq, det_vertexMatrix_formula]

/-- `det (vertexMatrix T η i e)` is independent of the neighbor enumeration `e`. -/
lemma det_vertexMatrix_eq_of_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (η : V → ℝ) (i : V)
    (e₁ e₂ : Fin 4 ≃ T.neighborFinset i) :
    Matrix.det (vertexMatrix T η i e₁) = Matrix.det (vertexMatrix T η i e₂) := by
  -- Express as `∑ j ∈ N(i), ∏ k ∈ (N(i).erase j), oddWeight (branchMass T η i k)`.
  have hform : ∀ e : Fin 4 ≃ T.neighborFinset i,
      Matrix.det (vertexMatrix T η i e) =
        ∑ j ∈ T.neighborFinset i, ∏ k ∈ (T.neighborFinset i).erase j,
          oddWeight (branchMass T η i k) := by
    intro e
    rw [det_vertexMatrix_eq]
    have hsum_sub : (∑ j ∈ T.neighborFinset i, ∏ k ∈ (T.neighborFinset i).erase j,
        oddWeight (branchMass T η i k)) =
        ∑ r : Fin 4, ∏ k ∈ (T.neighborFinset i).erase (e r).1, oddWeight (branchMass T η i k) := by
      rw [← Finset.sum_attach (T.neighborFinset i)]
      exact (Equiv.sum_comp e (fun j : T.neighborFinset i =>
        ∏ k ∈ (T.neighborFinset i).erase j.1, oddWeight (branchMass T η i k))).symm
    rw [hsum_sub, Fin.sum_univ_four]
    have herase : ∀ r : Fin 4,
        (∏ k ∈ (T.neighborFinset i).erase (e r).1, oddWeight (branchMass T η i k)) =
          ∏ s ∈ Finset.univ.erase r, oddWeight (branchMass T η i (e s).1) := by
      intro r
      refine Finset.prod_bij (fun k _ => e.symm ⟨k, by
        have := Finset.mem_of_mem_erase ‹_›; exact this⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase] at hk ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have := congrArg e hEq
        simp at this
        exact hk.1 (congrArg Subtype.val this)
      · intro k₁ hk₁ k₂ hk₂ hEq
        have := congrArg (fun s => (e s).1) hEq
        simpa using this
      · intro s hs
        refine ⟨(e s).1, Finset.mem_erase.mpr ⟨?_, (e s).2⟩, by simp⟩
        intro hEq
        have : e s = e r := Subtype.ext hEq
        exact (Finset.mem_erase.mp hs).1 (e.injective this)
      · intro k hk; simp
    rw [herase 0, herase 1, herase 2, herase 3]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp [Finset.prod_insert, Finset.prod_singleton]
    ring
  rw [hform e₁, hform e₂]

/-- Subtree inverse-determinant bound: for any directed edge `(u, v)` with `branchMass T η u v ≤ 1/2`,
`∑_{i ∈ branchSet u v, deg i = 4} (det A_i)⁻¹ ≤ (branchMass T η u v)^2 / 12`. -/
lemma subtree_det_inv_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsDegFourTree T) {η : V → ℝ}
    (hη : IsPosLeafProb T η)
    (e : ∀ i : V, T.degree i = 4 → (Fin 4 ≃ T.neighborFinset i)) :
    ∀ {u v : V}, T.Adj u v → branchMass T η u v ≤ 1 / 2 →
      (∑ i : {w : V // T.degree w = 4},
        if i.1 ∈ branchSet T u v then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) ≤
        (branchMass T η u v) ^ 2 / 12 := by
  suffices ∀ n : ℕ, ∀ (u v : V), T.Adj u v → (branchSet T u v).card = n →
      branchMass T η u v ≤ 1 / 2 →
      (∑ i : {w : V // T.degree w = 4},
        if i.1 ∈ branchSet T u v then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) ≤
        (branchMass T η u v) ^ 2 / 12 by
    intro u v huv hm; exact this _ u v huv rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v huv hcard hm
    by_cases hdeg1 : T.degree v = 1
    · rw [branchSet_leaf hT.1 huv hdeg1]
      have h0 : (∑ i : {w : V // T.degree w = 4},
          if i.1 ∈ ({v} : Finset V) then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]
        intro hmem
        rw [Finset.mem_singleton] at hmem
        have := i.2
        rw [hmem, hdeg1] at this
        omega
      rw [h0]
      positivity
    · -- `v` is interior (`deg v ∈ {2, 3, 4}`), split `branchSet T u v` into `{v}` and child branches
      let C := (T.neighborFinset v).erase u
      have hsplit := branchSet_split hT.1 huv
      have hmsplit := branchMass_split hT.1 hη huv hdeg1
      -- Helper to split the sum over `branchSet T u v` into `v`'s term + sum over `w ∈ C`
      have hsum_split :
          (∑ i : {w : V // T.degree w = 4},
            if i.1 ∈ branchSet T u v then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) =
          (if hv4 : T.degree v = 4 then (Matrix.det (vertexMatrix T η v (e v hv4)))⁻¹ else 0) +
          ∑ w ∈ C, ∑ i : {z : V // T.degree z = 4},
            if i.1 ∈ branchSet T v w then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0 := by
        rw [Finset.sum_comm]
        have hpoint : ∀ i : {w : V // T.degree w = 4},
            (if i.1 ∈ branchSet T u v then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) =
            (if i.1 = v then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) +
            ∑ w ∈ C, if i.1 ∈ branchSet T v w then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0 := by
          intro i
          by_cases hiv : i.1 = v
          · have hv_mem : i.1 ∈ branchSet T u v := hiv ▸ mem_branchSet_self T u v
            rw [if_pos hv_mem, if_pos hiv]
            have h0 : ∑ w ∈ C, (if i.1 ∈ branchSet T v w then
                (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun w hw => ?_
              rw [if_neg]
              rw [hiv]
              exact not_mem_branchSet_other hT.1 ((SimpleGraph.mem_neighborFinset T v w).mp (Finset.mem_erase.mp hw).2)
            rw [h0, add_zero]
          · rw [if_neg hiv, zero_add]
            by_cases hmem : i.1 ∈ branchSet T u v
            · rw [if_pos hmem]
              rw [hsplit, Finset.mem_insert] at hmem
              have hbi : i.1 ∈ C.biUnion (fun w => branchSet T v w) := hmem.resolve_left hiv
              obtain ⟨w₀, hw₀, hiw₀⟩ := Finset.mem_biUnion.mp hbi
              rw [Finset.sum_eq_single w₀]
              · rw [if_pos hiw₀]
              · intro w hw hne
                rw [if_neg]
                intro hiw
                have hdj := branchSet_neighbors_disjoint hT.1
                  ((SimpleGraph.mem_neighborFinset T v w₀).mp (Finset.mem_erase.mp hw₀).2)
                  ((SimpleGraph.mem_neighborFinset T v w).mp (Finset.mem_erase.mp hw).2) hne.symm
                exact Finset.disjoint_left.mp hdj hiw₀ hiw
              · intro hnot; exact absurd hw₀ hnot
            · rw [if_neg hmem]
              symm
              refine Finset.sum_eq_zero fun w hw => ?_
              rw [if_neg]
              intro hiw
              apply hmem
              rw [hsplit]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hw, hiw⟩)
        rw [Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_add_distrib]
        congr 1
        by_cases hv4 : T.degree v = 4
        · rw [dif_pos hv4]
          rw [Finset.sum_eq_single ⟨v, hv4⟩]
          · simp
          · intro j _ hne; rw [if_neg]; exact fun h => hne (Subtype.ext h)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg hv4]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]
          intro h; exact hv4 (h ▸ j.2)
      rw [hsum_split]
      -- Apply IH to each child `w ∈ C`
      have hchild_ih : ∀ w ∈ C,
          (∑ i : {z : V // T.degree z = 4},
            if i.1 ∈ branchSet T v w then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) ≤
            (branchMass T η v w) ^ 2 / 12 := by
        intro w hw
        have hw' := Finset.mem_erase.mp hw
        have hvw : T.Adj v w := (SimpleGraph.mem_neighborFinset T v w).mp hw'.2
        have hlt : (branchSet T v w).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (branchSet_ssubset_of_adj hT.1 huv hvw hw'.1)
        have hmw_le : branchMass T η v w ≤ 1 / 2 := by
          have hsub : branchMass T η v w ≤ branchMass T η u v := by
            rw [hmsplit]
            exact Finset.single_le_sum (fun z hz => le_of_lt (branchMass_pos hT.1 hη
              ((SimpleGraph.mem_neighborFinset T v z).mp (Finset.mem_erase.mp hz).2))) hw
          linarith
        exact ih _ hlt v w hvw rfl hmw_le
      have hsum_ih : (∑ w ∈ C, ∑ i : {z : V // T.degree z = 4},
          if i.1 ∈ branchSet T v w then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) ≤
          ∑ w ∈ C, (branchMass T η v w) ^ 2 / 12 :=
        Finset.sum_le_sum hchild_ih
      by_cases hv4 : T.degree v = 4
      · rw [dif_pos hv4]
        have hC_card : C.card = 3 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T v u).mpr huv.symm),
            SimpleGraph.card_neighborFinset_eq_degree, hv4]
        obtain ⟨w₁, w₂, w₃, h12, h13, h23, hC_eq⟩ := Finset.card_eq_three.mp hC_card
        have hw₁ : w₁ ∈ C := by rw [hC_eq]; simp
        have hw₂ : w₂ ∈ C := by rw [hC_eq]; simp
        have hw₃ : w₃ ∈ C := by rw [hC_eq]; simp
        have hvw₁ : T.Adj v w₁ := (SimpleGraph.mem_neighborFinset T v w₁).mp (Finset.mem_erase.mp hw₁).2
        have hvw₂ : T.Adj v w₂ := (SimpleGraph.mem_neighborFinset T v w₂).mp (Finset.mem_erase.mp hw₂).2
        have hvw₃ : T.Adj v w₃ := (SimpleGraph.mem_neighborFinset T v w₃).mp (Finset.mem_erase.mp hw₃).2
        have hwu₁ : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
        have hwu₂ : w₂ ≠ u := (Finset.mem_erase.mp hw₂).1
        have hwu₃ : w₃ ≠ u := (Finset.mem_erase.mp hw₃).1
        -- Build explicit equivalence `e' : Fin 4 ≃ T.neighborFinset v` mapping `0,1,2,3 ↦ w₁,w₂,w₃,u`
        have hN_eq : T.neighborFinset v = {w₁, w₂, w₃, u} := by
          have : T.neighborFinset v = insert u C :=
            (Finset.insert_erase ((SimpleGraph.mem_neighborFinset T v u).mpr huv.symm)).symm
          rw [this, hC_eq]
          ext x; simp; tauto
        let e' : Fin 4 ≃ T.neighborFinset v :=
          { toFun := fun r => match r with
              | 0 => ⟨w₁, (SimpleGraph.mem_neighborFinset T v w₁).mpr hvw₁⟩
              | 1 => ⟨w₂, (SimpleGraph.mem_neighborFinset T v w₂).mpr hvw₂⟩
              | 2 => ⟨w₃, (SimpleGraph.mem_neighborFinset T v w₃).mpr hvw₃⟩
              | 3 => ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr huv.symm⟩
            invFun := fun x =>
              if x.1 = w₁ then 0
              else if x.1 = w₂ then 1
              else if x.1 = w₃ then 2
              else 3
            left_inv := by
              intro r
              fin_cases r <;> simp [h12, h13, h23, h12.symm, h13.symm, h23.symm,
                hwu₁.symm, hwu₂.symm, hwu₃.symm]
            right_inv := by
              intro ⟨x, hx⟩
              rw [hN_eq] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · simp
              · simp [h12.symm]
              · simp [h13.symm, h23.symm]
              · simp [hwu₁.symm, hwu₂.symm, hwu₃.symm] }
        rw [det_vertexMatrix_eq_of_equiv T η v (e v hv4) e', det_vertexMatrix_eq]
        simp only [e', Equiv.coe_fn_mk]
        set a := branchMass T η v w₁
        set b := branchMass T η v w₂
        set c := branchMass T η v w₃
        have hm_eq : branchMass T η u v = a + b + c := by
          rw [hmsplit]
          change ∑ w ∈ C, branchMass T η v w = a + b + c
          rw [hC_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
          dsimp only [a, b, c]; ring
        have hvu_eq : branchMass T η v u = 1 - (a + b + c) := by
          linarith [branchMass_add_symm hT.1 hη huv, hm_eq]
        rw [hvu_eq]
        have hbell := tree_bellman_bound (branchMass_pos hT.1 hη hvw₁)
          (branchMass_pos hT.1 hη hvw₂) (branchMass_pos hT.1 hη hvw₃) (by linarith)
        have hsum_sq : ∑ w ∈ C, (branchMass T η v w) ^ 2 / 12 = (a ^ 2 + b ^ 2 + c ^ 2) / 12 := by
          rw [hC_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
        rw [hm_eq]
        linarith [hbell.2]
      · rw [dif_neg hv4, zero_add]
        -- `∑ w ∈ C, m_w^2 ≤ (∑ w ∈ C, m_w)^2` since all `m_w ≥ 0`
        have hnn : ∀ w ∈ C, 0 ≤ branchMass T η v w := fun w hw =>
          le_of_lt (branchMass_pos hT.1 hη ((SimpleGraph.mem_neighborFinset T v w).mp (Finset.mem_erase.mp hw).2))
        have hsq_le : ∑ w ∈ C, (branchMass T η v w) ^ 2 ≤ (∑ w ∈ C, branchMass T η v w) ^ 2 := by
          have hgen : ∀ (s : Finset V), (∀ w ∈ s, 0 ≤ branchMass T η v w) →
              ∑ w ∈ s, (branchMass T η v w) ^ 2 ≤ (∑ w ∈ s, branchMass T η v w) ^ 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert w s hws ihs =>
              intro hs_nn
              rw [Finset.sum_insert hws, Finset.sum_insert hws, add_sq]
              have hw0 : 0 ≤ branchMass T η v w := hs_nn w (Finset.mem_insert_self _ _)
              have hs0 : 0 ≤ ∑ z ∈ s, branchMass T η v z :=
                Finset.sum_nonneg fun z hz => hs_nn z (Finset.mem_insert_of_mem hz)
              have ihs' := ihs (fun z hz => hs_nn z (Finset.mem_insert_of_mem hz))
              nlinarith
          exact hgen C hnn
        have hdiv_le : ∑ w ∈ C, (branchMass T η v w) ^ 2 / 12 ≤ (branchMass T η u v) ^ 2 / 12 := by
          rw [← Finset.sum_div, hmsplit]
          exact div_le_div_of_nonneg_right hsq_le (by norm_num)
        linarith

/-- Existence of a centroid vertex for `η` in a finite tree `T`. -/
lemma exists_centroid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsDegFourTree T) {η : V → ℝ}
    (hη : IsPosLeafProb T η) :
    ∃ i₀ : V, ∀ j ∈ T.neighborFinset i₀, branchMass T η i₀ j ≤ 1 / 2 := by
  let S : Finset (V × V) := Finset.univ.filter (fun p => T.Adj p.1 p.2 ∧ 1 / 2 < branchMass T η p.1 p.2)
  by_cases hS : S.Nonempty
  · obtain ⟨⟨u, v⟩, huv_mem, hmin⟩ := S.exists_min_image (fun p => (branchSet T p.1 p.2).card) hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
    refine ⟨v, fun j hj => ?_⟩
    rw [SimpleGraph.mem_neighborFinset] at hj
    by_cases hju : j = u
    · subst hju
      linarith [branchMass_add_symm hT.1 hη huv_mem.1]
    · by_contra hgt
      push Not at hgt
      have hj_mem : (v, j) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj, hgt⟩
      have hle : (branchSet T u v).card ≤ (branchSet T v j).card := hmin (v, j) hj_mem
      have hlt := Finset.card_lt_card (branchSet_ssubset_of_adj hT.1 huv_mem.1 hj hju)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hne : Nonempty V := hT.1.connected.nonempty
    obtain ⟨v₀⟩ := hne
    refine ⟨v₀, fun j hj => ?_⟩
    by_contra hgt
    push Not at hgt
    have : (v₀, j) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(SimpleGraph.mem_neighborFinset T v₀ j).mp hj, hgt⟩
    rw [hS] at this
    exact Finset.notMem_empty _ this

/-- Polynomial positivity on `[0, 1/3]` for the centroid root lower bound. -/
lemma centroid_poly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    let S := 1 - u
    0 ≤ 4 * (4 * S - 3 * S ^ 2 + 4 * ((1 - S / 2) * (3 * S / 2 - 1))) -
      3 * (S * (2 - S) * (1 + S + (1 - S / 2) * (3 * S / 2 - 1))) := by
  intro S
  have hid : 4 * (4 * S - 3 * S ^ 2 + 4 * ((1 - S / 2) * (3 * S / 2 - 1))) -
      3 * (S * (2 - S) * (1 + S + (1 - S / 2) * (3 * S / 2 - 1))) =
      ((5 - 45 * u ^ 2) + 3 * u * (6 - 5 * u - 6 * u ^ 2 - 3 * u ^ 3)) / 4 := by
    dsimp only [S]; ring
  rw [hid]
  have hu2 : u ^ 2 ≤ 1 / 9 := by
    have : 1 / 9 - u ^ 2 = (1 / 3 - u) * (1 / 3 + u) := by ring
    have : 0 ≤ (1 / 3 - u) * (1 / 3 + u) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hu3 : u ^ 3 ≤ 1 / 27 := by
    have : u ^ 3 = u ^ 2 * u := by ring
    rw [this]
    exact le_trans (mul_le_mul hu2 hu1 hu0 (by norm_num)) (by norm_num)
  have h1 : 0 ≤ 5 - 45 * u ^ 2 := by linarith
  have h2 : 0 ≤ 6 - 5 * u - 6 * u ^ 2 - 3 * u ^ 3 := by linarith
  have h3 : 0 ≤ 3 * u * (6 - 5 * u - 6 * u ^ 2 - 3 * u ^ 3) := mul_nonneg (by linarith) h2
  linarith

/-- Ordered 4-variable centroid lower bound: for `0 ≤ b₄ ≤ b₃ ≤ b₂ ≤ b₁ < 1` summing to `2`,
`3/4 ≤ (∑ b_r (1 - b_r)) * e_3(u(b_1), ..., u(b_4))`. -/
lemma centroid_ordered_bound {b₁ b₂ b₃ b₄ : ℝ}
    (hb4 : 0 ≤ b₄) (h43 : b₄ ≤ b₃) (h32 : b₃ ≤ b₂) (h21 : b₂ ≤ b₁) (hb1 : b₁ < 1)
    (hbsum : b₁ + b₂ + b₃ + b₄ = 2) :
    let u : ℝ → ℝ := fun b => b / (1 - b ^ 2)
    (3 : ℝ) / 4 ≤
      (b₁ * (1 - b₁) + b₂ * (1 - b₂) + b₃ * (1 - b₃) + b₄ * (1 - b₄)) *
      (u b₂ * u b₃ * u b₄ + u b₁ * u b₃ * u b₄ + u b₁ * u b₂ * u b₄ + u b₁ * u b₂ * u b₃) := by
  intro u
  set c₁ := 1 - b₁
  set c₂ := 1 - b₂
  set S := c₁ + c₂
  set p := c₁ * c₂
  set q := b₃ * b₄
  have hc1_pos : 0 < c₁ := by linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hp_pos : 0 < p := mul_pos hc1_pos hc2_pos
  have hS_pos : 0 < S := add_pos hc1_pos hc2_pos
  have hS_eq : b₃ + b₄ = S := by dsimp only [S, c₁, c₂]; linarith
  have hS_le1 : S ≤ 1 := by dsimp only [S, c₁, c₂]; linarith
  have hp_le : p ≤ S ^ 2 / 4 := by
    dsimp only [p, S]; nlinarith [sq_nonneg (c₁ - c₂)]
  have hq_nonneg : 0 ≤ q := mul_nonneg (by linarith) hb4
  have hq_le : q ≤ S ^ 2 / 4 := by
    dsimp only [q]; nlinarith [sq_nonneg (b₃ - b₄)]
  have h1b1 : 0 < 1 - b₁ ^ 2 := by
    have : 1 - b₁ ^ 2 = (1 - b₁) * (1 + b₁) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have h1b2 : 0 < 1 - b₂ ^ 2 := by
    have : 1 - b₂ ^ 2 = (1 - b₂) * (1 + b₂) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have h1b3 : 0 < 1 - b₃ ^ 2 := by
    have : 1 - b₃ ^ 2 = (1 - b₃) * (1 + b₃) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have h1b4 : 0 < 1 - b₄ ^ 2 := by
    have : 1 - b₄ ^ 2 = (1 - b₄) * (1 + b₄) := by ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have h42Sp : 0 < 4 - 2 * S + p := by linarith
  have h1qS1 : 0 < 1 - S + q := by
    have : 1 - S + q = (1 - b₃) * (1 - b₄) := by
      have hb34 : b₄ = S - b₃ := by linarith
      dsimp only [q]; rw [hb34]; ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  have h1qS2 : 0 < 1 + S + q := by linarith
  have hsum_b : b₁ * (1 - b₁) + b₂ * (1 - b₂) + b₃ * (1 - b₃) + b₄ * (1 - b₄) =
      2 * (S * (1 - S) + q + p) := by
    have hb1_eq : b₁ = 1 - c₁ := by dsimp only [c₁]; ring
    have hb2_eq : b₂ = 1 - c₂ := by dsimp only [c₂]; ring
    have hb4_eq : b₄ = c₁ + c₂ - b₃ := by dsimp only [c₁, c₂]; linarith
    dsimp only [S, p, q]
    rw [hb1_eq, hb2_eq, hb4_eq]; ring
  have hprod_id :
      u b₂ * u b₃ * u b₄ + u b₁ * u b₃ * u b₄ + u b₁ * u b₂ * u b₄ + u b₁ * u b₂ * u b₃ =
      (S * (1 - S) + q * S + p * (S - 2 * q)) /
        (p * (4 - 2 * S + p) * ((1 - S + q) * (1 + S + q))) := by
    have h12 : (1 - b₁ ^ 2) * (1 - b₂ ^ 2) = p * (4 - 2 * S + p) := by
      dsimp only [p, S, c₁, c₂]; ring
    have h34 : (1 - b₃ ^ 2) * (1 - b₄ ^ 2) = (1 - S + q) * (1 + S + q) := by
      have hb4_eq : b₄ = S - b₃ := by linarith
      dsimp only [q]; rw [hb4_eq]; ring
    have hnum : b₂ * b₃ * b₄ * (1 - b₁ ^ 2) + b₁ * b₃ * b₄ * (1 - b₂ ^ 2) +
        b₁ * b₂ * b₄ * (1 - b₃ ^ 2) + b₁ * b₂ * b₃ * (1 - b₄ ^ 2) =
        S * (1 - S) + q * S + p * (S - 2 * q) := by
      have hb1_eq : b₁ = 1 - c₁ := by dsimp only [c₁]; ring
      have hb2_eq : b₂ = 1 - c₂ := by dsimp only [c₂]; ring
      have h34_sum : b₃ + b₄ = c₁ + c₂ := by dsimp only [c₁, c₂]; linarith
      dsimp only [S, p]
      calc b₂ * b₃ * b₄ * (1 - b₁ ^ 2) + b₁ * b₃ * b₄ * (1 - b₂ ^ 2) +
            b₁ * b₂ * b₄ * (1 - b₃ ^ 2) + b₁ * b₂ * b₃ * (1 - b₄ ^ 2)
          = q * (b₂ * (1 - b₁ ^ 2) + b₁ * (1 - b₂ ^ 2)) +
            b₁ * b₂ * ((b₃ + b₄) - q * (b₃ + b₄)) := by dsimp only [q]; ring
        _ = q * ((1 - c₂) * (1 - (1 - c₁) ^ 2) + (1 - c₁) * (1 - (1 - c₂) ^ 2)) +
            (1 - c₁) * (1 - c₂) * ((c₁ + c₂) - q * (c₁ + c₂)) := by
              rw [hb1_eq, hb2_eq, h34_sum]
        _ = (c₁ + c₂) * (1 - (c₁ + c₂)) + q * (c₁ + c₂) + c₁ * c₂ * ((c₁ + c₂) - 2 * q) := by
              ring
    dsimp only [u]
    have h1b1' : 1 - b₁ ^ 2 ≠ 0 := ne_of_gt h1b1
    have h1b2' : 1 - b₂ ^ 2 ≠ 0 := ne_of_gt h1b2
    have h1b3' : 1 - b₃ ^ 2 ≠ 0 := ne_of_gt h1b3
    have h1b4' : 1 - b₄ ^ 2 ≠ 0 := ne_of_gt h1b4
    have hden_eq : (1 - b₁ ^ 2) * (1 - b₂ ^ 2) * ((1 - b₃ ^ 2) * (1 - b₄ ^ 2)) =
        p * (4 - 2 * S + p) * ((1 - S + q) * (1 + S + q)) := by rw [h12, h34]
    rw [← hden_eq, ← hnum]
    field_simp
  rw [hsum_b, hprod_id]
  have hfac1 : (4 * S - 3 * S ^ 2 + 4 * q) * 2 / S ^ 2 ≤ 2 * (S * (1 - S) + q + p) / p := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hS_pos) hp_pos]
    have hdiff : 2 * (S * (1 - S) + q + p) * S ^ 2 - (4 * S - 3 * S ^ 2 + 4 * q) * 2 * p =
        2 * (S * (1 - S) + q) * (S ^ 2 - 4 * p) := by ring
    have h1 : 0 ≤ S * (1 - S) + q := add_nonneg (mul_nonneg (le_of_lt hS_pos) (by linarith)) hq_nonneg
    have h2 : 0 ≤ S ^ 2 - 4 * p := by linarith
    have h3 : 0 ≤ 2 * (S * (1 - S) + q) * (S ^ 2 - 4 * p) := by positivity
    linarith
  have hfac2 : S * (1 - S + q) / ((4 - 2 * S) * ((1 - S + q) * (1 + S + q))) ≤
      (S * (1 - S) + q * S + p * (S - 2 * q)) /
        ((4 - 2 * S + p) * ((1 - S + q) * (1 + S + q))) := by
    have h42S : 0 < 4 - 2 * S := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (S * (1 - S) + q * S + p * (S - 2 * q)) * (4 - 2 * S) -
        S * (1 - S + q) * (4 - 2 * S + p) =
        p * ((S - 2 * q) * (4 - 2 * S) - S * (1 - S + q)) := by ring
    have hcoeff : 0 ≤ (S - 2 * q) * (4 - 2 * S) - S * (1 - S + q) := by
      have : (S - 2 * q) * (4 - 2 * S) - S * (1 - S + q) =
          3 * S * (1 - S / 2) ^ 2 + (S ^ 2 / 4 - q) * (8 - 3 * S) := by ring
      have : 0 ≤ (S ^ 2 / 4 - q) * (8 - 3 * S) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ 3 * S * (1 - S / 2) ^ 2 := by positivity
      linarith
    have hinner : 0 ≤ (S * (1 - S) + q * S + p * (S - 2 * q)) * (4 - 2 * S) -
        S * (1 - S + q) * (4 - 2 * S + p) := by
      rw [hdiff]; exact mul_nonneg (le_of_lt hp_pos) hcoeff
    have hpos_m : 0 < (1 - S + q) * (1 + S + q) := mul_pos h1qS1 h1qS2
    have hprod_le := mul_le_mul_of_nonneg_right (sub_nonneg.mp hinner) (le_of_lt hpos_m)
    linarith
  have hprod_ge : (4 * S - 3 * S ^ 2 + 4 * q) / (S * (2 - S) * (1 + S + q)) ≤
      2 * (S * (1 - S) + q + p) *
        ((S * (1 - S) + q * S + p * (S - 2 * q)) /
          (p * (4 - 2 * S + p) * ((1 - S + q) * (1 + S + q)))) := by
    have hlhs_eq : (4 * S - 3 * S ^ 2 + 4 * q) / (S * (2 - S) * (1 + S + q)) =
        ((4 * S - 3 * S ^ 2 + 4 * q) * 2 / S ^ 2) *
        (S * (1 - S + q) / ((4 - 2 * S) * ((1 - S + q) * (1 + S + q)))) := by
      have h2S : 0 < 2 - S := by linarith
      have h42S : 0 < 4 - 2 * S := by linarith
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hrhs_eq : 2 * (S * (1 - S) + q + p) *
        ((S * (1 - S) + q * S + p * (S - 2 * q)) /
          (p * (4 - 2 * S + p) * ((1 - S + q) * (1 + S + q)))) =
        (2 * (S * (1 - S) + q + p) / p) *
        ((S * (1 - S) + q * S + p * (S - 2 * q)) /
          ((4 - 2 * S + p) * ((1 - S + q) * (1 + S + q)))) := by
      rw [div_mul_div_comm, mul_div_assoc]
      congr 1; ring
    rw [hlhs_eq, hrhs_eq]
    have hnonneg1 : 0 ≤ (4 * S - 3 * S ^ 2 + 4 * q) * 2 / S ^ 2 := by
      have : 0 ≤ 4 * S - 3 * S ^ 2 + 4 * q := by
        have : 4 * S - 3 * S ^ 2 = S * (4 - 3 * S) := by ring
        have : 0 ≤ S * (4 - 3 * S) := mul_nonneg (le_of_lt hS_pos) (by linarith)
        linarith
      positivity
    have hnonneg2 : 0 ≤ S * (1 - S + q) / ((4 - 2 * S) * ((1 - S + q) * (1 + S + q))) := by
      have : 0 < 4 - 2 * S := by linarith
      positivity
    exact mul_le_mul hfac1 hfac2 hnonneg2 (le_trans hnonneg1 hfac1)
  have hL_ge : (3 : ℝ) / 4 ≤ (4 * S - 3 * S ^ 2 + 4 * q) / (S * (2 - S) * (1 + S + q)) := by
    have hdenL : 0 < S * (2 - S) * (1 + S + q) := by
      have : 0 < 2 - S := by linarith
      positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hdenL]
    have hq_coeff : 0 ≤ 16 - 6 * S + 3 * S ^ 2 := by
      have : 16 - 6 * S + 3 * S ^ 2 = 13 + 3 * (S - 1) ^ 2 := by ring
      have : 0 ≤ 3 * (S - 1) ^ 2 := by positivity
      linarith
    by_cases hS23 : S ≤ 2 / 3
    · have hS_part : 0 ≤ 10 - 15 * S + 3 * S ^ 2 := by
        have : 10 - 15 * S + 3 * S ^ 2 = 15 * (2 / 3 - S) + 3 * S ^ 2 := by ring
        have : 0 ≤ 15 * (2 / 3 - S) := by linarith
        have : 0 ≤ 3 * S ^ 2 := by positivity
        linarith
      have hdiff_id : (4 * S - 3 * S ^ 2 + 4 * q) * 4 - 3 * (S * (2 - S) * (1 + S + q)) =
          S * (10 - 15 * S + 3 * S ^ 2) + q * (16 - 6 * S + 3 * S ^ 2) := by ring
      have h1 : 0 ≤ S * (10 - 15 * S + 3 * S ^ 2) := mul_nonneg (le_of_lt hS_pos) hS_part
      have h2 : 0 ≤ q * (16 - 6 * S + 3 * S ^ 2) := mul_nonneg hq_nonneg hq_coeff
      linarith
    · have hc2_ge : S / 2 ≤ c₂ := by dsimp only [S, c₁, c₂]; linarith
      have hb3_le : b₃ ≤ 1 - S / 2 := by dsimp only [c₂] at hc2_ge; linarith
      have hb4_ge : 3 * S / 2 - 1 ≤ b₄ := by linarith
      have hq_lb : (1 - S / 2) * (3 * S / 2 - 1) ≤ q := by
        have hb4_eq : b₄ = S - b₃ := by linarith
        have hid : q - (1 - S / 2) * (3 * S / 2 - 1) =
            (1 - S / 2 - b₃) * (b₃ - (3 * S / 2 - 1)) := by
          dsimp only [q]; rw [hb4_eq]; ring
        have h1 : 0 ≤ 1 - S / 2 - b₃ := by linarith
        have h2 : 0 ≤ b₃ - (3 * S / 2 - 1) := by linarith
        have h3 : 0 ≤ (1 - S / 2 - b₃) * (b₃ - (3 * S / 2 - 1)) := mul_nonneg h1 h2
        linarith
      have hval : 0 ≤ 4 * (4 * S - 3 * S ^ 2 + 4 * ((1 - S / 2) * (3 * S / 2 - 1))) -
          3 * (S * (2 - S) * (1 + S + (1 - S / 2) * (3 * S / 2 - 1))) := by
        have h := centroid_poly_nonneg (u := 1 - S) (by linarith) (by linarith)
        have hSeq : 1 - (1 - S) = S := by ring
        dsimp only at h
        rw [hSeq] at h
        exact h
      have hdiff_q : ((4 * S - 3 * S ^ 2 + 4 * q) * 4 - 3 * (S * (2 - S) * (1 + S + q))) -
          (4 * (4 * S - 3 * S ^ 2 + 4 * ((1 - S / 2) * (3 * S / 2 - 1))) -
           3 * (S * (2 - S) * (1 + S + (1 - S / 2) * (3 * S / 2 - 1)))) =
          (q - (1 - S / 2) * (3 * S / 2 - 1)) * (16 - 6 * S + 3 * S ^ 2) := by ring
      have hq_inc : 0 ≤ (q - (1 - S / 2) * (3 * S / 2 - 1)) * (16 - 6 * S + 3 * S ^ 2) :=
        mul_nonneg (by linarith) hq_coeff
      linarith
  exact le_trans hL_ge hprod_ge

/-- Centroid root inequality (`ip:eq:tree-centroid`, `proj_lift.tex:343–370`):
for `m_r ∈ (0, 1/2]` summing to `1`, `(det A_{i₀})⁻¹ ≤ (1 - 2 ∑ m_r^2) / 24`. -/
lemma centroid_root_bound {m₁ m₂ m₃ m₄ : ℝ}
    (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < m₃) (h4 : 0 < m₄)
    (h1h : m₁ ≤ 1 / 2) (h2h : m₂ ≤ 1 / 2) (h3h : m₃ ≤ 1 / 2) (h4h : m₄ ≤ 1 / 2)
    (hsum : m₁ + m₂ + m₃ + m₄ = 1) :
    let detM := oddWeight m₁ * oddWeight m₂ * oddWeight m₃ +
      oddWeight m₁ * oddWeight m₂ * oddWeight m₄ +
      oddWeight m₁ * oddWeight m₃ * oddWeight m₄ +
      oddWeight m₂ * oddWeight m₃ * oddWeight m₄
    detM⁻¹ ≤ (1 - 2 * (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + m₄ ^ 2)) / 24 := by
  -- Reduce arbitrary `(m₁, m₂, m₃, m₄)` to ordered `b₁ ≥ b₂ ≥ b₃ ≥ b₄` via a 5-swap sorting network.
  intro detM
  have hsymm_b : ∀ (a₁ a₂ a₃ a₄ : ℝ),
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ →
      a₁ < 1 → a₂ < 1 → a₃ < 1 → a₄ < 1 →
      a₁ + a₂ + a₃ + a₄ = 2 →
      let u : ℝ → ℝ := fun b => b / (1 - b ^ 2)
      (3 : ℝ) / 4 ≤
        (a₁ * (1 - a₁) + a₂ * (1 - a₂) + a₃ * (1 - a₃) + a₄ * (1 - a₄)) *
        (u a₂ * u a₃ * u a₄ + u a₁ * u a₃ * u a₄ + u a₁ * u a₂ * u a₄ + u a₁ * u a₂ * u a₃) := by
    intro a₁ a₂ a₃ a₄ h01 h02 h03 h04 h11 h12 h13 h14 hsum_a u
    -- Sort 4 numbers with 5 compare-swaps: (1,2), (3,4), (1,3), (2,4), (2,3)
    have hstep1 : ∃ x₁ x₂ x₃ x₄ : ℝ,
        0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ 0 ≤ x₄ ∧
        x₁ < 1 ∧ x₂ < 1 ∧ x₃ < 1 ∧ x₄ < 1 ∧
        x₁ + x₂ + x₃ + x₄ = 2 ∧
        x₂ ≤ x₁ ∧ x₄ ≤ x₃ ∧
        (x₁ * (1 - x₁) + x₂ * (1 - x₂) + x₃ * (1 - x₃) + x₄ * (1 - x₄)) *
          (u x₂ * u x₃ * u x₄ + u x₁ * u x₃ * u x₄ + u x₁ * u x₂ * u x₄ + u x₁ * u x₂ * u x₃) =
        (a₁ * (1 - a₁) + a₂ * (1 - a₂) + a₃ * (1 - a₃) + a₄ * (1 - a₄)) *
          (u a₂ * u a₃ * u a₄ + u a₁ * u a₃ * u a₄ + u a₁ * u a₂ * u a₄ + u a₁ * u a₂ * u a₃) := by
      rcases le_total a₂ a₁ with h12' | h21' <;> rcases le_total a₄ a₃ with h34' | h43'
      · exact ⟨a₁, a₂, a₃, a₄, h01, h02, h03, h04, h11, h12, h13, h14, hsum_a, h12', h34', rfl⟩
      · exact ⟨a₁, a₂, a₄, a₃, h01, h02, h04, h03, h11, h12, h14, h13, by linarith, h12', h43', by ring⟩
      · exact ⟨a₂, a₁, a₃, a₄, h02, h01, h03, h04, h12, h11, h13, h14, by linarith, h21', h34', by ring⟩
      · exact ⟨a₂, a₁, a₄, a₃, h02, h01, h04, h03, h12, h11, h14, h13, by linarith, h21', h43', by ring⟩
    obtain ⟨x₁, x₂, x₃, x₄, hx01, hx02, hx03, hx04, hx11, hx12, hx13, hx14, hxsum, hx21, hx43, heq1⟩ := hstep1
    rw [← heq1]
    have hstep2 : ∃ y₁ y₂ y₃ y₄ : ℝ,
        0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ y₃ ∧ 0 ≤ y₄ ∧
        y₁ < 1 ∧ y₂ < 1 ∧ y₃ < 1 ∧ y₄ < 1 ∧
        y₁ + y₂ + y₃ + y₄ = 2 ∧
        y₂ ≤ y₁ ∧ y₃ ≤ y₁ ∧ y₄ ≤ y₂ ∧ y₄ ≤ y₃ ∧
        (y₁ * (1 - y₁) + y₂ * (1 - y₂) + y₃ * (1 - y₃) + y₄ * (1 - y₄)) *
          (u y₂ * u y₃ * u y₄ + u y₁ * u y₃ * u y₄ + u y₁ * u y₂ * u y₄ + u y₁ * u y₂ * u y₃) =
        (x₁ * (1 - x₁) + x₂ * (1 - x₂) + x₃ * (1 - x₃) + x₄ * (1 - x₄)) *
          (u x₂ * u x₃ * u x₄ + u x₁ * u x₃ * u x₄ + u x₁ * u x₂ * u x₄ + u x₁ * u x₂ * u x₃) := by
      rcases le_total x₃ x₁ with h31 | h13 <;> rcases le_total x₄ x₂ with h42 | h24
      · exact ⟨x₁, x₂, x₃, x₄, hx01, hx02, hx03, hx04, hx11, hx12, hx13, hx14, hxsum,
          hx21, h31, h42, hx43, rfl⟩
      · exact ⟨x₁, x₄, x₃, x₂, hx01, hx04, hx03, hx02, hx11, hx14, hx13, hx12, by linarith,
          le_trans hx43 h31, h31, h24, le_trans h24 hx43, by ring⟩
      · exact ⟨x₃, x₂, x₁, x₄, hx03, hx02, hx01, hx04, hx13, hx12, hx11, hx14, by linarith,
          le_trans hx21 h13, h13, h42, le_trans h42 hx21, by ring⟩
      · exact ⟨x₃, x₄, x₁, x₂, hx03, hx04, hx01, hx02, hx13, hx14, hx11, hx12, by linarith,
          hx43, h13, h24, hx21, by ring⟩
    obtain ⟨y₁, y₂, y₃, y₄, hy01, hy02, hy03, hy04, hy11, hy12, hy13, hy14, hysum,
      hy21, hy31, hy42, hy43, heq2⟩ := hstep2
    rw [← heq2]
    rcases le_total y₃ y₂ with h32 | h23
    · exact centroid_ordered_bound hy04 hy43 h32 hy21 hy11 hysum
    · have h := centroid_ordered_bound hy04 hy42 h23 hy31 hy11 (by linarith)
      convert h using 1; ring
  set b₁ := 1 - 2 * m₁
  set b₂ := 1 - 2 * m₂
  set b₃ := 1 - 2 * m₃
  set b₄ := 1 - 2 * m₄
  have hb01 : 0 ≤ b₁ := by linarith
  have hb02 : 0 ≤ b₂ := by linarith
  have hb03 : 0 ≤ b₃ := by linarith
  have hb04 : 0 ≤ b₄ := by linarith
  have hb11 : b₁ < 1 := by linarith
  have hb12 : b₂ < 1 := by linarith
  have hb13 : b₃ < 1 := by linarith
  have hb14 : b₄ < 1 := by linarith
  have hbsum : b₁ + b₂ + b₃ + b₄ = 2 := by dsimp only [b₁, b₂, b₃, b₄]; linarith
  have hP := hsymm_b b₁ b₂ b₃ b₄ hb01 hb02 hb03 hb04 hb11 hb12 hb13 hb14 hbsum
  have hfw : ∀ m : ℝ, 0 < m → m ≤ 1 / 2 → oddWeight m = 4 * ((1 - 2 * m) / (1 - (1 - 2 * m) ^ 2)) := by
    intro m hm0 hmhalf
    unfold oddWeight
    have h1 : m ≠ 0 := ne_of_gt hm0
    have h2 : 1 - m ≠ 0 := by linarith
    have h3 : 1 - (1 - 2 * m) ^ 2 = 4 * m * (1 - m) := by ring
    rw [h3]
    field_simp; ring
  have hdet_eq : detM = 64 * ((b₂ / (1 - b₂ ^ 2)) * (b₃ / (1 - b₃ ^ 2)) * (b₄ / (1 - b₄ ^ 2)) +
      (b₁ / (1 - b₁ ^ 2)) * (b₃ / (1 - b₃ ^ 2)) * (b₄ / (1 - b₄ ^ 2)) +
      (b₁ / (1 - b₁ ^ 2)) * (b₂ / (1 - b₂ ^ 2)) * (b₄ / (1 - b₄ ^ 2)) +
      (b₁ / (1 - b₁ ^ 2)) * (b₂ / (1 - b₂ ^ 2)) * (b₃ / (1 - b₃ ^ 2))) := by
    dsimp only [detM]
    rw [hfw m₁ h1 h1h, hfw m₂ h2 h2h, hfw m₃ h3 h3h, hfw m₄ h4 h4h]
    dsimp only [b₁, b₂, b₃, b₄]; ring
  have hsum_eq : 1 - 2 * (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + m₄ ^ 2) =
      (b₁ * (1 - b₁) + b₂ * (1 - b₂) + b₃ * (1 - b₃) + b₄ * (1 - b₄)) / 2 := by
    have hm4 : m₄ = 1 - m₁ - m₂ - m₃ := by linarith
    dsimp only [b₁, b₂, b₃, b₄]; rw [hm4]; ring
  have hdet_pos : 0 < detM := by
    -- Since all `m_r ≤ 1/2` and sum to 1 with `m_r > 0`, at least 3 have `m_r < 1/2`, so `oddWeight > 0`.
    have hf1 := oddWeight_nonneg h1 h1h
    have hf2 := oddWeight_nonneg h2 h2h
    have hf3 := oddWeight_nonneg h3 h3h
    have hf4 := oddWeight_nonneg h4 h4h
    by_cases hm1 : m₁ < 1 / 2
    · by_cases hm2 : m₂ < 1 / 2
      · by_cases hm3 : m₃ < 1 / 2
        · have : 0 < oddWeight m₁ * oddWeight m₂ * oddWeight m₃ :=
            mul_pos (mul_pos (oddWeight_pos h1 hm1) (oddWeight_pos h2 hm2)) (oddWeight_pos h3 hm3)
          dsimp only [detM]; linarith [mul_nonneg (mul_nonneg hf1 hf2) hf4,
            mul_nonneg (mul_nonneg hf1 hf3) hf4, mul_nonneg (mul_nonneg hf2 hf3) hf4]
        · have hm4 : m₄ < 1 / 2 := by linarith
          have : 0 < oddWeight m₁ * oddWeight m₂ * oddWeight m₄ :=
            mul_pos (mul_pos (oddWeight_pos h1 hm1) (oddWeight_pos h2 hm2)) (oddWeight_pos h4 hm4)
          dsimp only [detM]; linarith [mul_nonneg (mul_nonneg hf1 hf2) hf3,
            mul_nonneg (mul_nonneg hf1 hf3) hf4, mul_nonneg (mul_nonneg hf2 hf3) hf4]
      · have hm3 : m₃ < 1 / 2 := by linarith
        have hm4 : m₄ < 1 / 2 := by linarith
        have : 0 < oddWeight m₁ * oddWeight m₃ * oddWeight m₄ :=
          mul_pos (mul_pos (oddWeight_pos h1 hm1) (oddWeight_pos h3 hm3)) (oddWeight_pos h4 hm4)
        dsimp only [detM]; linarith [mul_nonneg (mul_nonneg hf1 hf2) hf3,
          mul_nonneg (mul_nonneg hf1 hf2) hf4, mul_nonneg (mul_nonneg hf2 hf3) hf4]
    · have hm2 : m₂ < 1 / 2 := by linarith
      have hm3 : m₃ < 1 / 2 := by linarith
      have hm4 : m₄ < 1 / 2 := by linarith
      have : 0 < oddWeight m₂ * oddWeight m₃ * oddWeight m₄ :=
        mul_pos (mul_pos (oddWeight_pos h2 hm2) (oddWeight_pos h3 hm3)) (oddWeight_pos h4 hm4)
      dsimp only [detM]; linarith [mul_nonneg (mul_nonneg hf1 hf2) hf3,
        mul_nonneg (mul_nonneg hf1 hf2) hf4, mul_nonneg (mul_nonneg hf1 hf3) hf4]
  rw [inv_le_iff_one_le_mul₀' hdet_pos]
  rw [hsum_eq, hdet_eq]
  linarith

/-- Full inverse-determinant budget (`ip:eq:tree-det-budget`): `∑_{deg=4} (det A_i)⁻¹ ≤ 1/24`. -/
lemma det_inv_budget_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsDegFourTree T) {η : V → ℝ}
    (hη : IsPosLeafProb T η)
    (e : ∀ i : V, T.degree i = 4 → (Fin 4 ≃ T.neighborFinset i)) :
    (∑ i : {v : V // T.degree v = 4}, (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹) ≤ 1 / 24 := by
  obtain ⟨i₀, hi₀⟩ := exists_centroid hT hη
  -- Split the sum into `i₀` (if `deg i₀ = 4`) plus the disjoint neighbor branches `branchSet T i₀ j`.
  have hsum_split :
      (∑ i : {v : V // T.degree v = 4}, (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹) =
      (if h4 : T.degree i₀ = 4 then (Matrix.det (vertexMatrix T η i₀ (e i₀ h4)))⁻¹ else 0) +
      ∑ j ∈ T.neighborFinset i₀, ∑ i : {v : V // T.degree v = 4},
        if i.1 ∈ branchSet T i₀ j then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0 := by
    rw [Finset.sum_comm]
    have hpoint : ∀ i : {v : V // T.degree v = 4},
        (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ =
        (if i.1 = i₀ then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) +
        ∑ j ∈ T.neighborFinset i₀,
          if i.1 ∈ branchSet T i₀ j then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0 := by
      intro i
      by_cases hii : i.1 = i₀
      · rw [if_pos hii]
        have h0 : ∑ j ∈ T.neighborFinset i₀,
            (if i.1 ∈ branchSet T i₀ j then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [if_neg]
          rw [hii]
          exact not_mem_branchSet_other hT.1 ((SimpleGraph.mem_neighborFinset T i₀ j).mp hj)
        rw [h0, add_zero]
      · rw [if_neg hii, zero_add]
        have hmem : i.1 ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hii, Finset.mem_univ _⟩
        rw [← branchSet_neighbors_union hT.1 i₀, Finset.mem_biUnion] at hmem
        obtain ⟨j₀, hj₀, hij₀⟩ := hmem
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hij₀]
        · intro j hj hne
          rw [if_neg]
          intro hij
          have hdj := branchSet_neighbors_disjoint hT.1
            ((SimpleGraph.mem_neighborFinset T i₀ j₀).mp hj₀)
            ((SimpleGraph.mem_neighborFinset T i₀ j).mp hj) hne.symm
          exact Finset.disjoint_left.mp hdj hij₀ hij
        · intro hnot; exact absurd hj₀ hnot
    rw [Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_add_distrib]
    congr 1
    by_cases h4 : T.degree i₀ = 4
    · rw [dif_pos h4]
      rw [Finset.sum_eq_single ⟨i₀, h4⟩]
      · rw [if_pos rfl]
      · intro j _ hne; rw [if_neg]; exact fun h => hne (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg h4]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro h; exact h4 (h ▸ j.2)
  rw [hsum_split]
  have hbranches : (∑ j ∈ T.neighborFinset i₀, ∑ i : {v : V // T.degree v = 4},
      if i.1 ∈ branchSet T i₀ j then (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹ else 0) ≤
      ∑ j ∈ T.neighborFinset i₀, (branchMass T η i₀ j) ^ 2 / 12 := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact subtree_det_inv_bound hT hη e ((SimpleGraph.mem_neighborFinset T i₀ j).mp hj) (hi₀ j hj)
  by_cases h4 : T.degree i₀ = 4
  · rw [dif_pos h4]
    have hi1 : T.degree i₀ ≠ 1 := by omega
    have hsum_m := sum_branchMass_neighbors hT.1 hη hi1
    rw [sum_neighborFinset_equiv (e i₀ h4)] at hsum_m
    have hsum_sq : ∑ j ∈ T.neighborFinset i₀, (branchMass T η i₀ j) ^ 2 / 12 =
        ((branchMass T η i₀ (e i₀ h4 0)) ^ 2 + (branchMass T η i₀ (e i₀ h4 1)) ^ 2 +
         (branchMass T η i₀ (e i₀ h4 2)) ^ 2 + (branchMass T η i₀ (e i₀ h4 3)) ^ 2) / 12 := by
      rw [sum_neighborFinset_equiv (e i₀ h4)]; ring
    have hadj : ∀ r : Fin 4, T.Adj i₀ (e i₀ h4 r).1 := fun r =>
      (SimpleGraph.mem_neighborFinset T i₀ (e i₀ h4 r).1).mp (e i₀ h4 r).2
    have hcent := centroid_root_bound
      (branchMass_pos hT.1 hη (hadj 0)) (branchMass_pos hT.1 hη (hadj 1))
      (branchMass_pos hT.1 hη (hadj 2)) (branchMass_pos hT.1 hη (hadj 3))
      (hi₀ _ (e i₀ h4 0).2) (hi₀ _ (e i₀ h4 1).2)
      (hi₀ _ (e i₀ h4 2).2) (hi₀ _ (e i₀ h4 3).2) hsum_m
    rw [det_vertexMatrix_eq]
    linarith
  · rw [dif_neg h4, zero_add]
    have hquad_le : ∑ j ∈ T.neighborFinset i₀, (branchMass T η i₀ j) ^ 2 / 12 ≤
        ∑ j ∈ T.neighborFinset i₀, branchMass T η i₀ j / 24 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hm0 := le_of_lt (branchMass_pos hT.1 hη ((SimpleGraph.mem_neighborFinset T i₀ j).mp hj))
      have hmh := hi₀ j hj
      nlinarith
    have hsum_le1 : ∑ j ∈ T.neighborFinset i₀, branchMass T η i₀ j ≤ 1 := by
      unfold branchMass
      rw [← Finset.sum_biUnion, branchSet_neighbors_union hT.1 i₀]
      · rw [← sum_eta_univ hη]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
        intro v _ _
        by_cases hv : T.degree v = 1
        · exact le_of_lt (hη.1 v hv)
        · rw [hη.2.1 v hv]
      · intro j₁ hj₁ j₂ hj₂ hne
        exact branchSet_neighbors_disjoint hT.1
          ((SimpleGraph.mem_neighborFinset T i₀ j₁).mp (Finset.mem_coe.mp hj₁))
          ((SimpleGraph.mem_neighborFinset T i₀ j₂).mp (Finset.mem_coe.mp hj₂)) hne
    have hsum_24 : ∑ j ∈ T.neighborFinset i₀, branchMass T η i₀ j / 24 ≤ 1 / 24 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsum_le1 (by norm_num)
    linarith

/-! ### Section 6: Matrix AM-GM, Hölder, and Scalar Quadratic Duality (`ip:eq:tree-strict-ball`) -/

lemma pi_bounds_cert : (1 : ℝ) / 24 < 27 / (64 * Real.pi ^ 2) ∧ 8 * Real.pi < 18 * Real.sqrt 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2 : 64 * Real.pi ^ 2 < 648 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 24) (by positivity)]
    linarith
  · have hsq : (8 * Real.pi) ^ 2 < (18 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hrhs : 0 ≤ 18 * Real.sqrt 2 := by positivity
    nlinarith [sq_nonneg (18 * Real.sqrt 2 - 8 * Real.pi)]

/-- 3×3 Matrix AM-GM: for `A` positive definite and `G` positive semidefinite over `ℝ`,
`0 ≤ trace (A * G)` and `27 * (det A * det G) ≤ (trace (A * G))^3`. -/
lemma matrix_amgm_fin3 {A G : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hG : G.PosSemidef) :
    0 ≤ Matrix.trace (A * G) ∧ 27 * (A.det * G.det) ≤ (Matrix.trace (A * G)) ^ 3 := by
  -- Construct symmetric square root `S = hA.sqrt` (or via spectral decomposition `U * diag(√λ) * Uᵀ`).
  let hAh := hA.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 3) ℝ := hAh.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let d : Fin 3 → ℝ := fun r => Real.sqrt (hAh.eigenvalues r)
  let S : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal d * Uᴴ
  have hd_nonneg : ∀ r, 0 ≤ hAh.eigenvalues r := fun r => le_of_lt (hA.eigenvalues_pos r)
  have hSS : S * S = A := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hAh.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext r; exact Real.mul_self_sqrt (hd_nonneg r)
    calc S * S = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hAh.eigenvalues * Uᴴ := by rw [hdiag]
      _ = A := by
          have hspec := hAh.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          have hstar_eq : (star hAh.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = Uᴴ := rfl
          simpa [U, hstar_eq, Matrix.mul_assoc, RCLike.ofReal_real_eq_id] using hspec.symm
  have hSh : S.IsHermitian := by
    show Sᴴ = S
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hstar : star d = d := rfl
    rw [hstar]
  -- `B = S * G * S` is positive semidefinite
  let B : Matrix (Fin 3) (Fin 3) ℝ := S * G * S
  have hB_psd : B.PosSemidef := by
    have hB_eq : B = S * G * Sᴴ := by
      change S * G * S = S * G * Sᴴ
      rw [hSh.eq]
    rw [hB_eq]
    exact hG.mul_mul_conjTranspose_same S
  have hB_trace : B.trace = Matrix.trace (A * G) := by
    have h1 : (S * G * S).trace = (S * (S * G)).trace := Matrix.trace_mul_comm (S * G) S
    have h2 : S * (S * G) = (S * S) * G := (Matrix.mul_assoc S S G).symm
    change (S * G * S).trace = Matrix.trace (A * G)
    rw [h1, h2, hSS]
  have hB_det : B.det = A.det * G.det := by
    have h1 : (S * G * S).det = S.det * G.det * S.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h2 : A.det = S.det * S.det := by
      rw [← hSS, Matrix.det_mul]
    change (S * G * S).det = A.det * G.det
    rw [h1, h2]; ring
  let μ := hB_psd.isHermitian.eigenvalues
  have hμ_nn : ∀ r : Fin 3, 0 ≤ μ r := fun r => hB_psd.eigenvalues_nonneg r
  have htr : B.trace = μ 0 + μ 1 + μ 2 := by
    have h := hB_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [Fin.sum_univ_three] at h
    simpa [μ] using h
  have hdt : B.det = μ 0 * μ 1 * μ 2 := by
    have h := hB_psd.isHermitian.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_three] at h
    simpa [μ] using h
  rw [← hB_trace, ← hB_det, htr, hdt]
  have h0 := hμ_nn 0; have h1 := hμ_nn 1; have h2 := hμ_nn 2
  refine ⟨by linarith, ?_⟩
  have hid : (μ 0 + μ 1 + μ 2) ^ 3 - 27 * (μ 0 * μ 1 * μ 2) =
      (μ 0 + μ 1 + μ 2) * ((μ 0 - μ 1) ^ 2 + (μ 1 - μ 2) ^ 2 + (μ 2 - μ 0) ^ 2) / 2 +
      3 * (μ 0 * (μ 1 - μ 2) ^ 2 + μ 1 * (μ 2 - μ 0) ^ 2 + μ 2 * (μ 0 - μ 1) ^ 2) := by ring
  have hnn1 : 0 ≤ (μ 0 + μ 1 + μ 2) * ((μ 0 - μ 1) ^ 2 + (μ 1 - μ 2) ^ 2 + (μ 2 - μ 0) ^ 2) / 2 := by
    positivity
  have hnn2 : 0 ≤ μ 0 * (μ 1 - μ 2) ^ 2 + μ 1 * (μ 2 - μ 0) ^ 2 + μ 2 * (μ 0 - μ 1) ^ 2 := by
    positivity
  linarith

/-- Elementary `(4/3, 4)` finite Hölder inequality without `rpow`:
if `u_i ≥ 0`, `T_i ≥ 0`, `c_i ≥ 0`, and `u_i^4 ≤ T_i^3 * c_i` for all `i`,
then `(∑ u_i)^4 ≤ (∑ T_i)^3 * (∑ c_i)`. -/
lemma finset_holder_4 {ι : Type*} (s : Finset ι) (u T c : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hT : ∀ i ∈ s, 0 ≤ T i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hbound : ∀ i ∈ s, (u i) ^ 4 ≤ (T i) ^ 3 * c i) :
    (∑ i ∈ s, u i) ^ 4 ≤ (∑ i ∈ s, T i) ^ 3 * (∑ i ∈ s, c i) := by
  set ST := ∑ i ∈ s, T i
  set Sc := ∑ i ∈ s, c i
  have hST_nn : 0 ≤ ST := Finset.sum_nonneg hT
  have hSc_nn : 0 ≤ Sc := Finset.sum_nonneg hc
  by_cases hST0 : ST = 0
  · have hT0 : ∀ i ∈ s, T i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg hT).mp hST0 i hi
    have hu0 : ∀ i ∈ s, u i = 0 := fun i hi => by
      have hb := hbound i hi
      rw [hT0 i hi, zero_pow (by norm_num), zero_mul] at hb
      exact eq_zero_of_pow_eq_zero (le_antisymm hb (by positivity))
    rw [Finset.sum_eq_zero hu0, hST0]; norm_num
  · by_cases hSc0 : Sc = 0
    · have hc0 : ∀ i ∈ s, c i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg hc).mp hSc0 i hi
      have hu0 : ∀ i ∈ s, u i = 0 := fun i hi => by
        have hb := hbound i hi
        rw [hc0 i hi, mul_zero] at hb
        exact eq_zero_of_pow_eq_zero (le_antisymm hb (by positivity))
      rw [Finset.sum_eq_zero hu0, hSc0]; norm_num
    · have hST_pos : 0 < ST := lt_of_le_of_ne hST_nn (Ne.symm hST0)
      have hSc_pos : 0 < Sc := lt_of_le_of_ne hSc_nn (Ne.symm hSc0)
      set K := Real.sqrt (Real.sqrt (ST ^ 3 * Sc))
      have hK_pos : 0 < K := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hK4 : K ^ 4 = ST ^ 3 * Sc := by
        have hsq1 : K ^ 2 = Real.sqrt (ST ^ 3 * Sc) := Real.sq_sqrt (Real.sqrt_nonneg _)
        calc K ^ 4 = (K ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (ST ^ 3 * Sc)) ^ 2 := by rw [hsq1]
          _ = ST ^ 3 * Sc := Real.sq_sqrt (by positivity)
      have hpoint : ∀ i ∈ s, u i / K ≤ (3 / 4) * (T i / ST) + (1 / 4) * (c i / Sc) := by
        intro i hi
        set a := Real.sqrt (Real.sqrt (T i / ST))
        set b := Real.sqrt (Real.sqrt (c i / Sc))
        have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
        have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
        have ha4 : a ^ 4 = T i / ST := by
          have h1 : a ^ 2 = Real.sqrt (T i / ST) := Real.sq_sqrt (Real.sqrt_nonneg _)
          calc a ^ 4 = (a ^ 2) ^ 2 := by ring
            _ = (Real.sqrt (T i / ST)) ^ 2 := by rw [h1]
            _ = T i / ST := Real.sq_sqrt (div_nonneg (hT i hi) hST_nn)
        have hb4 : b ^ 4 = c i / Sc := by
          have h1 : b ^ 2 = Real.sqrt (c i / Sc) := Real.sq_sqrt (Real.sqrt_nonneg _)
          calc b ^ 4 = (b ^ 2) ^ 2 := by ring
            _ = (Real.sqrt (c i / Sc)) ^ 2 := by rw [h1]
            _ = c i / Sc := Real.sq_sqrt (div_nonneg (hc i hi) hSc_nn)
        have hyoung : a ^ 3 * b ≤ (3 / 4) * a ^ 4 + (1 / 4) * b ^ 4 := by
          have hid : 3 * a ^ 4 + b ^ 4 - 4 * a ^ 3 * b =
              (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) := by ring
          have hnn : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) := by
            have : 0 ≤ 3 * a ^ 2 + 2 * a * b + b ^ 2 := by positivity
            exact mul_nonneg (sq_nonneg _) this
          linarith
        have h4le : (u i / K) ^ 4 ≤ (a ^ 3 * b) ^ 4 := by
          rw [div_pow, hK4, mul_pow, ← pow_mul, show 3 * 4 = 4 * 3 by norm_num, pow_mul, ha4, hb4,
            div_pow, div_mul_div_comm]
          exact div_le_div_of_nonneg_right (hbound i hi) (by positivity)
        have hle_ab : u i / K ≤ a ^ 3 * b := by
          by_contra hlt
          push_neg at hlt
          have hnn1 : 0 ≤ a ^ 3 * b := by positivity
          have hsq1 : (a ^ 3 * b) ^ 2 < (u i / K) ^ 2 := by nlinarith
          have hpow4 : (a ^ 3 * b) ^ 4 < (u i / K) ^ 4 := by nlinarith [sq_nonneg (a ^ 3 * b)]
          linarith
        rw [ha4, hb4] at hyoung
        exact le_trans hle_ab hyoung
      have hsum_le : ∑ i ∈ s, u i / K ≤ 1 := by
        calc ∑ i ∈ s, u i / K
            ≤ ∑ i ∈ s, ((3 / 4) * (T i / ST) + (1 / 4) * (c i / Sc)) := Finset.sum_le_sum hpoint
          _ = (3 / 4) * (∑ i ∈ s, T i / ST) + (1 / 4) * (∑ i ∈ s, c i / Sc) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (3 / 4) * (ST / ST) + (1 / 4) * (Sc / Sc) := by
              rw [← Finset.sum_div, ← Finset.sum_div]
          _ = 1 := by rw [div_self hST0, div_self hSc0]; norm_num
      rw [← Finset.sum_div, div_le_one hK_pos] at hsum_le
      have hsu_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hu
      have hsq : (∑ i ∈ s, u i) ^ 2 ≤ K ^ 2 := by nlinarith
      have h4 : (∑ i ∈ s, u i) ^ 4 ≤ K ^ 4 := by nlinarith [sq_nonneg (∑ i ∈ s, u i)]
      rwa [hK4] at h4

/-- Gram matrix of `vecTreeCurrent` at a degree-4 vertex is positive semidefinite, and its trace
against `A_i` equals the sum over coordinates `k : Fin d` of the scalar quadratic form. -/
lemma vertexGramMatrix_posSemidef_and_trace {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (T : SimpleGraph V) [DecidableRel T.Adj]
    (η : V → ℝ) (F : V → EuclideanSpace ℝ (Fin d)) (i : V)
    (e : Fin 4 ≃ T.neighborFinset i) :
    (vertexGramMatrix T F i e).PosSemidef ∧
    Matrix.trace (vertexMatrix T η i e * vertexGramMatrix T F i e) =
      ∑ k : Fin d, dotProduct (vertexCurrentVec T (fun v => F v k) i e)
        ((vertexMatrix T η i e).mulVec (vertexCurrentVec T (fun v => F v k) i e)) := by
  let W : Matrix (Fin 3) (Fin d) ℝ :=
    Matrix.of (fun r k => (vecTreeCurrent T F i (e (Fin.castSucc r))) k)
  have hG_eq : vertexGramMatrix T F i e = W * Wᴴ := by
    ext r s
    simp only [vertexGramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, W]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hpsd : (vertexGramMatrix T F i e).PosSemidef := by
    rw [hG_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun v => ?_⟩
    have hsq : dotProduct (star v) ((W * Wᴴ).mulVec v) =
        ∑ k : Fin d, (∑ r : Fin 3, v r * W r k) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      calc ∑ r : Fin 3, v r * ∑ s : Fin 3, (∑ k : Fin d, W r k * W s k) * v s
          = ∑ r : Fin 3, ∑ s : Fin 3, ∑ k : Fin d, (v r * W r k) * (v s * W s k) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = ∑ k : Fin d, ∑ r : Fin 3, ∑ s : Fin 3, (v r * W r k) * (v s * W s k) := by
            trans ∑ r : Fin 3, ∑ k : Fin d, ∑ s : Fin 3, (v r * W r k) * (v s * W s k)
            · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ k : Fin d, (∑ r : Fin 3, v r * W r k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
    rw [hsq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hpsd, ?_⟩
  have hcoord : ∀ (r : Fin 3) (k : Fin d),
      (vecTreeCurrent T F i (e (Fin.castSucc r))) k =
        vertexCurrentVec T (fun v => F v k) i e r := by
    intro r k
    simp only [vecTreeCurrent, vertexCurrentVec, treeCurrent]
    have : ∀ (s : Finset V) (g : V → EuclideanSpace ℝ (Fin d)),
        (∑ w ∈ s, g w) k = ∑ w ∈ s, g w k := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih => simp [Finset.sum_insert hat, ih]
    exact this _ _
  -- Direct expansion of trace vs sum over coordinates `k`
  rw [hG_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, dotProduct, Matrix.mulVec, W, Matrix.of_apply]
  calc ∑ r : Fin 3, ∑ s : Fin 3, vertexMatrix T η i e r s *
        ∑ k : Fin d, (vecTreeCurrent T F i (e (Fin.castSucc s))) k *
          (vecTreeCurrent T F i (e (Fin.castSucc r))) k
      = ∑ r : Fin 3, ∑ s : Fin 3, ∑ k : Fin d,
          vertexMatrix T η i e r s *
          ((vecTreeCurrent T F i (e (Fin.castSucc s))) k *
            (vecTreeCurrent T F i (e (Fin.castSucc r))) k) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ k : Fin d, ∑ r : Fin 3, ∑ s : Fin 3,
          (vecTreeCurrent T F i (e (Fin.castSucc r))) k *
          (vertexMatrix T η i e r s * (vecTreeCurrent T F i (e (Fin.castSucc s))) k) := by
        trans ∑ r : Fin 3, ∑ k : Fin d, ∑ s : Fin 3,
            vertexMatrix T η i e r s *
            ((vecTreeCurrent T F i (e (Fin.castSucc s))) k *
              (vecTreeCurrent T F i (e (Fin.castSucc r))) k)
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          ring
    _ = ∑ k : Fin d, ∑ r : Fin 3,
          vertexCurrentVec T (fun v => F v k) i e r *
          ∑ s : Fin 3, vertexMatrix T η i e r s * vertexCurrentVec T (fun v => F v k) i e s := by
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hcoord r k, hcoord s k]

end TreeCertProof

open TreeCertProof

/-- Proof of Theorem 3.4 (`ip:thm:tree-cert`). -/
theorem thm_3_4_tree_cert_proof
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : IsDegFourTree T)
    (e : ∀ i : V, T.degree i = 4 → (Fin 4 ≃ T.neighborFinset i)) :
    (∀ (η : V → ℝ), IsPosLeafProb T η →
      (∀ (i : V) (hi : T.degree i = 4), (vertexMatrix T η i (e i hi)).PosDef) ∧
      (∀ (x : V → ℝ), IsBalancedLeafCurrent T x →
        (∑ i : {v : V // T.degree v = 4},
          dotProduct (vertexCurrentVec T x i.1 (e i.1 i.2))
            ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
              (vertexCurrentVec T x i.1 (e i.1 i.2))))
          ≤ ∑ i : V, vertexQuadForm T η x i ∧
        (∑ i : V, vertexQuadForm T η x i =
          ∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2) ∧
        (∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2 ≤
          ∑ ℓ ∈ leaves T, (x ℓ) ^ 2 / η ℓ)) ∧
      ((∑ i : {v : V // T.degree v = 4},
          (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹) ≤ 1 / 24 ∧
        (1 : ℝ) / 24 < 27 / (64 * Real.pi ^ 2))) ∧
    (∀ (d : ℕ), 3 ≤ d → ∀ (F : V → EuclideanSpace ℝ (Fin d)), IsBalancedLeafForce T F →
      18 * Real.sqrt 2 * (∑ i : V, Real.sqrt (vertexExtNorm T F e i)) ^ 2 ≤
        (totalLeafForce T F) ^ 3 ∧
      8 * Real.pi < 18 * Real.sqrt 2) := by
  have hpartAB : ∀ (η : V → ℝ), IsPosLeafProb T η →
      (∀ (i : V) (hi : T.degree i = 4), (vertexMatrix T η i (e i hi)).PosDef) ∧
      (∀ (x : V → ℝ), IsBalancedLeafCurrent T x →
        (∑ i : {v : V // T.degree v = 4},
          dotProduct (vertexCurrentVec T x i.1 (e i.1 i.2))
            ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
              (vertexCurrentVec T x i.1 (e i.1 i.2))))
          ≤ ∑ i : V, vertexQuadForm T η x i ∧
        (∑ i : V, vertexQuadForm T η x i =
          ∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2) ∧
        (∑ ℓ ∈ leaves T, oddWeight (η ℓ) * (x ℓ) ^ 2 ≤
          ∑ ℓ ∈ leaves T, (x ℓ) ^ 2 / η ℓ)) ∧
      ((∑ i : {v : V // T.degree v = 4},
          (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹) ≤ 1 / 24 ∧
        (1 : ℝ) / 24 < 27 / (64 * Real.pi ^ 2)) := by
    intro η hη
    refine ⟨fun i hi => vertexMatrix_posDef hT.1 hη hi (e i hi), ?_,
      det_inv_budget_le hT hη e, pi_bounds_cert.1⟩
    intro x hx
    refine ⟨?_, sum_vertexQuadForm_eq hT.1 hη hx, ?_⟩
    · have hrew : (∑ i : {v : V // T.degree v = 4},
          dotProduct (vertexCurrentVec T x i.1 (e i.1 i.2))
            ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
              (vertexCurrentVec T x i.1 (e i.1 i.2)))) =
          ∑ i ∈ Finset.univ.filter (fun v => T.degree v = 4), vertexQuadForm T η x i := by
        trans ∑ i : {v : V // T.degree v = 4}, vertexQuadForm T η x i.1
        · refine Finset.sum_congr rfl fun i _ => vertexQuadForm_deg4_eq hT.1 hx i.2 (e i.1 i.2)
        · symm
          exact Finset.sum_subtype (Finset.univ.filter (fun v => T.degree v = 4))
            (fun v => by simp) (fun v => vertexQuadForm T η x v)
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => vertexQuadForm_nonneg hT hη hx i)
    · refine Finset.sum_le_sum fun ℓ hℓ => ?_
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      have hη0 : 0 < η ℓ := hη.1 ℓ hℓ
      -- Since `2 ≤ (leaves T).card` and all leaves have positive `η`, `η ℓ < 1`.
      have hη1 : η ℓ < 1 := by
        have hlt : 1 < (leaves T).card := lt_of_lt_of_le one_lt_two hT.2.1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
        obtain ⟨ℓ', hℓ'_mem, hne⟩ : ∃ ℓ' ∈ leaves T, ℓ' ≠ ℓ := by
          by_cases haℓ : a = ℓ
          · exact ⟨b, hb, haℓ ▸ hab.symm⟩
          · exact ⟨a, ha, haℓ⟩
        have hℓ'_deg : T.degree ℓ' = 1 := (Finset.mem_filter.mp hℓ'_mem).2
        have hℓ'_pos : 0 < η ℓ' := hη.1 ℓ' hℓ'_deg
        have hsub : η ℓ + η ℓ' ≤ ∑ v ∈ leaves T, η v := by
          have hpair : ({ℓ, ℓ'} : Finset V) ⊆ leaves T := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩
            · exact hℓ'_mem
          have hnn : ∀ v ∈ leaves T, 0 ≤ η v := fun v hv =>
            le_of_lt (hη.1 v (Finset.mem_filter.mp hv).2)
          have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun v hv _ => hnn v hv)
          rwa [Finset.sum_pair (Ne.symm hne)] at this
        linarith [hη.2.2]
      have hle := oddWeight_le_inv hη0 hη1
      calc oddWeight (η ℓ) * (x ℓ) ^ 2 ≤ (1 / η ℓ) * (x ℓ) ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = (x ℓ) ^ 2 / η ℓ := by ring
  refine ⟨hpartAB, fun d _ F hF => ⟨?_, pi_bounds_cert.2⟩⟩
  -- Scalar quadratic duality consequence (`ip:eq:tree-strict-ball`):
  set R := totalLeafForce T F
  set S_D := ∑ i : V, Real.sqrt (vertexExtNorm T F e i)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSD_nn : 0 ≤ S_D := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  -- Express `S_D` as sum over degree-4 vertices
  have hSD_deg4 : S_D = ∑ i : {v : V // T.degree v = 4},
      Real.sqrt (Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2)))) := by
    dsimp only [S_D]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => T.degree v = 4)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun v => ¬ T.degree v = 4),
        Real.sqrt (vertexExtNorm T F e i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : T.degree i ≠ 4 := (Finset.mem_filter.mp hi).2
      simp [vertexExtNorm, hne]
    rw [h0, add_zero]
    trans ∑ i : {v : V // T.degree v = 4}, Real.sqrt (vertexExtNorm T F e i.1)
    · exact Finset.sum_subtype (Finset.univ.filter (fun v => T.degree v = 4))
        (fun v => by simp) (fun v => Real.sqrt (vertexExtNorm T F e v))
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [vertexExtNorm, i.2]
  -- Prove `648 * S_D^4 ≤ R^6` by applying (a) + (b) with `η_ε(ℓ) = (‖F ℓ‖ + ε) / (R + b*ε)` for every `ε > 0`.
  have h648 : 648 * S_D ^ 4 ≤ R ^ 6 := by
    have hb_pos : (0 : ℝ) < (leaves T).card := by
      have : 2 ≤ (leaves T).card := hT.2.1
      positivity
    have heps_bound : ∀ ε : ℝ, 0 < ε → 648 * S_D ^ 4 ≤ ((R + (leaves T).card * ε) * R) ^ 3 := by
      intro ε hε
      set Z := R + (leaves T).card * ε
      have hZ_pos : 0 < Z := by positivity
      let η : V → ℝ := fun v => if T.degree v = 1 then (‖F v‖ + ε) / Z else 0
      have hη : IsPosLeafProb T η := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          simp only [η, if_pos hv]
          exact div_pos (by linarith [norm_nonneg (F v)]) hZ_pos
        · intro v hv; simp [η, hv]
        · have hsum_leaf : ∑ ℓ ∈ leaves T, η ℓ =
              (∑ ℓ ∈ leaves T, (‖F ℓ‖ + ε)) / Z := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            simp [η, (Finset.mem_filter.mp hℓ).2]
          rw [hsum_leaf, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          exact div_self (ne_of_gt hZ_pos)
      obtain ⟨hA_pd, hquad, hdet_b, _⟩ := hpartAB η hη
      -- Coordinatewise balanced scalar currents `F^{(k)}`
      have hcoord_bal : ∀ k : Fin d, IsBalancedLeafCurrent T (fun v => F v k) := by
        intro k
        refine ⟨fun v hv => by simp [hF.1 v hv], ?_⟩
        have hsum_eval : ∀ (s : Finset V) (g : V → EuclideanSpace ℝ (Fin d)),
            (∑ w ∈ s, g w) k = ∑ w ∈ s, g w k := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih => simp [Finset.sum_insert hat, ih]
        rw [← hsum_eval, hF.2]; simp
      -- Sum Part (a) over `k : Fin d` to get `∑_{deg=4} trace(A_i G_i) ≤ ∑_{ℓ ∈ leaves} ‖F ℓ‖^2 / η ℓ ≤ Z * R`
      have htrace_sum :
          (∑ i : {v : V // T.degree v = 4},
            Matrix.trace (vertexMatrix T η i.1 (e i.1 i.2) *
              vertexGramMatrix T F i.1 (e i.1 i.2))) ≤ Z * R := by
        have h1 : (∑ i : {v : V // T.degree v = 4},
            Matrix.trace (vertexMatrix T η i.1 (e i.1 i.2) *
              vertexGramMatrix T F i.1 (e i.1 i.2))) =
            ∑ k : Fin d, ∑ i : {v : V // T.degree v = 4},
              dotProduct (vertexCurrentVec T (fun v => F v k) i.1 (e i.1 i.2))
                ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
                  (vertexCurrentVec T (fun v => F v k) i.1 (e i.1 i.2))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (vertexGramMatrix_posSemidef_and_trace T η F i.1 (e i.1 i.2)).2
        rw [h1]
        have h2 : (∑ k : Fin d, ∑ i : {v : V // T.degree v = 4},
              dotProduct (vertexCurrentVec T (fun v => F v k) i.1 (e i.1 i.2))
                ((vertexMatrix T η i.1 (e i.1 i.2)).mulVec
                  (vertexCurrentVec T (fun v => F v k) i.1 (e i.1 i.2)))) ≤
            ∑ k : Fin d, ∑ ℓ ∈ leaves T, (F ℓ k) ^ 2 / η ℓ := by
          refine Finset.sum_le_sum fun k _ => ?_
          obtain ⟨ha1, ha2, ha3⟩ := hquad (fun v => F v k) (hcoord_bal k)
          linarith
        have h3 : (∑ k : Fin d, ∑ ℓ ∈ leaves T, (F ℓ k) ^ 2 / η ℓ) =
            ∑ ℓ ∈ leaves T, ‖F ℓ‖ ^ 2 / η ℓ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Real.norm_eq_abs, sq_abs]
        have h4 : ∑ ℓ ∈ leaves T, ‖F ℓ‖ ^ 2 / η ℓ ≤ Z * R := by
          calc ∑ ℓ ∈ leaves T, ‖F ℓ‖ ^ 2 / η ℓ
              ≤ ∑ ℓ ∈ leaves T, Z * ‖F ℓ‖ := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                have hdeg : T.degree ℓ = 1 := (Finset.mem_filter.mp hℓ).2
                simp only [η, if_pos hdeg]
                have hpos : 0 < ‖F ℓ‖ + ε := by linarith [norm_nonneg (F ℓ)]
                rw [div_div_eq_mul_div, div_le_iff₀ hpos]
                have hfn := norm_nonneg (F ℓ)
                have h1' : ‖F ℓ‖ * ‖F ℓ‖ ≤ ‖F ℓ‖ * (‖F ℓ‖ + ε) :=
                  mul_le_mul_of_nonneg_left (by linarith) hfn
                have h2' : ‖F ℓ‖ ^ 2 * Z ≤ Z * ‖F ℓ‖ * (‖F ℓ‖ + ε) := by
                  have hre : ‖F ℓ‖ ^ 2 * Z = Z * (‖F ℓ‖ * ‖F ℓ‖) := by ring
                  have hre2 : Z * ‖F ℓ‖ * (‖F ℓ‖ + ε) = Z * (‖F ℓ‖ * (‖F ℓ‖ + ε)) := by ring
                  rw [hre, hre2]
                  exact mul_le_mul_of_nonneg_left h1' (le_of_lt hZ_pos)
                exact h2'
            _ = Z * R := by rw [← Finset.mul_sum]; rfl
        linarith
      -- Apply Matrix AM-GM + `finset_holder_4` over `{v // T.degree v = 4}`
      let u : {v : V // T.degree v = 4} → ℝ := fun i =>
        Real.sqrt (Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2))))
      let Tr : {v : V // T.degree v = 4} → ℝ := fun i =>
        Matrix.trace (vertexMatrix T η i.1 (e i.1 i.2) *
          vertexGramMatrix T F i.1 (e i.1 i.2)) / 3
      let c : {v : V // T.degree v = 4} → ℝ := fun i =>
        (Matrix.det (vertexMatrix T η i.1 (e i.1 i.2)))⁻¹
      have hhold : (∑ i : {v : V // T.degree v = 4}, u i) ^ 4 ≤
          (∑ i : {v : V // T.degree v = 4}, Tr i) ^ 3 *
          (∑ i : {v : V // T.degree v = 4}, c i) := by
        refine finset_holder_4 Finset.univ u Tr c
          (fun i _ => Real.sqrt_nonneg _)
          (fun i _ => by
            have hpsd := (vertexGramMatrix_posSemidef_and_trace T η F i.1 (e i.1 i.2)).1
            exact div_nonneg (matrix_amgm_fin3 (hA_pd i.1 i.2) hpsd).1 (by norm_num))
          (fun i _ => inv_nonneg.mpr (le_of_lt (hA_pd i.1 i.2).det_pos))
          (fun i _ => ?_)
        have hpsd := (vertexGramMatrix_posSemidef_and_trace T η F i.1 (e i.1 i.2)).1
        have hdetG_nn : 0 ≤ (vertexGramMatrix T F i.1 (e i.1 i.2)).det := hpsd.det_nonneg
        have hdetA_pos : 0 < (vertexMatrix T η i.1 (e i.1 i.2)).det := (hA_pd i.1 i.2).det_pos
        have hamgm := (matrix_amgm_fin3 (hA_pd i.1 i.2) hpsd).2
        have hu4 : (u i) ^ 4 = (vertexGramMatrix T F i.1 (e i.1 i.2)).det := by
          dsimp only [u]
          have h1 : (Real.sqrt (Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2))))) ^ 2 =
              Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2))) :=
            Real.sq_sqrt (Real.sqrt_nonneg _)
          calc _ = ((Real.sqrt (Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2))))) ^ 2) ^ 2 := by ring
            _ = (Real.sqrt (Matrix.det (vertexGramMatrix T F i.1 (e i.1 i.2)))) ^ 2 := by rw [h1]
            _ = (vertexGramMatrix T F i.1 (e i.1 i.2)).det := Real.sq_sqrt hdetG_nn
        rw [hu4]
        dsimp only [Tr, c]
        rw [div_pow, show (3 : ℝ) ^ 3 = 27 by norm_num, div_mul_eq_mul_div,
          le_div_iff₀ (by norm_num : (0 : ℝ) < 27), ← div_eq_mul_inv,
          le_div_iff₀ hdetA_pos]
        linarith
      rw [hSD_deg4]
      have hTr_sum : ∑ i : {v : V // T.degree v = 4}, Tr i ≤ Z * R / 3 := by
        dsimp only [Tr]; rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right htrace_sum (by norm_num)
      have hTr_nn : 0 ≤ ∑ i : {v : V // T.degree v = 4}, Tr i :=
        Finset.sum_nonneg fun i _ => by
          have hpsd := (vertexGramMatrix_posSemidef_and_trace T η F i.1 (e i.1 i.2)).1
          exact div_nonneg (matrix_amgm_fin3 (hA_pd i.1 i.2) hpsd).1 (by norm_num)
      have hc_nn : 0 ≤ ∑ i : {v : V // T.degree v = 4}, c i :=
        Finset.sum_nonneg fun i _ => inv_nonneg.mpr (le_of_lt (hA_pd i.1 i.2).det_pos)
      have hpow3 : (∑ i : {v : V // T.degree v = 4}, Tr i) ^ 3 ≤ (Z * R / 3) ^ 3 :=
        pow_le_pow_left₀ hTr_nn hTr_sum 3
      have hmul : (∑ i : {v : V // T.degree v = 4}, Tr i) ^ 3 *
          (∑ i : {v : V // T.degree v = 4}, c i) ≤ (Z * R / 3) ^ 3 * (1 / 24) :=
        mul_le_mul hpow3 hdet_b hc_nn (by positivity)
      have hcomb : (∑ i : {v : V // T.degree v = 4}, u i) ^ 4 ≤ (Z * R / 3) ^ 3 * (1 / 24) :=
        le_trans hhold hmul
      have h648_eq : 648 * ((Z * R / 3) ^ 3 * (1 / 24)) = (Z * R) ^ 3 := by ring
      nlinarith
    -- Send `ε → 0+`: for every `δ > 0`, find `ε > 0` with `((R + b*ε)*R)^3 ≤ R^6 + δ`.
    by_contra hgt
    push Not at hgt
    set δ := 648 * S_D ^ 4 - R ^ 6
    have hδ_pos : 0 < δ := by linarith
    set b : ℝ := ((leaves T).card : ℝ)
    set M := b * R ^ 3 * (3 * R ^ 2 + 3 * R * b + b ^ 2) + 1
    have hM_pos : 0 < M := by positivity
    set ε := min 1 (δ / (2 * M))
    have hε_pos : 0 < ε := lt_min one_pos (by positivity)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ δ / (2 * M) := min_le_right _ _
    have hdiff : ((R + b * ε) * R) ^ 3 - R ^ 6 ≤ ε * M := by
      have hid : ((R + b * ε) * R) ^ 3 - R ^ 6 =
          ε * (b * R ^ 3 * (3 * R ^ 2 + 3 * R * b * ε + b ^ 2 * ε ^ 2)) := by ring
      rw [hid]
      have h1 : 3 * R ^ 2 + 3 * R * b * ε + b ^ 2 * ε ^ 2 ≤ 3 * R ^ 2 + 3 * R * b + b ^ 2 := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (by positivity : 0 ≤ 3 * R * b) (by linarith : 0 ≤ 1 - ε),
          mul_nonneg (by positivity : 0 ≤ b ^ 2) (by linarith : 0 ≤ 1 - ε ^ 2)]
      have h2 : b * R ^ 3 * (3 * R ^ 2 + 3 * R * b * ε + b ^ 2 * ε ^ 2) ≤ M := by
        have : b * R ^ 3 * (3 * R ^ 2 + 3 * R * b * ε + b ^ 2 * ε ^ 2) ≤
            b * R ^ 3 * (3 * R ^ 2 + 3 * R * b + b ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hε_pos)
    have hεM : ε * M ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_right hε_le2 (le_of_lt hM_pos)
      have hsimp : δ / (2 * M) * M = δ / 2 := by field_simp
      linarith
    have hbnd := heps_bound ε hε_pos
    linarith
  -- Deduce `18 * √2 * S_D^2 ≤ R^3` from `648 * S_D^4 ≤ R^6`
  have hsq_le : (18 * Real.sqrt 2 * S_D ^ 2) ^ 2 ≤ (R ^ 3) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hlhs_nn : 0 ≤ 18 * Real.sqrt 2 * S_D ^ 2 := by positivity
  have hrhs_nn : 0 ≤ R ^ 3 := by positivity
  nlinarith [sq_nonneg (R ^ 3 - 18 * Real.sqrt 2 * S_D ^ 2)]

end MSS251

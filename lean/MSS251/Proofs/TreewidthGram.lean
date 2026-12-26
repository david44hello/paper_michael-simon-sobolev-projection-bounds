/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.ConvexPartitions

@[expose] public section

/-!
# MSS251.Proofs.TreewidthGram

Proof of the relabeled binary-cut partition lemma, the tree-decomposition Gram realization in
`ℝ^{n+4}`, and the deduction of Theorem 8.7 (`ch:thm:hinge-realization`, Order #19) from
Theorem 9.1 (`gc:thm:profiles`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251.TreewidthGram

/-! ### Part 1: Relabeled Binary Cut Tree Partition -/

private lemma convex_closedBall_zero_one {d' : ℕ} :
    Convex ℝ (Metric.closedBall (0 : Euc d') 1) := by
  intro x hx y hy a b ha hb hab
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
  calc
    ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp [norm_smul]
    _ = a * ‖x‖ + b * ‖y‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

private lemma convex_halfspace_le {d' : ℕ} (v : Euc d') (s : ℝ) :
    Convex ℝ {z : Euc d' | inner ℝ v z ≤ s} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * inner ℝ v x + b * inner ℝ v y
      ≤ a * s + b * s :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * s := (add_mul a b s).symm
    _ = s := by rw [hab, one_mul]

private lemma convex_halfspace_ge {d' : ℕ} (v : Euc d') (s : ℝ) :
    Convex ℝ {z : Euc d' | s ≤ inner ℝ v z} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    s = (a + b) * s := by rw [hab, one_mul]
    _ = a * s + b * s := add_mul a b s
    _ ≤ a * inner ℝ v x + b * inner ℝ v y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma volume_hyperplane_eq_zero {d' : ℕ} {v : Euc d'} (hv : ‖v‖ = 1) (s : ℝ) :
    volume {z : Euc d' | inner ℝ v z = s} = 0 := by
  let K : Submodule ℝ (Euc d') :=
    { carrier := {x : Euc d' | inner ℝ v x = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [mem_setOf_eq] at hx hy ⊢
        rw [inner_add_right, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [mem_setOf_eq] at hx ⊢
        rw [real_inner_smul_right, hx, mul_zero] }
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hvK : v ∈ K := htop ▸ Submodule.mem_top
    change inner ℝ v v = 0 at hvK
    rw [real_inner_self_eq_norm_sq, hv] at hvK
    norm_num at hvK
  have hpre : {z : Euc d' | inner ℝ v z = s} =
      (fun x => -(s • v) + x) ⁻¹' (K : Set (Euc d')) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe]
    change inner ℝ v z = s ↔ inner ℝ v (-(s • v) + z) = 0
    rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume K hK_ne]

private lemma relabeledCell_leaf {d d' : ℕ}
    (u' : (BinaryCutTree.leaf : BinaryCutTree d).InternalNode → Euc d') :
    (BinaryCutTree.leaf : BinaryCutTree d).relabeledCell u' .here =
      Metric.closedBall (0 : Euc d') 1 := by
  ext z
  simp only [BinaryCutTree.relabeledCell, mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
  intro _ k _
  cases k

private lemma relabeledCell_node_inLeft {d d' : ℕ}
    (u : Euc d) (hu : ‖u‖ = 1) (s : ℝ) (l r : BinaryCutTree d)
    (u' : (BinaryCutTree.node u hu s l r).InternalNode → Euc d') (i : l.Leaf) :
    (BinaryCutTree.node u hu s l r).relabeledCell u' (.inLeft i) =
      l.relabeledCell (fun k => u' (.inLeft k)) i ∩
        {z : Euc d' | inner ℝ (u' .root) z ≤ s} := by
  ext z
  simp only [BinaryCutTree.relabeledCell, BinaryCutTree.anc, mem_inter_iff, mem_setOf_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, hall⟩
    refine ⟨⟨hz, fun kl hkl => ?_⟩, ?_⟩
    · exact hall (.inLeft kl) hkl
    · have hroot := hall .root trivial
      simp only [BinaryCutTree.sgn, BinaryCutTree.level, one_mul, sub_nonpos] at hroot
      exact hroot
  · rintro ⟨⟨hz, hl⟩, hroot⟩
    refine ⟨hz, fun k hk => ?_⟩
    cases k with
    | root =>
      simp only [BinaryCutTree.sgn, BinaryCutTree.level, one_mul, sub_nonpos]
      exact hroot
    | inLeft kl => exact hl kl hk
    | inRight kr => exact False.elim hk

private lemma relabeledCell_node_inRight {d d' : ℕ}
    (u : Euc d) (hu : ‖u‖ = 1) (s : ℝ) (l r : BinaryCutTree d)
    (u' : (BinaryCutTree.node u hu s l r).InternalNode → Euc d') (i : r.Leaf) :
    (BinaryCutTree.node u hu s l r).relabeledCell u' (.inRight i) =
      r.relabeledCell (fun k => u' (.inRight k)) i ∩
        {z : Euc d' | s ≤ inner ℝ (u' .root) z} := by
  ext z
  simp only [BinaryCutTree.relabeledCell, BinaryCutTree.anc, mem_inter_iff, mem_setOf_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, hall⟩
    refine ⟨⟨hz, fun kr hkr => ?_⟩, ?_⟩
    · exact hall (.inRight kr) hkr
    · have hroot := hall .root trivial
      simp only [BinaryCutTree.sgn, BinaryCutTree.level] at hroot
      linarith
  · rintro ⟨⟨hz, hr⟩, hroot⟩
    refine ⟨hz, fun k hk => ?_⟩
    cases k with
    | root =>
      simp only [BinaryCutTree.sgn, BinaryCutTree.level]
      linarith
    | inLeft kl => exact False.elim hk
    | inRight kr => exact hr kr hk

private lemma relabeledCell_partition_leaf {d d' : ℕ} (T : BinaryCutTree d) :
    ∀ (u' : T.InternalNode → Euc d'), (∀ k, ‖u' k‖ = 1) →
      (∀ i : T.Leaf,
        IsClosed (T.relabeledCell u' i) ∧
        Convex ℝ (T.relabeledCell u' i) ∧
        T.relabeledCell u' i ⊆ Metric.closedBall (0 : Euc d') 1) ∧
      (⋃ i : T.Leaf, T.relabeledCell u' i) = Metric.closedBall (0 : Euc d') 1 ∧
      (∀ i j : T.Leaf, i ≠ j →
        volume (T.relabeledCell u' i ∩ T.relabeledCell u' j) = 0) := by
  induction T with
  | leaf =>
    intro u' _
    refine ⟨fun i => ?_, ?_, fun i j hne => ?_⟩
    · cases i
      rw [relabeledCell_leaf]
      exact ⟨Metric.isClosed_closedBall, convex_closedBall_zero_one, Subset.rfl⟩
    · ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        cases i
        rwa [relabeledCell_leaf] at hi
      · intro hz
        exact ⟨.here, by rwa [relabeledCell_leaf]⟩
    · cases i; cases j; exact absurd rfl hne
  | node u hu s l r ihl ihr =>
    intro u' hu'
    let ul := fun k => u' (.inLeft k)
    let ur := fun k => u' (.inRight k)
    obtain ⟨hl1, hl2, hl3⟩ := ihl ul (fun k => hu' (.inLeft k))
    obtain ⟨hr1, hr2, hr3⟩ := ihr ur (fun k => hu' (.inRight k))
    have hclosed_le : IsClosed {z : Euc d' | inner ℝ (u' .root) z ≤ s} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hclosed_ge : IsClosed {z : Euc d' | s ≤ inner ℝ (u' .root) z} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    refine ⟨fun i => ?_, ?_, fun i j hne => ?_⟩
    · cases i with
      | inLeft il =>
        rw [relabeledCell_node_inLeft]
        exact ⟨(hl1 il).1.inter hclosed_le,
          (hl1 il).2.1.inter (convex_halfspace_le (u' .root) s),
          inter_subset_left.trans (hl1 il).2.2⟩
      | inRight ir =>
        rw [relabeledCell_node_inRight]
        exact ⟨(hr1 ir).1.inter hclosed_ge,
          (hr1 ir).2.1.inter (convex_halfspace_ge (u' .root) s),
          inter_subset_left.trans (hr1 ir).2.2⟩
    · apply Subset.antisymm
      · refine iUnion_subset fun i => ?_
        cases i with
        | inLeft il =>
          rw [relabeledCell_node_inLeft]
          exact inter_subset_left.trans (hl1 il).2.2
        | inRight ir =>
          rw [relabeledCell_node_inRight]
          exact inter_subset_left.trans (hr1 ir).2.2
      · intro z hz
        rcases le_total (inner ℝ (u' .root) z) s with hle | hge
        · have hz' : z ∈ ⋃ il : l.Leaf, l.relabeledCell ul il := hl2.symm ▸ hz
          rcases mem_iUnion.mp hz' with ⟨il, hil⟩
          refine mem_iUnion.mpr ⟨.inLeft il, ?_⟩
          rw [relabeledCell_node_inLeft]
          exact ⟨hil, hle⟩
        · have hz' : z ∈ ⋃ ir : r.Leaf, r.relabeledCell ur ir := hr2.symm ▸ hz
          rcases mem_iUnion.mp hz' with ⟨ir, hir⟩
          refine mem_iUnion.mpr ⟨.inRight ir, ?_⟩
          rw [relabeledCell_node_inRight]
          exact ⟨hir, hge⟩
    · cases i with
      | inLeft il₁ =>
        cases j with
        | inLeft il₂ =>
          have hne' : il₁ ≠ il₂ := fun h => hne (congrArg BinaryCutTree.Leaf.inLeft h)
          refine measure_mono_null ?_ (hl3 il₁ il₂ hne')
          rw [relabeledCell_node_inLeft, relabeledCell_node_inLeft]
          exact fun z ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
        | inRight ir₂ =>
          refine measure_mono_null ?_ (volume_hyperplane_eq_zero (hu' .root) s)
          rw [relabeledCell_node_inLeft, relabeledCell_node_inRight]
          exact fun z ⟨⟨_, hle⟩, ⟨_, hge⟩⟩ => le_antisymm hle hge
      | inRight ir₁ =>
        cases j with
        | inLeft il₂ =>
          refine measure_mono_null ?_ (volume_hyperplane_eq_zero (hu' .root) s)
          rw [relabeledCell_node_inRight, relabeledCell_node_inLeft]
          exact fun z ⟨⟨_, hge⟩, ⟨_, hle⟩⟩ => le_antisymm hle hge
        | inRight ir₂ =>
          have hne' : ir₁ ≠ ir₂ := fun h => hne (congrArg BinaryCutTree.Leaf.inRight h)
          refine measure_mono_null ?_ (hr3 ir₁ ir₂ hne')
          rw [relabeledCell_node_inRight, relabeledCell_node_inRight]
          exact fun z ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩

theorem relabeledCell_partition
    {d d' : ℕ} (T : BinaryCutTree d)
    (u' : T.InternalNode → Euc d') (hu' : ∀ k, ‖u' k‖ = 1) :
    IsFiniteConvexPartition (Metric.closedBall (0 : Euc d') 1)
      (fun j : Fin T.numLeaves => T.relabeledCell u' (T.leafEquiv.symm j)) := by
  obtain ⟨h1, h2, h3⟩ := relabeledCell_partition_leaf T u' hu'
  refine ⟨fun j => h1 (T.leafEquiv.symm j), ?_, fun j₁ j₂ hne => ?_⟩
  · ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact (h1 (T.leafEquiv.symm j)).2.2 hj
    · intro hz
      have hz' : z ∈ ⋃ i : T.Leaf, T.relabeledCell u' i := h2.symm ▸ hz
      rcases mem_iUnion.mp hz' with ⟨i, hi⟩
      exact ⟨T.leafEquiv i, by simpa using hi⟩
  · exact h3 _ _ fun h => hne (T.leafEquiv.symm.injective h)

/-! ### Part 2: Linear Isometry Extension and Tree-Decomposition Gram Realization -/

private lemma norm_sq_add_of_inner_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h' : inner ℝ y x = 0 := by rw [real_inner_comm, h]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, h, h']
  ring

private lemma norm_sq_sum_orthonormal {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ι → H} (he : Orthonormal ℝ e) (c : ι → ℝ) :
    ‖∑ i : ι, c i • e i‖ ^ 2 = ∑ i : ι, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  have hterm : ∀ j : ι, inner ℝ (c i • e i) (c j • e j) = if j = i then (c i) ^ 2 else 0 := by
    intro j
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, real_inner_self_eq_norm_sq, he.1 j]
      ring
    · rw [if_neg hji, he.2 (Ne.symm hji), mul_zero, mul_zero]
  simp [hterm]

private lemma inner_eq_zero_of_mem_orthogonal {d : ℕ} {K : Submodule ℝ (Euc d)}
    {x y : Euc d} (hx : x ∈ K) (hy : y ∈ Kᗮ) : inner ℝ x y = 0 := by
  rw [Submodule.mem_orthogonal] at hy
  exact hy x hx

private lemma inner_linearIsometry_eq_zero_of_mem_range_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (f : E →ₗᵢ[ℝ] Euc d) (x : E) {y : Euc d}
    (hy : y ∈ (LinearMap.range f.toLinearMap)ᗮ) :
    inner ℝ (f x) y = 0 := by
  rw [Submodule.mem_orthogonal] at hy
  exact hy (f x) (LinearMap.mem_range.mpr ⟨x, rfl⟩)

private lemma norm_le_one_of_sq_add_sq {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hsq : a ^ 2 + b ^ 2 = c ^ 2) : a ≤ 1 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have ha2 : a ^ 2 ≤ 1 := by linarith [sq_nonneg b]
  nlinarith

private lemma orthonormalBasis_sum_inner {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, inner ℝ (b i) x • b i = x := by
  have hx : ∑ i : ι, (b.toBasis.repr x i) • b i = x := by
    simpa [b.coe_toBasis] using b.toBasis.sum_repr x
  have hcoeff : ∀ j : ι, inner ℝ (b j) x = b.toBasis.repr x j := by
    intro j
    conv_lhs => rw [← hx]
    rw [inner_sum]
    have hterm : ∀ i : ι, inner ℝ (b j) ((b.toBasis.repr x i) • b i) =
        if i = j then b.toBasis.repr x j else 0 := by
      intro i
      rw [real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · rw [if_neg hij, b.orthonormal.2 (Ne.symm hij), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  simp_rw [hcoeff]
  exact hx

private lemma exists_add_mem_orthogonal {d : ℕ} (K : Submodule ℝ (Euc d)) (x : Euc d) :
    ∃ u ∈ K, ∃ v ∈ Kᗮ, u + v = x := by
  let b := stdOrthonormalBasis ℝ K
  let u : Euc d := ∑ i, inner ℝ (b i : Euc d) x • (b i : Euc d)
  have hu : u ∈ K := Submodule.sum_mem K fun i _ => Submodule.smul_mem K _ (b i).2
  refine ⟨u, hu, x - u, ?_, by abel⟩
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy_eq : (⟨y, hy⟩ : K) = ∑ j, (b.toBasis.repr ⟨y, hy⟩ j) • b j := by
    simpa [b.coe_toBasis] using (b.toBasis.sum_repr ⟨y, hy⟩).symm
  have hy_coe : y = ∑ j, (b.toBasis.repr ⟨y, hy⟩ j) • (b j : Euc d) := by
    have := congrArg Subtype.val hy_eq
    simpa using this
  rw [hy_coe, sum_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_left, inner_sub_right]
  suffices h : inner ℝ (b j : Euc d) u = inner ℝ (b j : Euc d) x by rw [h, sub_self, mul_zero]
  dsimp only [u]
  rw [inner_sum]
  have hterm : ∀ i, inner ℝ (b j : Euc d) (inner ℝ (b i : Euc d) x • (b i : Euc d)) =
      if i = j then inner ℝ (b j : Euc d) x else 0 := by
    intro i
    rw [real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      have hn : ‖(b i : Euc d)‖ = 1 := b.orthonormal.1 i
      rw [if_pos rfl, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    · have h0 : inner ℝ (b j : Euc d) (b i : Euc d) = 0 := b.orthonormal.2 (Ne.symm hij)
      rw [if_neg hij, h0, mul_zero]
  simp [hterm]

private lemma finrank_add_finrank_orthogonal_euc {d : ℕ} (K : Submodule ℝ (Euc d)) :
    Module.finrank ℝ K + Module.finrank ℝ Kᗮ = d := by
  have hsup : K ⊔ Kᗮ = ⊤ := eq_top_iff.mpr fun x _ => by
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_mem_orthogonal K x
    exact Submodule.add_mem_sup hu hv
  have hinf : K ⊓ Kᗮ = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ => by
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_orthogonal hx1 hx2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq K Kᗮ
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
  exact h.symm

private noncomputable def linearIsometry_of_finrank_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) : E →ₗᵢ[ℝ] F := by
  let bE := stdOrthonormalBasis ℝ E
  let bF := stdOrthonormalBasis ℝ F
  have hF_orth : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E) => bF (Fin.castLE h i)) :=
    ⟨fun i => bF.orthonormal.1 _, fun i j hij =>
      bF.orthonormal.2 (fun heq => hij (Fin.castLE_injective h heq))⟩
  refine
    { toLinearMap :=
        { toFun := fun x => ∑ i, inner ℝ (bE i) x • bF (Fin.castLE h i)
          map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [real_inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      norm_map' := fun x => by
        change ‖∑ i, inner ℝ (bE i) x • bF (Fin.castLE h i)‖ = ‖x‖
        have hsq : ‖∑ i, inner ℝ (bE i) x • bF (Fin.castLE h i)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_sum_orthonormal hF_orth]
          conv_rhs => rw [← orthonormalBasis_sum_inner bE x, norm_sq_sum_orthonormal bE.orthonormal]
        nlinarith [norm_nonneg (∑ i, inner ℝ (bE i) x • bF (Fin.castLE h i)),
          norm_nonneg x] }

private noncomputable def embedEuc {k l : ℕ} (h : k ≤ l) : Euc k →ₗᵢ[ℝ] Euc l := by
  let bk := EuclideanSpace.basisFun (Fin k) ℝ
  let bl := EuclideanSpace.basisFun (Fin l) ℝ
  have hl_orth : Orthonormal ℝ (fun i : Fin k => bl (Fin.castLE h i)) :=
    ⟨fun i => bl.orthonormal.1 _, fun i j hij =>
      bl.orthonormal.2 (fun heq => hij (Fin.castLE_injective h heq))⟩
  refine
    { toLinearMap :=
        { toFun := fun x => ∑ i : Fin k, inner ℝ (bk i) x • bl (Fin.castLE h i)
          map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [real_inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      norm_map' := fun x => by
        change ‖∑ i : Fin k, inner ℝ (bk i) x • bl (Fin.castLE h i)‖ = ‖x‖
        have hsq : ‖∑ i : Fin k, inner ℝ (bk i) x • bl (Fin.castLE h i)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_sum_orthonormal hl_orth]
          conv_rhs => rw [← orthonormalBasis_sum_inner bk x, norm_sq_sum_orthonormal bk.orthonormal]
        nlinarith [norm_nonneg (∑ i : Fin k, inner ℝ (bk i) x • bl (Fin.castLE h i)),
          norm_nonneg x] }

private lemma linearIsometry_extend {d M : ℕ}
    {U W : Submodule ℝ (Euc d)} (hUW : U ≤ W)
    (hW : Module.finrank ℝ W ≤ M)
    (φ : U →ₗᵢ[ℝ] Euc M) :
    ∃ ψ : W →ₗᵢ[ℝ] Euc M, ∀ x : U, ψ ⟨x.1, hUW x.2⟩ = φ x := by
  let V : Submodule ℝ (Euc d) := W ⊓ Uᗮ
  have hUV_sup : U ⊔ V = W := by
    apply le_antisymm (sup_le hUW inf_le_left)
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_mem_orthogonal U w
    have hvW : v ∈ W := by
      have : u + v - u ∈ W := W.sub_mem hw (hUW hu)
      simpa using this
    exact Submodule.add_mem_sup hu ⟨hvW, hv⟩
  have hUV_inf : U ⊓ V = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, _, hxUperp⟩ => by
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_orthogonal hxU hxUperp)
  have hdim_UW : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUV_sup, hUV_inf, finrank_bot, add_zero] at h
    exact h.symm
  let R : Submodule ℝ (Euc M) := LinearMap.range φ.toLinearMap
  have hdim_R : Module.finrank ℝ R = Module.finrank ℝ U :=
    (LinearEquiv.ofInjective φ.toLinearMap φ.injective).finrank_eq.symm
  have hdim_Rperp : Module.finrank ℝ R + Module.finrank ℝ Rᗮ = M :=
    finrank_add_finrank_orthogonal_euc R
  have hdim_V : Module.finrank ℝ V ≤ Module.finrank ℝ Rᗮ := by omega
  let χ : V →ₗᵢ[ℝ] Rᗮ := linearIsometry_of_finrank_le hdim_V
  have hexists : ∀ w : W, ∃ p : U × V, p.1.1 + p.2.1 = w.1 := by
    intro w
    have hw : w.1 ∈ U ⊔ V := hUV_sup.symm ▸ w.2
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, huv⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
  have huniq : ∀ {p₁ p₂ : U × V}, p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 → p₁ = p₂ := by
    intro p₁ p₂ heq
    have hdiff : p₁.1.1 - p₂.1.1 = p₂.2.1 - p₁.2.1 := by
      have := congrArg (fun z => z - p₂.1.1 - p₁.2.1) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hmem : p₁.1.1 - p₂.1.1 ∈ U ⊓ V :=
      ⟨U.sub_mem p₁.1.2 p₂.1.2, hdiff ▸ V.sub_mem p₂.2.2 p₁.2.2⟩
    rw [hUV_inf, Submodule.mem_bot] at hmem
    have h1 : p₁.1 = p₂.1 := Subtype.ext (sub_eq_zero.mp hmem)
    have h2 : p₁.2 = p₂.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
    exact Prod.ext h1 h2
  let decomp : W → U × V := fun w => Classical.choose (hexists w)
  have hdecomp : ∀ w : W, (decomp w).1.1 + (decomp w).2.1 = w.1 :=
    fun w => Classical.choose_spec (hexists w)
  have hdecomp_add : ∀ w₁ w₂ : W, decomp (w₁ + w₂) =
      ((decomp w₁).1 + (decomp w₂).1, (decomp w₁).2 + (decomp w₂).2) := by
    intro w₁ w₂
    apply huniq
    change (decomp (w₁ + w₂)).1.1 + (decomp (w₁ + w₂)).2.1 =
      ((decomp w₁).1.1 + (decomp w₂).1.1) + ((decomp w₁).2.1 + (decomp w₂).2.1)
    rw [hdecomp (w₁ + w₂)]
    have h1 := hdecomp w₁
    have h2 := hdecomp w₂
    change w₁.1 + w₂.1 = _
    rw [← h1, ← h2]
    abel
  have hdecomp_smul : ∀ (r : ℝ) (w : W), decomp (r • w) =
      (r • (decomp w).1, r • (decomp w).2) := by
    intro r w
    apply huniq
    change (decomp (r • w)).1.1 + (decomp (r • w)).2.1 =
      r • (decomp w).1.1 + r • (decomp w).2.1
    rw [hdecomp (r • w), ← smul_add, hdecomp w]
    rfl
  let ψ : W →ₗᵢ[ℝ] Euc M :=
    { toLinearMap :=
        { toFun := fun w => φ (decomp w).1 + (χ (decomp w).2 : Euc M)
          map_add' := fun w₁ w₂ => by
            rw [hdecomp_add, map_add, map_add, Submodule.coe_add]
            abel
          map_smul' := fun r w => by
            rw [hdecomp_smul, map_smul, map_smul, Submodule.coe_smul, smul_add]
            rfl }
      norm_map' := fun w => by
        change ‖φ (decomp w).1 + (χ (decomp w).2 : Euc M)‖ = ‖w‖
        have horth_dom : inner ℝ ((decomp w).1 : Euc d) ((decomp w).2 : Euc d) = 0 :=
          inner_eq_zero_of_mem_orthogonal (decomp w).1.2 (decomp w).2.2.2
        have horth_cod : inner ℝ (φ (decomp w).1) (χ (decomp w).2 : Euc M) = 0 :=
          inner_linearIsometry_eq_zero_of_mem_range_orthogonal φ (decomp w).1 (χ (decomp w).2).2
        have hsq : ‖φ (decomp w).1 + (χ (decomp w).2 : Euc M)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [norm_sq_add_of_inner_zero horth_cod, φ.norm_map]
          have hχ_norm : ‖(χ (decomp w).2 : Euc M)‖ = ‖(decomp w).2‖ := χ.norm_map _
          rw [hχ_norm]
          have hw_eq : (w : Euc d) = ((decomp w).1 : Euc d) + ((decomp w).2 : Euc d) :=
            (hdecomp w).symm
          change ‖((decomp w).1 : Euc d)‖ ^ 2 + ‖((decomp w).2 : Euc d)‖ ^ 2 = ‖(w : Euc d)‖ ^ 2
          rw [hw_eq, norm_sq_add_of_inner_zero horth_dom]
        nlinarith [norm_nonneg (φ (decomp w).1 + (χ (decomp w).2 : Euc M)), norm_nonneg w] }
  refine ⟨ψ, fun x => ?_⟩
  have hdx : decomp ⟨x.1, hUW x.2⟩ = (x, 0) := by
    apply huniq
    rw [hdecomp]
    simp
  change φ (decomp ⟨x.1, hUW x.2⟩).1 + (χ (decomp ⟨x.1, hUW x.2⟩).2 : Euc M) = φ x
  rw [hdx]
  simp

private lemma linearIsometry_extend_equiv {D : ℕ}
    {U : Submodule ℝ (Euc D)} (φ : U →ₗᵢ[ℝ] Euc D) :
    ∃ O : Euc D ≃ₗᵢ[ℝ] Euc D, ∀ x : U, O x.1 = φ x := by
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Euc D)) ≤ D := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨ψ, hψ⟩ := linearIsometry_extend (le_top : U ≤ ⊤) htop φ
  let L : Euc D →ₗᵢ[ℝ] Euc D :=
    { toLinearMap :=
        { toFun := fun x => ψ ⟨x, Submodule.mem_top⟩
          map_add' := fun x y => by
            simpa using ψ.map_add ⟨x, Submodule.mem_top⟩ ⟨y, Submodule.mem_top⟩
          map_smul' := fun r x => by
            simpa using ψ.map_smul r ⟨x, Submodule.mem_top⟩ }
      norm_map' := fun x => ψ.norm_map ⟨x, Submodule.mem_top⟩ }
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp L.injective
  let e : Euc D ≃ₗ[ℝ] Euc D := LinearEquiv.ofBijective L.toLinearMap ⟨L.injective, hsurj⟩
  refine ⟨{ toLinearEquiv := e, norm_map' := L.norm_map }, fun x => ?_⟩
  exact hψ x

private lemma mem_span_finset_image_iff {α : Type*} {d : ℕ}
    (S : Finset α) (f : α → Euc d) (x : Euc d) :
    x ∈ Submodule.span ℝ (f '' (S : Set α)) ↔
      ∃ c : S → ℝ, ∑ a : S, c a • f a.1 = x := by
  constructor
  · intro hx
    refine Submodule.span_induction
      (mem := fun y hy => ?_)
      (zero := ⟨0, by simp⟩)
      (add := fun y z _ _ hy hz => ?_)
      (smul := fun r y _ hy => ?_)
      hx
    · rcases hy with ⟨a, ha, rfl⟩
      classical
      refine ⟨fun b => if b = ⟨a, ha⟩ then 1 else 0, ?_⟩
      simp [ite_smul]
    · rcases hy with ⟨cy, rfl⟩
      rcases hz with ⟨cz, rfl⟩
      exact ⟨fun b => cy b + cz b, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rcases hy with ⟨cy, rfl⟩
      exact ⟨fun b => r * cy b, by simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, a.2, rfl⟩)

private lemma gram_eq_exists_linearIsometry {α : Type*} {d M : ℕ}
    (S : Finset α) (f : α → Euc d) (g : α → Euc M)
    (hgram : ∀ a ∈ S, ∀ b ∈ S, inner ℝ (g a) (g b) = inner ℝ (f a) (f b)) :
    ∃ φ : Submodule.span ℝ (f '' (S : Set α)) →ₗᵢ[ℝ] Euc M,
      ∀ a (ha : a ∈ S), φ ⟨f a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ = g a := by
  classical
  let U : Submodule ℝ (Euc d) := Submodule.span ℝ (f '' (S : Set α))
  have hnorm_sum : ∀ c : S → ℝ,
      ‖∑ a : S, c a • g a.1‖ = ‖∑ a : S, c a • f a.1‖ := by
    intro c
    have hsq : ‖∑ a : S, c a • g a.1‖ ^ 2 = ‖∑ a : S, c a • f a.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, hgram a.1 a.2 b.1 b.2]
    nlinarith [norm_nonneg (∑ a : S, c a • g a.1), norm_nonneg (∑ a : S, c a • f a.1)]
  have hwell : ∀ c₁ c₂ : S → ℝ,
      ∑ a : S, c₁ a • f a.1 = ∑ a : S, c₂ a • f a.1 →
      ∑ a : S, c₁ a • g a.1 = ∑ a : S, c₂ a • g a.1 := by
    intro c₁ c₂ hEq
    have hdiff : ∑ a : S, (c₁ a - c₂ a) • f a.1 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
    have h0 : ‖∑ a : S, (c₁ a - c₂ a) • g a.1‖ = 0 := by
      rw [hnorm_sum, hdiff, norm_zero]
    have h0' : ∑ a : S, (c₁ a - c₂ a) • g a.1 = 0 := norm_eq_zero.mp h0
    simp only [sub_smul, Finset.sum_sub_distrib] at h0'
    exact sub_eq_zero.mp h0'
  have hex : ∀ x : U, ∃ c : S → ℝ, ∑ a : S, c a • f a.1 = x.1 :=
    fun x => (mem_span_finset_image_iff S f x.1).mp x.2
  let coeff : U → (S → ℝ) := fun x => Classical.choose (hex x)
  have hcoeff : ∀ x : U, ∑ a : S, coeff x a • f a.1 = x.1 :=
    fun x => Classical.choose_spec (hex x)
  let φ : U →ₗᵢ[ℝ] Euc M :=
    { toLinearMap :=
        { toFun := fun x => ∑ a : S, coeff x a • g a.1
          map_add' := fun x y => by
            have hsum : ∑ a : S, coeff (x + y) a • f a.1 =
                ∑ a : S, (coeff x a + coeff y a) • f a.1 := by
              rw [hcoeff (x + y)]
              simp only [add_smul, Finset.sum_add_distrib, hcoeff x, hcoeff y]
              rfl
            rw [hwell _ _ hsum]
            simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            have hsum : ∑ a : S, coeff (r • x) a • f a.1 =
                ∑ a : S, (r * coeff x a) • f a.1 := by
              rw [hcoeff (r • x)]
              simp only [mul_smul, ← Finset.smul_sum, hcoeff x]
              rfl
            rw [hwell _ _ hsum]
            simp [mul_smul, Finset.smul_sum] }
      norm_map' := fun x => by
        change ‖∑ a : S, coeff x a • g a.1‖ = ‖x‖
        rw [hnorm_sum, hcoeff x]
        rfl }
  refine ⟨φ, fun a ha => ?_⟩
  change ∑ b : S, coeff ⟨f a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ b • g b.1 = g a
  have hsum : ∑ b : S, coeff ⟨f a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ b • f b.1 =
      ∑ b : S, (if b = ⟨a, ha⟩ then (1 : ℝ) else 0) • f b.1 := by
    rw [hcoeff]
    simp [ite_smul]
  rw [hwell _ _ hsum]
  simp [ite_smul]

private lemma walk_cases_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (h : G.Adj u w) (q : G.Walk w v), p = SimpleGraph.Walk.cons h q := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h q => exact ⟨_, h, q, rfl⟩

theorem treeDecomposition_gram_realize
    {n d : ℕ} (T : BinaryCutTree d)
    (N : T.Leaf → Finset T.InternalNode)
    (td : TreeDecomposition (cooccurrenceGraph T N))
    (hbag : ∀ t : Fin td.B,
      Module.finrank ℝ
        (Submodule.span ℝ ((fun k => T.normal k) '' (td.bag t : Set T.InternalNode))) ≤
        n + 4) :
    ∃ u' : T.InternalNode → Euc (n + 4),
      (∀ k, ‖u' k‖ = 1) ∧
      (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
        inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l)) := by
  classical
  let r : Fin td.B := ⟨0, td.hB⟩
  let P : (t : Fin td.B) → td.G_tree.Walk r t :=
    fun t => Classical.choose (td.h_tree.existsUnique_path r t)
  have hP_path : ∀ t : Fin td.B, (P t).IsPath :=
    fun t => (Classical.choose_spec (td.h_tree.existsUnique_path r t)).1
  have hP_uniq : ∀ (t : Fin td.B) (q : td.G_tree.Walk r t), q.IsPath → q = P t :=
    fun t q hq => (Classical.choose_spec (td.h_tree.existsUnique_path r t)).2 q hq
  have hpath_eq : ∀ {u v : Fin td.B} {p q : td.G_tree.Walk u v},
      p.IsPath → q.IsPath → p = q := by
    intro u v p q hp hq
    obtain ⟨w, _, huniq⟩ := td.h_tree.existsUnique_path u v
    exact (huniq p hp).trans (huniq q hq).symm
  let PrefixClosed (S : Finset (Fin td.B)) : Prop :=
    r ∈ S ∧ ∀ t ∈ S, ∀ s ∈ (P t).support, s ∈ S
  let Inv (S : Finset (Fin td.B)) : Prop :=
    ∃ u' : T.InternalNode → Euc (n + 4),
      ∀ t ∈ S, ∀ k ∈ td.bag t, ∀ l ∈ td.bag t,
        inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l)
  have hgrow : ∀ m : ℕ, 1 ≤ m → m ≤ td.B →
      ∃ S : Finset (Fin td.B), S.card = m ∧ PrefixClosed S ∧ Inv S := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ hmB
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{r}, by simp, ?_, ?_⟩
        · refine ⟨Finset.mem_singleton_self r, fun t ht s hs => ?_⟩
          rw [Finset.mem_singleton.mp ht] at hs
          have hPr : P r = SimpleGraph.Walk.nil :=
            (hP_uniq r SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
          rw [hPr] at hs
          simpa using hs
        · let φ₀ : (⊥ : Submodule ℝ (Euc d)) →ₗᵢ[ℝ] Euc (n + 4) :=
            { toLinearMap := 0
              norm_map' := fun x => by
                have hx : x = 0 := Subtype.ext (by have h := x.2; rw [Submodule.mem_bot] at h; exact h)
                subst hx; simp }
          obtain ⟨ψ, _⟩ := linearIsometry_extend (bot_le : (⊥ : Submodule ℝ (Euc d)) ≤
            Submodule.span ℝ ((fun k => T.normal k) '' (td.bag r : Set T.InternalNode)))
            (hbag r) φ₀
          refine ⟨fun k => if hk : k ∈ td.bag r then
              ψ ⟨T.normal k, Submodule.subset_span ⟨k, hk, rfl⟩⟩ else 0, ?_⟩
          intro t ht k hk l hl
          rw [Finset.mem_singleton.mp ht] at hk hl
          simp only [dif_pos hk, dif_pos hl]
          exact ψ.inner_map_map _ _
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨S, hScard, ⟨hrS, hSpref⟩, ⟨u', hu'⟩⟩ := ih hm1 (by omega)
        let rem : Finset (Fin td.B) := Finset.univ.filter fun t => t ∉ S
        have hrem_nonempty : rem.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hSuniv : S = Finset.univ := by
            ext t
            simp only [Finset.mem_univ, iff_true]
            by_contra ht
            have : t ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
            rw [hempty] at this
            exact Finset.notMem_empty t this
          rw [hSuniv, Finset.card_univ, Fintype.card_fin] at hScard
          omega
        obtain ⟨t_new, ht_new_rem, ht_new_min⟩ :=
          Finset.exists_min_image rem (fun t => (P t).length) hrem_nonempty
        have ht_new_not_S : t_new ∉ S := (Finset.mem_filter.mp ht_new_rem).2
        have ht_new_ne_r : t_new ≠ r := fun h => ht_new_not_S (h ▸ hrS)
        obtain ⟨t_par, hadj, rest, hrev_eq⟩ := walk_cases_ne (P t_new).reverse ht_new_ne_r
        have hrev_path : (P t_new).reverse.IsPath := (hP_path t_new).reverse
        have hrest_path : rest.IsPath := by
          rw [hrev_eq] at hrev_path
          exact hrev_path.of_cons
        have hrest_rev_eq : rest.reverse = P t_par :=
          hP_uniq t_par rest.reverse hrest_path.reverse
        have hlen_lt : (P t_par).length < (P t_new).length := by
          have h1 : (P t_new).length = (P t_new).reverse.length :=
            ((P t_new).length_reverse).symm
          rw [h1, hrev_eq, SimpleGraph.Walk.length_cons, ← rest.length_reverse, hrest_rev_eq]
          omega
        have ht_par_S : t_par ∈ S := by
          by_contra hnotS
          have hmem_rem : t_par ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ t_par, hnotS⟩
          have hle := ht_new_min t_par hmem_rem
          omega
        have hPref_ins : PrefixClosed (insert t_new S) := by
          refine ⟨Finset.mem_insert_of_mem hrS, fun t ht s hs => ?_⟩
          rcases Finset.mem_insert.mp ht with hteq | htS
          · rw [hteq] at hs
            have hs' : s ∈ (P t_new).reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
              exact hs
            rw [hrev_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hs'
            rcases hs' with hs_eq | hs_rest
            · rw [hs_eq]
              exact Finset.mem_insert_self t_new S
            · have hs_par : s ∈ (P t_par).support := by
                rw [← hrest_rev_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse]
                exact hs_rest
              exact Finset.mem_insert_of_mem (hSpref t_par ht_par_S s hs_par)
          · exact Finset.mem_insert_of_mem (hSpref t htS s hs)
        have hrip : ∀ t ∈ S, ∀ k, k ∈ td.bag t_new → k ∈ td.bag t → k ∈ td.bag t_par := by
          intro t htS k hk_new hk_t
          obtain ⟨w, hw_bag⟩ := td.connected_occ k t_new t hk_new hk_t
          let w_p := w.toPath
          have hw_p_bag : ∀ s ∈ w_p.1.support, k ∈ td.bag s :=
            fun s hs => hw_bag s (SimpleGraph.Walk.support_toPath_subset w hs)
          let u_walk := ((P t_par).reverse.append (P t)).toPath
          have hu_sub_S : ∀ s ∈ u_walk.1.support, s ∈ S := by
            intro s hs
            have hs' := SimpleGraph.Walk.support_toPath_subset _ hs
            rw [SimpleGraph.Walk.mem_support_append_iff] at hs'
            rcases hs' with hs_par | hs_t
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hs_par
              exact hSpref t_par ht_par_S s hs_par
            · exact hSpref t htS s hs_t
          have ht_new_not_u : t_new ∉ u_walk.1.support :=
            fun hmem => ht_new_not_S (hu_sub_S t_new hmem)
          have hcons_path : (SimpleGraph.Walk.cons hadj u_walk.1).IsPath := by
            rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨u_walk.2, ht_new_not_u⟩
          have hwp_eq : w_p.1 = SimpleGraph.Walk.cons hadj u_walk.1 :=
            hpath_eq w_p.2 hcons_path
          have ht_par_mem : t_par ∈ w_p.1.support := by
            rw [hwp_eq, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem t_new u_walk.1.start_mem_support
          exact hw_p_bag t_par ht_par_mem
        let A : Finset T.InternalNode := td.bag t_new ∩ td.bag t_par
        have hgram_A : ∀ a ∈ A, ∀ b ∈ A,
            inner ℝ (u' a) (u' b) = inner ℝ (T.normal a) (T.normal b) := by
          intro a ha b hb
          exact hu' t_par ht_par_S a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
        obtain ⟨φ, hφ⟩ := gram_eq_exists_linearIsometry A T.normal u' hgram_A
        have hUW : Submodule.span ℝ ((fun k => T.normal k) '' (A : Set T.InternalNode)) ≤
            Submodule.span ℝ ((fun k => T.normal k) '' (td.bag t_new : Set T.InternalNode)) := by
          refine Submodule.span_mono ?_
          intro x hx
          rcases hx with ⟨k, hk, rfl⟩
          exact ⟨k, (Finset.mem_inter.mp hk).1, rfl⟩
        obtain ⟨ψ, hψ⟩ := linearIsometry_extend hUW (hbag t_new) φ
        let u'' : T.InternalNode → Euc (n + 4) := fun k =>
          if hk : k ∈ td.bag t_new then
            ψ ⟨T.normal k, Submodule.subset_span ⟨k, hk, rfl⟩⟩
          else u' k
        have hu''_S : ∀ t ∈ S, ∀ k ∈ td.bag t, u'' k = u' k := by
          intro t htS k hk_t
          dsimp only [u'']
          split_ifs with hk_new
          · have hk_par : k ∈ td.bag t_par := hrip t htS k hk_new hk_t
            have hk_A : k ∈ A := Finset.mem_inter.mpr ⟨hk_new, hk_par⟩
            have h1 := hψ ⟨T.normal k, Submodule.subset_span ⟨k, hk_A, rfl⟩⟩
            have h2 := hφ k hk_A
            exact h1.trans h2
          · rfl
        refine ⟨insert t_new S, ?_, hPref_ins, u'', ?_⟩
        · simp [ht_new_not_S, hScard]
        · intro t ht k hk l hl
          rcases Finset.mem_insert.mp ht with hteq | htS
          · rw [hteq] at hk hl
            simp only [u'', dif_pos hk, dif_pos hl]
            exact ψ.inner_map_map _ _
          · rw [hu''_S t htS k hk, hu''_S t htS l hl]
            exact hu' t htS k hk l hl
  obtain ⟨S, hScard, _, u', hu'⟩ := hgrow td.B td.hB le_rfl
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
  have hu'_all : ∀ t : Fin td.B, ∀ k ∈ td.bag t, ∀ l ∈ td.bag t,
      inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l) := by
    intro t k hk l hl
    exact hu' t (hSuniv ▸ Finset.mem_univ t) k hk l hl
  refine ⟨u', fun k => ?_, fun i k hk l hl => ?_⟩
  · obtain ⟨t, ht⟩ := td.cover_vert k
    have hsq : ‖u' k‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hu'_all t k ht k ht, real_inner_self_eq_norm_sq,
        T.norm_normal k]
    nlinarith [norm_nonneg (u' k)]
  · by_cases hkl : k = l
    · subst hkl
      obtain ⟨t, ht⟩ := td.cover_vert k
      exact hu'_all t k ht k ht
    · have hadj : (cooccurrenceGraph T N).Adj k l := ⟨hkl, i, hk, hl⟩
      obtain ⟨t, hkt, hlt⟩ := td.cover_edge k l hadj
      exact hu'_all t k hkt l hlt

/-! ### Part 3: Deduction of Theorem 8.7 from Theorem 9.1 -/

private lemma muHE_image_of_isometry {n d₁ d₂ : ℕ}
    {f : Euc d₁ → Euc d₂} (hf : Isometry f) (s : Set (Euc d₁)) :
    μHE[n] (f '' s) = μHE[n] s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  rw [hf.hausdorffMeasure_image (Or.inl (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)) s]

private lemma muHE_closedBall_lt_top (n : ℕ) :
    μHE[n] (Metric.closedBall (0 : Euc n) 1) < ⊤ := by
  have hmu : (μHE[Module.finrank ℝ (Euc n)] : Measure (Euc n)) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [finrank_euclideanSpace_fin] at hmu
  rw [hmu]
  exact (isCompact_closedBall (0 : Euc n) 1).measure_lt_top

private lemma muHE_section_le_ball {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1)
    {b : Euc d} (hb : b ∈ Pᗮ) :
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) ≤
      μHE[n] (Metric.closedBall (0 : Euc n) 1) := by
  let e_n := EuclideanSpace.basisFun (Fin n) ℝ
  let bP := stdOrthonormalBasis ℝ P
  let eqv : Fin n ≃ Fin (Module.finrank ℝ P) := finCongr hP.symm
  have hbP_orth : Orthonormal ℝ (fun j : Fin n => (bP (eqv j) : Euc d)) :=
    ⟨fun j => bP.orthonormal.1 (eqv j), fun j₁ j₂ hne =>
      bP.orthonormal.2 (fun h => hne (eqv.injective h))⟩
  let L : Euc n →ₗᵢ[ℝ] Euc d :=
    { toLinearMap :=
        { toFun := fun y => ∑ j : Fin n, inner ℝ (e_n j) y • (bP (eqv j) : Euc d)
          map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [real_inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      norm_map' := fun y => by
        change ‖∑ j : Fin n, inner ℝ (e_n j) y • (bP (eqv j) : Euc d)‖ = ‖y‖
        have hsq : ‖∑ j : Fin n, inner ℝ (e_n j) y • (bP (eqv j) : Euc d)‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [norm_sq_sum_orthonormal hbP_orth]
          conv_rhs => rw [← orthonormalBasis_sum_inner e_n y, norm_sq_sum_orthonormal e_n.orthonormal]
        nlinarith [norm_nonneg (∑ j : Fin n, inner ℝ (e_n j) y • (bP (eqv j) : Euc d)),
          norm_nonneg y] }
  let f : Euc n → Euc d := fun y => b + L y
  have hf : Isometry f := Isometry.of_dist_eq fun y₁ y₂ => by
    simp only [f, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, L.norm_map]
  have hsub : C ∩ ((fun x => b + x) '' (P : Set (Euc d))) ⊆
      f '' Metric.closedBall (0 : Euc n) 1 := by
    rintro z ⟨hzC, x, hxP, rfl⟩
    have hnorm_bz : ‖b + x‖ ≤ 1 := by
      have := hC hzC
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have horth : inner ℝ x b = 0 := inner_eq_zero_of_mem_orthogonal hxP hb
    have hnorm_x : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
        rw [add_comm b x, norm_sq_add_of_inner_zero horth]
      exact norm_le_one_of_sq_add_sq (norm_nonneg x) (norm_nonneg (b + x)) hnorm_bz hsq
    let y : Euc n := ∑ j : Fin n, inner ℝ (bP (eqv j) : Euc d) x • e_n j
    have hinner_y : ∀ j : Fin n, inner ℝ (e_n j) y = inner ℝ (bP (eqv j) : Euc d) x := by
      intro j
      dsimp only [y]
      rw [inner_sum]
      have hterm : ∀ k : Fin n,
          inner ℝ (e_n j) (inner ℝ (bP (eqv k) : Euc d) x • e_n k) =
            if k = j then inner ℝ (bP (eqv j) : Euc d) x else 0 := by
        intro k
        rw [real_inner_smul_right]
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl, real_inner_self_eq_norm_sq, e_n.orthonormal.1 k, one_pow, mul_one]
        · rw [if_neg hkj, e_n.orthonormal.2 (Ne.symm hkj), mul_zero]
      simp [hterm]
    have hLy : L y = x := by
      change ∑ j : Fin n, inner ℝ (e_n j) y • (bP (eqv j) : Euc d) = x
      simp_rw [hinner_y]
      have hsum : ∑ j : Fin n, inner ℝ (bP (eqv j) : Euc d) x • (bP (eqv j) : Euc d) =
          ∑ k : Fin (Module.finrank ℝ P), inner ℝ (bP k : Euc d) x • (bP k : Euc d) :=
        Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum]
      have hx_eq : ∑ k : Fin (Module.finrank ℝ P),
          inner ℝ (bP k) (⟨x, hxP⟩ : P) • bP k = ⟨x, hxP⟩ :=
        orthonormalBasis_sum_inner bP ⟨x, hxP⟩
      have := congrArg Subtype.val hx_eq
      simpa using this
    refine ⟨y, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      rw [← L.norm_map y, hLy]
      exact hnorm_x
    · simp [f, hLy]
  calc
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))
      ≤ μHE[n] (f '' Metric.closedBall (0 : Euc n) 1) := measure_mono hsub
    _ = μHE[n] (Metric.closedBall (0 : Euc n) 1) := muHE_image_of_isometry hf _

private lemma bddAbove_maxParallelSection {n d : ℕ}
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n)
    {C : Set (Euc d)} (hC : C ⊆ Metric.closedBall (0 : Euc d) 1) :
    BddAbove {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal} := by
  refine ⟨(μHE[n] (Metric.closedBall (0 : Euc n) 1)).toReal, ?_⟩
  rintro v ⟨b, hb, rfl⟩
  exact ENNReal.toReal_mono (ne_of_lt (muHE_closedBall_lt_top n))
    (muHE_section_le_ball P hP hC hb)

private lemma finrank_map_linearIsometry {d₁ d₂ : ℕ}
    (f : Euc d₁ →ₗᵢ[ℝ] Euc d₂) (S : Submodule ℝ (Euc d₁)) :
    Module.finrank ℝ (S.map f.toLinearMap) = Module.finrank ℝ S := by
  have hinj : Function.Injective (f.toLinearMap.comp S.subtype) :=
    f.injective.comp Subtype.val_injective
  have hrange : LinearMap.range (f.toLinearMap.comp S.subtype) = S.map f.toLinearMap := by
    ext y
    simp [LinearMap.mem_range, Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm

theorem thm_8_7_from_thm_9_1
    {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d)
    (h91 : ∀ (d'' : ℕ), n ≤ d'' →
      ∀ (M : ℕ) (C : Fin M → Set (Euc d'')) (P : Fin M → Submodule ℝ (Euc d'')),
        IsFiniteConvexPartition (Metric.closedBall (0 : Euc d'') 1) C →
        (∀ i, Module.finrank ℝ (P i) = n) →
        (∀ i, (interior (C i)).Nonempty → HasCuttingRankAtMost (n + 4) (C i)) →
        omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i))
    (T : BinaryCutTree d)
    (P : T.Leaf → Submodule ℝ (Euc d))
    (hP_dim : ∀ i, Module.finrank ℝ (P i) = n)
    (N : T.Leaf → Finset T.InternalNode)
    (hN_sub : ∀ i, N i ⊆ T.anc i) :
    ((∃ (d' : ℕ) (u' : T.InternalNode → Euc d'),
        (∀ k, ‖u' k‖ = 1) ∧
        (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
          inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l)) ∧
        (∀ i : T.Leaf,
          (interior (T.relabeledCell u' i)).Nonempty →
          HasCuttingRankAtMost (n + 4) (T.relabeledCell u' i))) →
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i)) ∧
      omega n - ∑ i : T.Leaf,
          (maxParallelSection n (P i) (T.cellSubset i (N i)) -
            maxParallelSection n (P i) (T.cell i)) ≤
        ∑ i : T.Leaf, maxParallelSection n (P i) (T.cell i)) ∧
    ((∃ td : TreeDecomposition (cooccurrenceGraph T N),
        ∀ t : Fin td.B,
          Module.finrank ℝ
            (Submodule.span ℝ ((fun k => T.normal k) '' (td.bag t : Set T.InternalNode))) ≤
            n + 4) →
      (∃ u' : T.InternalNode → Euc (n + 4),
        (∀ k, ‖u' k‖ = 1) ∧
        (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
          inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l))) ∧
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i))) := by
  have hpart1 :
      (∃ (d' : ℕ) (u' : T.InternalNode → Euc d'),
          (∀ k, ‖u' k‖ = 1) ∧
          (∀ i : T.Leaf, ∀ k ∈ N i, ∀ l ∈ N i,
            inner ℝ (u' k) (u' l) = inner ℝ (T.normal k) (T.normal l)) ∧
          (∀ i : T.Leaf,
            (interior (T.relabeledCell u' i)).Nonempty →
            HasCuttingRankAtMost (n + 4) (T.relabeledCell u' i))) →
        omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i)) := by
    rintro ⟨d', u', hu'_norm, hu'_gram, hu'_cut⟩
    let D : ℕ := max d d'
    have hdD : d ≤ D := le_max_left d d'
    have hd'D : d' ≤ D := le_max_right d d'
    have hnD : n ≤ D := le_trans hd hdD
    let ι₁ : Euc d →ₗᵢ[ℝ] Euc D := embedEuc hdD
    let ι₂ : Euc d' →ₗᵢ[ℝ] Euc D := embedEuc hd'D
    let u'' : T.InternalNode → Euc D := fun k => ι₂ (u' k)
    have hu''_norm : ∀ k, ‖u'' k‖ = 1 := fun k => by
      dsimp only [u'']
      rw [ι₂.norm_map, hu'_norm k]
    have hdecomp_ι : ∀ {k : ℕ} (ι : Euc k →ₗᵢ[ℝ] Euc D) (z : Euc D),
        ∃ (x : Euc k) (y : Euc D), y ∈ (LinearMap.range ι.toLinearMap)ᗮ ∧ ι x + y = z := by
      intro k ι z
      obtain ⟨u, hu, y, hy, huy⟩ := exists_add_mem_orthogonal (LinearMap.range ι.toLinearMap) z
      rcases hu with ⟨x, rfl⟩
      exact ⟨x, y, hy, huy⟩
    have hu''_cut : ∀ i : T.Leaf,
        (interior (T.relabeledCell u'' i)).Nonempty →
        HasCuttingRankAtMost (n + 4) (T.relabeledCell u'' i) := by
      intro i ⟨z₀, hz₀⟩
      have hnhds : T.relabeledCell u'' i ∈ nhds z₀ := mem_interior_iff_mem_nhds.mp hz₀
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
      obtain ⟨x₀, y₀, hy₀, hz₀_eq⟩ := hdecomp_ι ι₂ z₀
      have hx₀_ball : Metric.ball x₀ ε ⊆ T.relabeledCell u' i := by
        intro x hx
        have hdist : dist (ι₂ x + y₀) z₀ < ε := by
          rw [← hz₀_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, ι₂.norm_map,
            ← dist_eq_norm]
          exact Metric.mem_ball.mp hx
        have hz_mem : ι₂ x + y₀ ∈ T.relabeledCell u'' i := hball hdist
        rcases hz_mem with ⟨hz_ball, hz_ineq⟩
        have horth : inner ℝ (ι₂ x) y₀ = 0 :=
          inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ x hy₀
        have hx_norm : ‖x‖ ≤ 1 := by
          have hzn : ‖ι₂ x + y₀‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
          have hsq : ‖x‖ ^ 2 + ‖y₀‖ ^ 2 = ‖ι₂ x + y₀‖ ^ 2 := by
            rw [norm_sq_add_of_inner_zero horth, ι₂.norm_map]
          exact norm_le_one_of_sq_add_sq (norm_nonneg x) (norm_nonneg (ι₂ x + y₀)) hzn hsq
        refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm, fun k hk => ?_⟩
        have hinner : inner ℝ (u'' k) (ι₂ x + y₀) = inner ℝ (u' k) x := by
          dsimp only [u'']
          rw [inner_add_right, ι₂.inner_map_map,
            inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ (u' k) hy₀, add_zero]
        have := hz_ineq k hk
        rwa [hinner] at this
      have hx₀_int : x₀ ∈ interior (T.relabeledCell u' i) :=
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, hx₀_ball⟩)
      obtain ⟨m, v, s, hv_rank, hv_eq⟩ := hu'_cut i ⟨x₀, hx₀_int⟩
      refine ⟨m, fun a => ι₂ (v a), s, ?_, ?_⟩
      · have hspan : Submodule.span ℝ (Set.range fun a => ι₂ (v a)) =
            (Submodule.span ℝ (Set.range v)).map ι₂.toLinearMap := by
          rw [Submodule.map_span]
          congr 1
          ext y
          simp
        rw [hspan, finrank_map_linearIsometry]
        exact hv_rank
      · ext z
        simp only [BinaryCutTree.relabeledCell, mem_inter_iff, mem_setOf_eq]
        obtain ⟨x, y, hy, rfl⟩ := hdecomp_ι ι₂ z
        have horth : inner ℝ (ι₂ x) y = 0 :=
          inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ x hy
        constructor
        · rintro ⟨hz_ball, hall⟩
          refine ⟨hz_ball, fun a => ?_⟩
          have hx_ball : x ∈ Metric.closedBall (0 : Euc d') 1 := by
            have hzn : ‖ι₂ x + y‖ ≤ 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
            have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖ι₂ x + y‖ ^ 2 := by
              rw [norm_sq_add_of_inner_zero horth, ι₂.norm_map]
            have hx_norm : ‖x‖ ≤ 1 :=
              norm_le_one_of_sq_add_sq (norm_nonneg x) (norm_nonneg (ι₂ x + y)) hzn hsq
            simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm
          have hx_cell : x ∈ T.relabeledCell u' i := by
            refine ⟨hx_ball, fun k hk => ?_⟩
            have hinner : inner ℝ (u'' k) (ι₂ x + y) = inner ℝ (u' k) x := by
              dsimp only [u'']
              rw [inner_add_right, ι₂.inner_map_map,
                inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ (u' k) hy, add_zero]
            have := hall k hk
            rwa [hinner] at this
          rw [hv_eq] at hx_cell
          have hinner_v : inner ℝ (ι₂ (v a)) (ι₂ x + y) = inner ℝ (v a) x := by
            rw [inner_add_right, ι₂.inner_map_map,
              inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ (v a) hy, add_zero]
          rw [hinner_v]
          exact hx_cell.2 a
        · rintro ⟨hz_ball, hall⟩
          refine ⟨hz_ball, fun k hk => ?_⟩
          have hx_ball : x ∈ Metric.closedBall (0 : Euc d') 1 := by
            have hzn : ‖ι₂ x + y‖ ≤ 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
            have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖ι₂ x + y‖ ^ 2 := by
              rw [norm_sq_add_of_inner_zero horth, ι₂.norm_map]
            have hx_norm : ‖x‖ ≤ 1 :=
              norm_le_one_of_sq_add_sq (norm_nonneg x) (norm_nonneg (ι₂ x + y)) hzn hsq
            simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm
          have hx_rhs : x ∈ Metric.closedBall (0 : Euc d') 1 ∩
              {w : Euc d' | ∀ a : Fin m, inner ℝ (v a) w ≤ s a} := by
            refine ⟨hx_ball, fun a => ?_⟩
            have hinner_v : inner ℝ (ι₂ (v a)) (ι₂ x + y) = inner ℝ (v a) x := by
              rw [inner_add_right, ι₂.inner_map_map,
                inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ (v a) hy, add_zero]
            have := hall a
            rwa [hinner_v] at this
          rw [← hv_eq] at hx_rhs
          have hinner : inner ℝ (u'' k) (ι₂ x + y) = inner ℝ (u' k) x := by
            dsimp only [u'']
            rw [inner_add_right, ι₂.inner_map_map,
              inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₂ (u' k) hy, add_zero]
          rw [hinner]
          exact hx_rhs.2 k hk
    have hO_exists : ∀ i : T.Leaf, ∃ O : Euc D ≃ₗᵢ[ℝ] Euc D,
        ∀ k ∈ N i, O (ι₁ (T.normal k)) = u'' k := by
      intro i
      have hgram_i : ∀ a ∈ N i, ∀ b ∈ N i,
          inner ℝ (u'' a) (u'' b) = inner ℝ (ι₁ (T.normal a)) (ι₁ (T.normal b)) := by
        intro a ha b hb
        dsimp only [u'']
        rw [ι₂.inner_map_map, ι₁.inner_map_map]
        exact hu'_gram i a ha b hb
      obtain ⟨φ, hφ⟩ := gram_eq_exists_linearIsometry (N i) (fun k => ι₁ (T.normal k)) u'' hgram_i
      obtain ⟨O, hO⟩ := linearIsometry_extend_equiv φ
      refine ⟨O, fun k hk => ?_⟩
      exact (hO ⟨ι₁ (T.normal k), Submodule.subset_span ⟨k, hk, rfl⟩⟩).trans (hφ k hk)
    let O : T.Leaf → (Euc D ≃ₗᵢ[ℝ] Euc D) := fun i => Classical.choose (hO_exists i)
    have hO : ∀ i : T.Leaf, ∀ k ∈ N i, O i (ι₁ (T.normal k)) = u'' k :=
      fun i => Classical.choose_spec (hO_exists i)
    let Q : T.Leaf → Submodule ℝ (Euc D) := fun i =>
      (P i).map ((O i).toLinearIsometry.comp ι₁).toLinearMap
    have hQ_dim : ∀ i : T.Leaf, Module.finrank ℝ (Q i) = n := fun i => by
      dsimp only [Q]
      rw [finrank_map_linearIsometry, hP_dim i]
    have hsec_le : ∀ i : T.Leaf,
        maxParallelSection n (Q i) (T.relabeledCell u'' i) ≤
          maxParallelSection n (P i) (T.cellSubset i (N i)) := by
      intro i
      unfold maxParallelSection
      have hne : {v : ℝ | ∃ b : Euc D, b ∈ (Q i)ᗮ ∧
          v = (μHE[n] (T.relabeledCell u'' i ∩
            ((fun x => b + x) '' (Q i : Set (Euc D))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨b, hbQ, rfl⟩
      obtain ⟨b_d, y, hy, hb'_eq⟩ := hdecomp_ι ι₁ ((O i).symm b)
      have hb_d : b_d ∈ (P i)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hxP
        have hq : O i (ι₁ x) ∈ Q i := ⟨x, hxP, rfl⟩
        have h0 : inner ℝ (O i (ι₁ x)) b = 0 := inner_eq_zero_of_mem_orthogonal hq hbQ
        have h1 : inner ℝ (O i (ι₁ x)) b = inner ℝ (ι₁ x) ((O i).symm b) := by
          calc
            inner ℝ (O i (ι₁ x)) b = inner ℝ (O i (ι₁ x)) (O i ((O i).symm b)) := by
              rw [(O i).apply_symm_apply]
            _ = inner ℝ (ι₁ x) ((O i).symm b) := (O i).toLinearIsometry.inner_map_map _ _
        rw [h1, ← hb'_eq, inner_add_right, ι₁.inner_map_map,
          inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₁ x hy, add_zero] at h0
        exact h0
      let g : Euc d → Euc D := fun w => O i (ι₁ w + y)
      have hg : Isometry g := Isometry.of_dist_eq fun w₁ w₂ => by
        dsimp only [g]
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : O i (ι₁ w₁ + y) - O i (ι₁ w₂ + y) = O i (ι₁ (w₁ - w₂)) := by
          rw [← map_sub, add_sub_add_right_eq_sub, ← map_sub]
        rw [h1]
        calc
          ‖O i (ι₁ (w₁ - w₂))‖ = ‖ι₁ (w₁ - w₂)‖ := (O i).toLinearIsometry.norm_map _
          _ = ‖w₁ - w₂‖ := ι₁.norm_map _
      have hsub : T.relabeledCell u'' i ∩ ((fun x => b + x) '' (Q i : Set (Euc D))) ⊆
          g '' (T.cellSubset i (N i) ∩ ((fun x => b_d + x) '' (P i : Set (Euc d)))) := by
        rintro z ⟨hz_cell, q, hqQ, rfl⟩
        rcases hqQ with ⟨x, hxP, hqx⟩
        change O i (ι₁ x) = q at hqx
        subst hqx
        have hb_eq : b = O i (ι₁ b_d + y) := by
          rw [hb'_eq, (O i).apply_symm_apply]
        have hgz : g (b_d + x) = b + O i (ι₁ x) := by
          dsimp only [g]
          rw [hb_eq, map_add ι₁, ← map_add (O i)]
          congr 1
          abel
        refine ⟨b_d + x, ⟨?_, ⟨x, hxP, rfl⟩⟩, hgz⟩
        rcases hz_cell with ⟨hz_ball, hz_ineq⟩
        have horth : inner ℝ (ι₁ (b_d + x)) y = 0 :=
          inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₁ (b_d + x) hy
        have hnorm_w : ‖b_d + x‖ ≤ 1 := by
          have hzn : ‖g (b_d + x)‖ ≤ 1 := by
            rw [hgz]
            simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
          have hsq : ‖b_d + x‖ ^ 2 + ‖y‖ ^ 2 = ‖g (b_d + x)‖ ^ 2 := by
            have hgn : ‖g (b_d + x)‖ = ‖ι₁ (b_d + x) + y‖ := (O i).toLinearIsometry.norm_map _
            rw [hgn, norm_sq_add_of_inner_zero horth, ι₁.norm_map]
          exact norm_le_one_of_sq_add_sq (norm_nonneg (b_d + x)) (norm_nonneg (g (b_d + x))) hzn hsq
        refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_w, fun k hkN => ?_⟩
        have hk_anc : k ∈ T.anc i := hN_sub i hkN
        have hinner : inner ℝ (u'' k) (b + O i (ι₁ x)) = inner ℝ (T.normal k) (b_d + x) := by
          calc
            inner ℝ (u'' k) (b + O i (ι₁ x))
              = inner ℝ (O i (ι₁ (T.normal k))) (O i (ι₁ (b_d + x) + y)) := by
                rw [← hgz, ← hO i k hkN]
            _ = inner ℝ (ι₁ (T.normal k)) (ι₁ (b_d + x) + y) :=
                (O i).toLinearIsometry.inner_map_map _ _
            _ = inner ℝ (T.normal k) (b_d + x) := by
                rw [inner_add_right, ι₁.inner_map_map,
                  inner_linearIsometry_eq_zero_of_mem_range_orthogonal ι₁ (T.normal k) hy, add_zero]
        have := hz_ineq k hk_anc
        rwa [hinner] at this
      have hmeas_le :
          μHE[n] (T.relabeledCell u'' i ∩ ((fun x => b + x) '' (Q i : Set (Euc D)))) ≤
            μHE[n] (T.cellSubset i (N i) ∩ ((fun x => b_d + x) '' (P i : Set (Euc d)))) := by
        calc
          μHE[n] (T.relabeledCell u'' i ∩ ((fun x => b + x) '' (Q i : Set (Euc D))))
            ≤ μHE[n] (g '' (T.cellSubset i (N i) ∩ ((fun x => b_d + x) '' (P i : Set (Euc d))))) :=
              measure_mono hsub
          _ = μHE[n] (T.cellSubset i (N i) ∩ ((fun x => b_d + x) '' (P i : Set (Euc d)))) :=
              muHE_image_of_isometry hg _
      have hcell_sub : T.cellSubset i (N i) ⊆ Metric.closedBall (0 : Euc d) 1 := inter_subset_left
      have hfin : μHE[n] (T.cellSubset i (N i) ∩
          ((fun x => b_d + x) '' (P i : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_ball (P i) (hP_dim i) hcell_sub hb_d)
          (muHE_closedBall_lt_top n))
      have htoReal :
          (μHE[n] (T.relabeledCell u'' i ∩
            ((fun x => b + x) '' (Q i : Set (Euc D))))).toReal ≤
          (μHE[n] (T.cellSubset i (N i) ∩
            ((fun x => b_d + x) '' (P i : Set (Euc d))))).toReal :=
        ENNReal.toReal_mono hfin hmeas_le
      exact le_trans htoReal (le_csSup (bddAbove_maxParallelSection (P i) (hP_dim i) hcell_sub)
        ⟨b_d, hb_d, rfl⟩)
    have h91_applied := h91 D hnD T.numLeaves
      (fun j => T.relabeledCell u'' (T.leafEquiv.symm j))
      (fun j => Q (T.leafEquiv.symm j))
      (relabeledCell_partition T u'' hu''_norm)
      (fun j => hQ_dim (T.leafEquiv.symm j))
      (fun j => hu''_cut (T.leafEquiv.symm j))
    have hsum_eq :
        (∑ j : Fin T.numLeaves,
          maxParallelSection n (Q (T.leafEquiv.symm j))
            (T.relabeledCell u'' (T.leafEquiv.symm j))) =
        ∑ i : T.Leaf, maxParallelSection n (Q i) (T.relabeledCell u'' i) :=
      Fintype.sum_equiv T.leafEquiv.symm _ _ (fun _ => rfl)
    calc
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (Q i) (T.relabeledCell u'' i) :=
        hsum_eq ▸ h91_applied
      _ ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i)) :=
        Finset.sum_le_sum fun i _ => hsec_le i
  refine ⟨fun h => ?_, fun htd => ?_⟩
  · have h1 := hpart1 h
    refine ⟨h1, ?_⟩
    rw [Finset.sum_sub_distrib]
    linarith
  · rcases htd with ⟨td, hbag⟩
    obtain ⟨u', hu'_norm, hu'_gram⟩ := treeDecomposition_gram_realize T N td hbag
    refine ⟨⟨u', hu'_norm, hu'_gram⟩, hpart1 ⟨n + 4, u', hu'_norm, hu'_gram, fun i _ => ?_⟩⟩
    let m : ℕ := (T.anc i).card
    let e : Fin m ≃ {k : T.InternalNode // k ∈ T.anc i} := (T.anc i).equivFin.symm
    refine ⟨m, fun a => T.sgn i (e a).1 • u' (e a).1, fun a => T.sgn i (e a).1 * T.level (e a).1,
      ?_, ?_⟩
    · calc
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun a : Fin m => T.sgn i (e a).1 • u' (e a).1))
          ≤ Module.finrank ℝ (Euc (n + 4)) := Submodule.finrank_le _
        _ = n + 4 := finrank_euclideanSpace_fin
    · ext z
      simp only [BinaryCutTree.relabeledCell, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hz, hall⟩
        refine ⟨hz, fun a => ?_⟩
        rw [real_inner_smul_left]
        have h := hall (e a).1 (e a).2
        rw [mul_sub, sub_nonpos] at h
        exact h
      · rintro ⟨hz, hall⟩
        refine ⟨hz, fun k hk => ?_⟩
        have h := hall (e.symm ⟨k, hk⟩)
        rw [e.apply_symm_apply, real_inner_smul_left] at h
        rw [mul_sub, sub_nonpos]
        exact h

end MSS251.TreewidthGram

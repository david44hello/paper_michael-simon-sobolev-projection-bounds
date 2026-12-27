-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Proofs.ConicalFCP
public import MSS251.Proofs.CylinderTiltingMain
public import MSS251.Proofs.TreewidthGram

@[expose] public section

/-!
# MSS251.Proofs.CuttingRankFCP

Unconditional proofs of:
1. **`thm_9_1_cutting_rank_fcp`** (**Theorem 9.1**, `gc:thm:profiles`, `graph_capacity.tex:14–120`,
   cutting-rank-`≤ n + 4` half-space cells in ALL dimensions `1 ≤ n ≤ d`):
   for every finite convex partition `{C_i}` of `B^d` whose full-dimensional cells each have
   cutting rank `≤ n + 4` (with individual `(n+4)`-spaces `E_i` allowed to vary arbitrarily by
   cell), and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`.
2. **`thm_8_7_hinge_realization`** (**Theorem 8.7**, `ch:thm:hinge-realization`,
   `caps_hinges.tex:196–215`, 100% UNCONDITIONAL):
   instantiating `TreewidthGram.thm_8_7_from_thm_9_1` with `thm_9_1_cutting_rank_fcp`, removing
   the `h91` hypothesis completely.

The proof of `thm_9_1_cutting_rank_fcp` avoids distributions entirely: after extending to
`d = n + 2 r` (`r ≥ 2`), adding 2 orthogonal coordinates integrates the radial volume profile
`V_S(t)` with factor `π`, so iterated forward differences `δ_h^r V_{C_i}(t)` are bounded by
`π^r A_{Q_i}(C_i ∩ E_i) h^r ≤ π^r A_{P_i}(C_i) h^r` via `volume_second_diff_le_codim4` and
`CylinderTilting.cylinder_tilting`. Summing over cells and taking `h ↓ 0` via `r`-fold MVT, then
`t ↑ 1⁻`, yields `ω_n ≤ ∑_i A_{P_i}(C_i)`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.InverseProfiles MSS251.ConicalFCP MSS251.CylinderTilting

namespace MSS251.CuttingRankFCP

/-! ### Part 1: Iterated Forward Differences and `r`-Fold MVT -/

/-- `k`-th forward difference operator with step `h`. -/
def forwardDiff (h : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k + 1, f => fun t => forwardDiff h k f (t + h) - forwardDiff h k f t

lemma forwardDiff_zero (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : forwardDiff h 0 f t = f t := rfl

lemma forwardDiff_two (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    forwardDiff h 2 f t = f (t + 2 * h) - 2 * f (t + h) + f t := by
  simp only [forwardDiff]
  have h1 : t + h + h = t + 2 * h := by ring
  rw [h1]; ring

lemma forwardDiff_sum {ι : Type*} (s : Finset ι) (h : ℝ) (k : ℕ) (F : ι → ℝ → ℝ) (t : ℝ) :
    forwardDiff h k (fun u => ∑ i ∈ s, F i u) t = ∑ i ∈ s, forwardDiff h k (F i) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [forwardDiff, ih, Finset.sum_sub_distrib]

lemma forwardDiff_const_mul (h : ℝ) (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    forwardDiff h k (fun u => c * f u) t = c * forwardDiff h k f t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [forwardDiff, ih, mul_sub]

lemma forwardDiff_zero_fun (h : ℝ) (k : ℕ) (t : ℝ) :
    forwardDiff h k (fun _ => (0 : ℝ)) t = 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [forwardDiff, ih]

lemma forwardDiff_succ_left (h : ℝ) (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    forwardDiff h (k + 1) f t = forwardDiff h k (fun u => f (u + h) - f u) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    change forwardDiff h (k + 1) f (t + h) - forwardDiff h (k + 1) f t =
      forwardDiff h k (fun u => f (u + h) - f u) (t + h) - forwardDiff h k (fun u => f (u + h) - f u) t
    rw [ih (t + h), ih t]

lemma forwardDiff_congr {h : ℝ} {k : ℕ} {f g : ℝ → ℝ} {t : ℝ}
    (heq : ∀ j : ℕ, j ≤ k → f (t + j * h) = g (t + j * h)) :
    forwardDiff h k f t = forwardDiff h k g t := by
  induction k generalizing t with
  | zero => simpa [forwardDiff] using heq 0 le_rfl
  | succ k ih =>
    simp only [forwardDiff]
    have h1 : forwardDiff h k f (t + h) = forwardDiff h k g (t + h) := by
      refine ih fun j hj => ?_
      have hcast : t + h + (j : ℝ) * h = t + ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [hcast]
      exact heq (j + 1) (by omega)
    have h2 : forwardDiff h k f t = forwardDiff h k g t :=
      ih fun j hj => heq j (by omega)
    rw [h1, h2]

lemma forwardDiff_integral_shift {h : ℝ} (_hh : 0 < h) {k : ℕ} {g : ℝ → ℝ}
    (hg_int : ∀ u, IntegrableOn (fun s => g (u + s)) (Icc 0 h) volume) (t : ℝ) :
    forwardDiff h k (fun u => ∫ s in Icc (0 : ℝ) h, g (u + s)) t =
      ∫ s in Icc (0 : ℝ) h, forwardDiff h k g (t + s) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [forwardDiff]
    rw [ih (t + h), ih t]
    have hint : ∀ k' : ℕ, ∀ u : ℝ,
        IntegrableOn (fun s => forwardDiff h k' g (u + s)) (Icc (0 : ℝ) h) volume := by
      intro k'
      induction k' with
      | zero => exact hg_int
      | succ k' ih' =>
        intro u
        simp only [forwardDiff]
        have hshift : (fun s => forwardDiff h k' g (u + s + h)) =
            (fun s => forwardDiff h k' g ((u + h) + s)) := by ext s; ring_nf
        exact (hshift ▸ ih' (u + h)).sub (ih' u)
    rw [← integral_sub (hint k (t + h)) (hint k t)]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    have hadd : t + h + s = t + s + h := by ring
    rw [hadd]

lemma forwardDiff_hasDerivAt {h : ℝ} {k : ℕ} {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ j : ℕ, j ≤ k → HasDerivAt f (f' (t + j * h)) (t + j * h)) :
    HasDerivAt (forwardDiff h k f) (forwardDiff h k f' t) t := by
  induction k generalizing t with
  | zero => simpa [forwardDiff] using hf 0 le_rfl
  | succ k ih =>
    have h1 : HasDerivAt (fun u => forwardDiff h k f (u + h)) (forwardDiff h k f' (t + h)) t := by
      have hd : HasDerivAt (forwardDiff h k f) (forwardDiff h k f' (t + h)) (t + h) := by
        refine ih fun j hj => ?_
        have hcast : t + h + (j : ℝ) * h = t + ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
        rw [hcast]
        exact hf (j + 1) (by omega)
      have hadd : HasDerivAt (fun u => u + h) 1 t := by simpa using (hasDerivAt_id t).add_const h
      have hcomp := hd.comp t hadd
      rw [mul_one] at hcomp
      exact hcomp
    have h2 : HasDerivAt (forwardDiff h k f) (forwardDiff h k f' t) t :=
      ih fun j hj => hf j (by omega)
    exact h1.sub h2

/-- `r`-fold Mean Value Theorem for `forwardDiff h r` on `t ↦ t ^ α` (`t > 0`, `h > 0`). -/
lemma exists_mvt_forwardDiff_rpow {α t h : ℝ} (ht : 0 < t) (hh : 0 < h) (r : ℕ) :
    ∃ ξ ∈ Icc t (t + r * h),
      forwardDiff h r (fun u => u ^ α) t =
        h ^ r * ((∏ j ∈ Finset.range r, (α - (j : ℝ))) * ξ ^ (α - (r : ℝ))) := by
  induction r generalizing α t with
  | zero =>
    refine ⟨t, by simp, ?_⟩
    simp [forwardDiff]
  | succ r ih =>
    -- Apply MVT to `u ↦ forwardDiff h r (· ^ α) u` on `[t, t + h]`.
    let G : ℝ → ℝ := forwardDiff h r (fun u => u ^ α)
    let G' : ℝ → ℝ := forwardDiff h r (fun u => α * u ^ (α - 1))
    have hG_deriv : ∀ u ∈ Icc t (t + h), HasDerivAt G (G' u) u := by
      intro u hu
      refine forwardDiff_hasDerivAt fun j _ => ?_
      have hpos : 0 < u + (j : ℝ) * h := by
        have h1 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) (le_of_lt hh)
        linarith [hu.1]
      exact Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt hpos))
    have hG_cont : ContinuousOn G (Icc t (t + h)) :=
      fun u hu => (hG_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' (by linarith : t < t + h)
      hG_cont (fun u hu => hG_deriv u (Ioo_subset_Icc_self hu))
    have hstep : forwardDiff h (r + 1) (fun u => u ^ α) t = h * G' c := by
      change G (t + h) - G t = h * G' c
      have hden : t + h - t = h := by ring
      rw [hden] at hc_eq
      rw [hc_eq, mul_div_cancel₀ _ (ne_of_gt hh)]
    have hc_pos : 0 < c := lt_trans ht hc_mem.1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := ih (α := α - 1) (t := c) hc_pos
    refine ⟨ξ, ?_, ?_⟩
    · refine ⟨le_trans (le_of_lt hc_mem.1) hξ_mem.1, ?_⟩
      have hcast : ((r + 1 : ℕ) : ℝ) * h = h + (r : ℝ) * h := by push_cast; ring
      linarith [hξ_mem.2, hc_mem.2]
    · rw [hstep]
      have hG'_c : G' c = α * forwardDiff h r (fun u => u ^ (α - 1)) c :=
        forwardDiff_const_mul h r α (fun u => u ^ (α - 1)) c
      rw [hG'_c, hξ_eq]
      have hprod : ∏ j ∈ Finset.range (r + 1), (α - (j : ℝ)) =
          α * ∏ j ∈ Finset.range r, (α - 1 - (j : ℝ)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        ring
      have hexp : α - 1 - (r : ℝ) = α - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hprod, hexp, pow_succ]
      ring

lemma rpow_forwardDiff_bound {α t M : ℝ} (ht : 0 < t) (ht1 : t < 1) (r : ℕ)
    (hbound : ∀ h : ℝ, 0 < h → t + r * h ≤ 1 →
      forwardDiff h r (fun u => u ^ α) t ≤ M * h ^ r) :
    (∏ j ∈ Finset.range r, (α - (j : ℝ))) * t ^ (α - (r : ℝ)) ≤ M := by
  by_cases hr0 : r = 0
  · subst hr0
    simpa [forwardDiff] using hbound (1 / 2) (by norm_num) (by linarith)
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    by_contra hlt; push Not at hlt
    have hcont : ContinuousAt (fun ξ : ℝ => (∏ j ∈ Finset.range r, (α - (j : ℝ))) * ξ ^ (α - (r : ℝ))) t :=
      continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hlt))
    let h : ℝ := min (δ / (2 * r)) ((1 - t) / (2 * r))
    have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
    have hrh_le : (r : ℝ) * h ≤ (1 - t) / 2 := by
      have h1 : h ≤ (1 - t) / (2 * r) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
      have h3 : (r : ℝ) * ((1 - t) / (2 * r)) = (1 - t) / 2 := by field_simp [ne_of_gt hr_pos]
      linarith
    have hrh_lt_δ : (r : ℝ) * h < δ := by
      have h1 : h ≤ δ / (2 * r) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
      have h3 : (r : ℝ) * (δ / (2 * r)) = δ / 2 := by field_simp [ne_of_gt hr_pos]
      linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_mvt_forwardDiff_rpow (α := α) ht hh_pos r
    have hξ_ball : ξ ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1)]
      linarith [hξ_mem.2]
    have hξ_gt : M < (∏ j ∈ Finset.range r, (α - (j : ℝ))) * ξ ^ (α - (r : ℝ)) := hδ_ball hξ_ball
    have hbd := hbound h hh_pos (by linarith)
    rw [hξ_eq] at hbd
    have hhr_pos : 0 < h ^ r := pow_pos hh_pos r
    nlinarith

lemma omega_add_two_mul (n r : ℕ) :
    omega (n + 2 * r) * (∏ j ∈ Finset.range r, (((n : ℝ) + 2 * r) / 2 - (j : ℝ))) =
      Real.pi ^ r * omega n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprod : ∏ j ∈ Finset.range (r + 1), (((n : ℝ) + 2 * ((r + 1 : ℕ) : ℝ)) / 2 - (j : ℝ)) =
        ((((n + 2 * r : ℕ) : ℝ) + 2) / 2) *
          ∏ j ∈ Finset.range r, (((n : ℝ) + 2 * (r : ℝ)) / 2 - (j : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_comm]
      congr 1
      · ring
      · refine Finset.prod_congr rfl fun j _ => ?_
        ring
    have hdim : n + 2 * (r + 1) = (n + 2 * r) + 2 := by omega
    rw [hprod, hdim, ← mul_assoc, omega_add_two (n + 2 * r), mul_assoc, ih, pow_succ']
    ring

/-! ### Part 2: 2D Cylindrical Extension Volume Formula & Iterated Forward Differences -/

lemma omega_two : omega 2 = Real.pi := by
  have h := omega_add_two 0
  rw [omega_zero] at h
  linarith

/-- Adding 2 orthogonal coordinates to a set `S ⊆ B^k` integrates its radial volume profile
with factor `π`:
`V_{ext₂ S}(t) = π ∫_0^t V_S(v) dv`. -/
lemma volume_cylindrical_ext2 {k : ℕ} {S : Set (Euc k)}
    (hS_meas : MeasurableSet S) (_hS_ball : S ⊆ Metric.closedBall (0 : Euc k) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ext2S : Set (Euc (k + 2)) :=
      Metric.closedBall (0 : Euc (k + 2)) 1 ∩
        (fun z : Euc (k + 2) => WithLp.toLp 2 fun j : Fin k => z (Fin.castLE (by omega) j)) ⁻¹' S
    (volume (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t))).toReal =
      Real.pi * ∫ v in Icc (0 : ℝ) t,
        (volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v))).toReal := by
  intro ext2S
  let π : Euc (k + 2) →L[ℝ] Euc k :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => WithLp.toLp 2 fun j : Fin k => z (Fin.castLE (by omega) j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let Φ : Euc k × Euc 2 → Euc (k + 2) := fun p =>
    WithLp.toLp 2 fun i : Fin (k + 2) =>
      if hi : i.val < k then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - k, by omega⟩
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) (volume : Measure (Euc (k + 2))) := by
    let eΦ : WithLp 2 (Euc k × Euc 2) ≃ₗᵢ[ℝ] Euc (k + 2) :=
      { toLinearEquiv :=
          { toFun := fun q => Φ (q.fst, q.snd)
            invFun := fun z => WithLp.toLp 2
              (WithLp.toLp 2 fun j : Fin k => z (Fin.castLE (by omega) j),
               WithLp.toLp 2 fun j : Fin 2 => z ⟨k + j.val, by omega⟩)
            map_add' := fun x y => by ext i; simp only [Φ, PiLp.add_apply]; split_ifs <;> simp
            map_smul' := fun r x => by ext i; simp only [Φ, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp
            left_inv := fun q => by
              apply WithLp.ofLp_injective 2
              apply Prod.ext
              · ext j; simp [Φ, j.isLt]
              · ext j
                have hnot : ¬ (k + j.val < k) := by omega
                simp [Φ, hnot]
            right_inv := fun z => by
              ext i
              simp only [Φ]
              split_ifs with hi
              · rfl
              · change z.ofLp ⟨k + (i.val - k), _⟩ = z.ofLp i
                exact congrArg z.ofLp (Fin.ext (by dsimp only; omega)) }
        norm_map' := fun q => by
          have hsq : ‖Φ (q.fst, q.snd)‖ ^ 2 = ‖q‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
              EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            change ∑ i : Fin (k + 2), ‖if hi : i.val < k then q.fst ⟨i.val, hi⟩ else q.snd ⟨i.val - k, by omega⟩‖ ^ 2 =
              (∑ j : Fin k, ‖q.fst j‖ ^ 2) + (∑ j : Fin 2, ‖q.snd j‖ ^ 2)
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 2) => i.val < k)]
            congr 1
            · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨Fin.castLE (by omega) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
                (fun i hi => by have hlt := (Finset.mem_filter.mp hi).2; simp [hlt])
            · refine Finset.sum_bij (fun i hi => ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun i₁ hi₁ i₂ hi₂ h => by
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  have h2 := (Finset.mem_filter.mp hi₂).2
                  have hv := congrArg Fin.val h; dsimp only at hv
                  exact Fin.ext (by omega))
                (fun j _ => ⟨⟨k + j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  by apply Fin.ext; dsimp only; omega⟩)
                (fun i hi => by have hnot := (Finset.mem_filter.mp hi).2; simp [hnot])
          change ‖Φ (q.fst, q.snd)‖ = ‖q‖
          nlinarith [norm_nonneg (Φ (q.fst, q.snd)), norm_nonneg q] }
    have h1 := eΦ.measurePreserving
    have h2 := WithLp.volume_preserving_toLp (Euc k) (Euc 2)
    exact h1.comp h2
  have hΦ_norm_sq : ∀ x : Euc k, ∀ y : Euc 2, ‖Φ (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 2) => i.val < k)]
    congr 1
    · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨Fin.castLE (by omega) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => by have hlt := (Finset.mem_filter.mp hi).2; simp [Φ, hlt])
    · refine Finset.sum_bij (fun i hi => ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨k + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by apply Fin.ext; dsimp only; omega⟩)
        (fun i hi => by have hnot := (Finset.mem_filter.mp hi).2; simp [Φ, hnot])
  have hΦ_proj : ∀ x : Euc k, ∀ y : Euc 2, π (Φ (x, y)) = x := by
    intro x y; ext j
    change (if hi : j.val < k then x ⟨j.val, hi⟩ else _) = x j
    simp [j.isLt]
  have hset_eq : ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t) =
      Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t) ∩ π ⁻¹' S := by
    ext z
    simp only [ext2S, mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hrt1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    constructor
    · rintro ⟨⟨_, hzS⟩, hzt⟩; exact ⟨hzt, hzS⟩
    · rintro ⟨hzt, hzS⟩; exact ⟨⟨le_trans hzt hrt1, hzS⟩, hzt⟩
  have hmeas_lhs : MeasurableSet (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t)) := by
    rw [hset_eq]
    exact Metric.isClosed_closedBall.measurableSet.inter (hS_meas.preimage π.continuous.measurable)
  have hvol_enn :
      volume (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t)) =
        ENNReal.ofReal Real.pi *
          ∫⁻ v in Icc (0 : ℝ) t, volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v)) := by
    rw [← hΦ_mp.measure_preimage hmeas_lhs.nullMeasurableSet]
    have hpre_meas : MeasurableSet (Φ ⁻¹' (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t))) :=
      hmeas_lhs.preimage hΦ_mp.measurable
    rw [Measure.prod_apply hpre_meas]
    have hslice : ∀ x : Euc k,
        volume (Prod.mk x ⁻¹' (Φ ⁻¹' (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t)))) =
        S.indicator (fun x => ENNReal.ofReal Real.pi *
          ∫⁻ v in Icc (0 : ℝ) t, (if ‖x‖ ^ 2 ≤ v then (1 : ℝ≥0∞) else 0)) x := by
      intro x
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        by_cases hxt : ‖x‖ ^ 2 ≤ t
        · have hpre_y : Prod.mk x ⁻¹' (Φ ⁻¹' (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t))) =
              Metric.closedBall (0 : Euc 2) (Real.sqrt (t - ‖x‖ ^ 2)) := by
            ext y
            rw [hset_eq]
            simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
              hΦ_proj x y, hxS, and_true]
            constructor
            · intro hle
              have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ t := by
                rw [← hΦ_norm_sq x y]
                have h1 := mul_self_le_mul_self (norm_nonneg (Φ (x, y))) hle
                rw [Real.mul_self_sqrt ht0] at h1
                nlinarith
              exact Real.le_sqrt_of_sq_le (by linarith)
            · intro hle
              have hsq : ‖y‖ ^ 2 ≤ t - ‖x‖ ^ 2 := by
                have h1 := mul_self_le_mul_self (norm_nonneg y) hle
                rw [Real.mul_self_sqrt (by linarith)] at h1
                nlinarith
              exact Real.le_sqrt_of_sq_le (by rw [hΦ_norm_sq x y]; linarith)
          rw [hpre_y, volume_closedBall_euc 2 (Real.sqrt_nonneg _), omega_two,
            Real.sq_sqrt (by linarith : 0 ≤ t - ‖x‖ ^ 2),
            ENNReal.ofReal_mul (le_of_lt Real.pi_pos)]
          congr 1
          have hint_v : ∫⁻ v in Icc (0 : ℝ) t, (if ‖x‖ ^ 2 ≤ v then (1 : ℝ≥0∞) else 0) =
              volume (Icc (‖x‖ ^ 2) t) := by
            have heq : ∫⁻ v in Icc (0 : ℝ) t, (if ‖x‖ ^ 2 ≤ v then (1 : ℝ≥0∞) else 0) =
                ∫⁻ v in Icc (0 : ℝ) t, (Ici (‖x‖ ^ 2)).indicator (fun _ => (1 : ℝ≥0∞)) v :=
              setLIntegral_congr_fun measurableSet_Icc fun v _ => by
                by_cases h : ‖x‖ ^ 2 ≤ v <;> simp [h]
            rw [heq, setLIntegral_indicator measurableSet_Ici, lintegral_const, one_mul,
              Measure.restrict_apply_univ]
            congr 1; ext v; simp only [mem_inter_iff, mem_Icc, mem_Ici]
            constructor
            · rintro ⟨hv, _, hvt⟩; exact ⟨hv, hvt⟩
            · rintro ⟨hv, hvt⟩; exact ⟨hv, le_trans (sq_nonneg ‖x‖) hv, hvt⟩
          rw [hint_v, Real.volume_Icc]
        · push Not at hxt
          have hempty : Prod.mk x ⁻¹' (Φ ⁻¹' (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t))) = ∅ := by
            ext y
            rw [hset_eq]
            simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
              hΦ_proj x y, mem_empty_iff_false, iff_false]
            rintro ⟨hle, _⟩
            have h1 := mul_self_le_mul_self (norm_nonneg (Φ (x, y))) hle
            rw [Real.mul_self_sqrt ht0] at h1
            have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ t := by rw [← hΦ_norm_sq x y]; nlinarith
            nlinarith [sq_nonneg ‖y‖]
          rw [hempty, measure_empty]
          have h0 : ∫⁻ v in Icc (0 : ℝ) t, (if ‖x‖ ^ 2 ≤ v then (1 : ℝ≥0∞) else 0) = 0 := by
            refine setLIntegral_eq_zero measurableSet_Icc fun v hv => ?_
            have : ¬ (‖x‖ ^ 2 ≤ v) := by linarith [hv.2]
            simp [this]
          rw [h0, mul_zero]
      · rw [indicator_of_notMem hxS]
        have hempty : Prod.mk x ⁻¹' (Φ ⁻¹' (ext2S ∩ Metric.closedBall (0 : Euc (k + 2)) (Real.sqrt t))) = ∅ := by
          ext y; rw [hset_eq]
          simp [hΦ_proj x y, hxS]
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator hS_meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmeas_2 : Measurable (fun p : Euc k × ℝ => if ‖p.1‖ ^ 2 ≤ p.2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (isClosed_le (continuous_norm.comp continuous_fst |>.pow 2) continuous_snd).measurableSet
        measurable_const measurable_const
    rw [lintegral_lintegral_swap hmeas_2.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have heq : ∫⁻ x in S, (if ‖x‖ ^ 2 ≤ v then (1 : ℝ≥0∞) else 0) =
        ∫⁻ x in S, (Metric.closedBall (0 : Euc k) (Real.sqrt v)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      refine setLIntegral_congr_fun hS_meas fun x _ => ?_
      have hiff : ‖x‖ ^ 2 ≤ v ↔ x ∈ Metric.closedBall (0 : Euc k) (Real.sqrt v) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        constructor
        · exact Real.le_sqrt_of_sq_le
        · intro hle
          have h1 := mul_self_le_mul_self (norm_nonneg x) hle
          rw [Real.mul_self_sqrt hv.1] at h1; nlinarith
      by_cases h : ‖x‖ ^ 2 ≤ v
      · simp [h, Set.indicator_of_mem (hiff.mp h)]
      · simp [h, Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [heq, setLIntegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
      one_mul, Measure.restrict_apply_univ, inter_comm]
  rw [hvol_enn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt Real.pi_pos)]
  congr 1
  have hmono : MonotoneOn (fun v : ℝ => (volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v))).toReal) (Icc 0 t) := by
    intro v₁ hv₁ v₂ hv₂ hle
    refine ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (isCompact_closedBall (0 : Euc k) (Real.sqrt v₂)).measure_lt_top)) ?_
    exact measure_mono (inter_subset_inter_right S (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hle)))
  have hint_v : IntegrableOn (fun v : ℝ => (volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v))).toReal)
      (Icc 0 t) volume :=
    hmono.integrableOn_isCompact isCompact_Icc
  have hofReal : ENNReal.ofReal (∫ v in Icc (0 : ℝ) t,
      (volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v))).toReal) =
      ∫⁻ v in Icc (0 : ℝ) t, volume (S ∩ Metric.closedBall (0 : Euc k) (Real.sqrt v)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_v (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    exact ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (isCompact_closedBall (0 : Euc k) (Real.sqrt v)).measure_lt_top))
  rw [← hofReal, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => ENNReal.toReal_nonneg)]

/-- Induction on `m`: adding `2 m` orthogonal coordinates yields an `(m + 2)`-th forward difference
bound `forwardDiff h (m + 2) V_C t ≤ π^{m + 2} A_Q(C ∩ E) h^{m + 2}`. -/
lemma forwardDiff_cylindrical_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {C : Set (Euc (n + 4 + 2 * m))}
    (hC_meas : MeasurableSet C) (hC_ball : C ⊆ Metric.closedBall (0 : Euc (n + 4 + 2 * m)) 1)
    {S : Set (Euc (n + 4))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ball : S ⊆ Metric.closedBall (0 : Euc (n + 4)) 1)
    (hC_eq : C = Metric.closedBall (0 : Euc (n + 4 + 2 * m)) 1 ∩
      (fun z : Euc (n + 4 + 2 * m) =>
        WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) ⁻¹' S)
    {Q : Submodule ℝ (Euc (n + 4))} (hQ : Module.finrank ℝ Q = n)
    {t h : ℝ} (hh : 0 < h) (ht0 : 0 ≤ t) (ht1 : t + ((m + 2 : ℕ) : ℝ) * h ≤ 1) :
    forwardDiff h (m + 2)
      (fun τ => (volume (C ∩ Metric.closedBall (0 : Euc (n + 4 + 2 * m)) (Real.sqrt τ))).toReal) t ≤
      Real.pi ^ (m + 2) * maxParallelSection n Q S * h ^ (m + 2) := by
  induction m generalizing t with
  | zero =>
    have hC_eq' : C = S := by
      ext z
      rw [hC_eq]
      simp only [mem_inter_iff, mem_preimage]
      have hproj : (WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) = z := by
        ext j; rfl
      rw [hproj]
      exact ⟨fun h => h.2, fun h => ⟨hS_ball h, h⟩⟩
    subst hC_eq'
    rw [zero_add, forwardDiff_two]
    have hstep := volume_second_diff_le_codim4 hn hS_closed hS_conv hS_ball hQ hh
      (by linarith : 0 ≤ (t + h) - h) (by push_cast at ht1; linarith : (t + h) + h ≤ 1)
    have h1 : (t + h) + h = t + 2 * h := by ring
    have h2 : (t + h) - h = t := by ring
    rw [h1, h2] at hstep
    exact hstep
  | succ m ih =>
    let Cprev : Set (Euc (n + 4 + 2 * m)) :=
      Metric.closedBall (0 : Euc (n + 4 + 2 * m)) 1 ∩
        (fun z : Euc (n + 4 + 2 * m) =>
          WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) ⁻¹' S
    let projPrev : Euc (n + 4 + 2 * m) →ₗ[ℝ] Euc (n + 4) :=
      { toFun := fun z => WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hCprev_meas : MeasurableSet Cprev :=
      Metric.isClosed_closedBall.measurableSet.inter
        (hS_closed.measurableSet.preimage (LinearMap.toContinuousLinearMap projPrev).continuous.measurable)
    let Vprev : ℝ → ℝ := fun τ =>
      (volume (Cprev ∩ Metric.closedBall (0 : Euc (n + 4 + 2 * m)) (Real.sqrt τ))).toReal
    let Vcur : ℝ → ℝ := fun τ =>
      (volume (C ∩ Metric.closedBall (0 : Euc (n + 4 + 2 * (m + 1))) (Real.sqrt τ))).toReal
    -- Cast between `n + 4 + 2 * (m + 1)` and `(n + 4 + 2 * m) + 2`.
    have hVcur_eq : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        Vcur τ = Real.pi * ∫ v in Icc (0 : ℝ) τ, Vprev v := by
      intro τ hτ0 hτ1
      have h2 := volume_cylindrical_ext2 hCprev_meas inter_subset_left hτ0 hτ1
      have hcast : n + 4 + 2 * (m + 1) = (n + 4 + 2 * m) + 2 := by omega
      have hC_as_ext2 : C = Metric.closedBall (0 : Euc ((n + 4 + 2 * m) + 2)) 1 ∩
          (fun z : Euc ((n + 4 + 2 * m) + 2) =>
            WithLp.toLp 2 fun j : Fin (n + 4 + 2 * m) => z (Fin.castLE (by omega) j)) ⁻¹' Cprev := by
        ext z
        rw [hC_eq]
        simp only [Cprev, mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨hz1, hzS⟩
          refine ⟨hz1, ?_, hzS⟩
          have hnorm_le : ‖WithLp.toLp 2 (fun j : Fin (n + 4 + 2 * m) => z (Fin.castLE (by omega) j))‖ ≤ ‖z‖ := by
            have hsq : ‖WithLp.toLp 2 (fun j : Fin (n + 4 + 2 * m) => z (Fin.castLE (by omega) j))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              change ∑ j : Fin (n + 4 + 2 * m), ‖z (Fin.castLE (by omega) j)‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2
              rw [← Finset.sum_image (f := fun i => ‖z i‖ ^ 2) (g := Fin.castLE (by omega))
                (fun _ _ _ _ h => Fin.castLE_injective (by omega) h)]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (n + 4 + 2 * m) => z (Fin.castLE (by omega) j))), norm_nonneg z]
          exact le_trans hnorm_le hz1
        · rintro ⟨hz1, _, hzS⟩; exact ⟨hz1, hzS⟩
      change (volume (C ∩ Metric.closedBall (0 : Euc ((n + 4 + 2 * m) + 2)) (Real.sqrt τ))).toReal = _
      rw [hC_as_ext2]
      exact h2
    -- Use `forwardDiff_succ_left` and `forwardDiff_integral_shift`.
    have hVprev_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntegrableOn Vprev (Icc a b) volume := by
      intro a b ha hab hb
      have hmono : MonotoneOn Vprev (Icc a b) := by
        intro v₁ hv₁ v₂ hv₂ hle
        exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
          (isCompact_closedBall (0 : Euc (n + 4 + 2 * m)) (Real.sqrt v₂)).measure_lt_top))
          (measure_mono (inter_subset_inter_right Cprev (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hle))))
      exact hmono.integrableOn_isCompact isCompact_Icc
    let F : ℝ → ℝ := fun τ => Real.pi * ∫ v in Icc (0 : ℝ) τ, Vprev v
    have hcongr_cur : forwardDiff h (m + 1 + 2) Vcur t = forwardDiff h (m + 1 + 2) F t := by
      refine forwardDiff_congr fun j hj => ?_
      have hj0 : 0 ≤ t + (j : ℝ) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hj1 : t + (j : ℝ) * h ≤ 1 := by
        have : (j : ℝ) ≤ ((m + 1 + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hj
        nlinarith
      exact hVcur_eq (t + (j : ℝ) * h) hj0 hj1
    rw [hcongr_cur, show m + 1 + 2 = (m + 2) + 1 by omega, forwardDiff_succ_left]
    let gShift : ℝ → ℝ := fun u => Real.pi * ∫ s in Icc (0 : ℝ) h, Vprev (u + s)
    have hcongr_shift : forwardDiff h (m + 2) (fun u => F (u + h) - F u) t =
        forwardDiff h (m + 2) gShift t := by
      refine forwardDiff_congr fun j hj => ?_
      have hu0 : 0 ≤ t + (j : ℝ) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hu1 : t + (j : ℝ) * h + h ≤ 1 := by
        have : ((j : ℝ) + 1) ≤ (((m + 1) + 2 : ℕ) : ℝ) := by
          have : j + 1 ≤ m + 1 + 2 := by omega
          exact_mod_cast this
        nlinarith
      set u := t + (j : ℝ) * h
      dsimp only [F, gShift]
      rw [← mul_sub]
      congr 1
      have hsplit : ∫ v in Icc (0 : ℝ) (u + h), Vprev v =
          (∫ v in Icc (0 : ℝ) u, Vprev v) + (∫ v in Icc u (u + h), Vprev v) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u + h),
          ← intervalIntegral.integral_of_le hu0,
          ← intervalIntegral.integral_of_le (by linarith : u ≤ u + h)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hu0).mpr (hVprev_int 0 u le_rfl hu0 (by linarith)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hVprev_int u (u + h) hu0 (by linarith) hu1))).symm
      rw [hsplit, add_sub_cancel_left]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : u ≤ u + h),
        ← intervalIntegral.integral_of_le (le_of_lt hh)]
      have hcomp := intervalIntegral.integral_comp_add_left (f := Vprev) (a := (0 : ℝ)) (b := h) u
      rw [add_zero] at hcomp
      exact hcomp.symm
    rw [hcongr_shift]
    dsimp only [gShift]
    rw [forwardDiff_const_mul]
    have hVprev_shift_int : ∀ u : ℝ, IntegrableOn (fun s => Vprev (u + s)) (Icc (0 : ℝ) h) volume := by
      intro u
      have hmono : MonotoneOn (fun s => Vprev (u + s)) (Icc (0 : ℝ) h) := by
        intro s₁ _ s₂ _ hle
        exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
          (isCompact_closedBall (0 : Euc (n + 4 + 2 * m)) (Real.sqrt (u + s₂))).measure_lt_top))
          (measure_mono (inter_subset_inter_right Cprev
            (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith)))))
      exact hmono.integrableOn_isCompact isCompact_Icc
    rw [forwardDiff_integral_shift hh hVprev_shift_int t]
    have hpt : ∀ s ∈ Icc (0 : ℝ) h,
        forwardDiff h (m + 2) Vprev (t + s) ≤
          Real.pi ^ (m + 2) * maxParallelSection n Q S * h ^ (m + 2) := by
      intro s hs
      have hts0 : 0 ≤ t + s := by linarith [hs.1]
      have hts1 : (t + s) + ((m + 2 : ℕ) : ℝ) * h ≤ 1 := by
        have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        nlinarith [hs.2]
      exact ih hCprev_meas inter_subset_left rfl hts0 hts1
    have hint_diff : IntegrableOn (fun s => forwardDiff h (m + 2) Vprev (t + s)) (Icc (0 : ℝ) h) volume := by
      have : ∀ k' : ℕ, ∀ u : ℝ,
          IntegrableOn (fun s => forwardDiff h k' Vprev (u + s)) (Icc (0 : ℝ) h) volume := by
        intro k'
        induction k' with
        | zero => exact hVprev_shift_int
        | succ k' ih' =>
          intro u
          simp only [forwardDiff]
          have hsh : (fun s => forwardDiff h k' Vprev (u + s + h)) =
              (fun s => forwardDiff h k' Vprev ((u + h) + s)) := by ext s; ring_nf
          exact (hsh ▸ ih' (u + h)).sub (ih' u)
      exact this (m + 2) t
    have hmono_int := setIntegral_mono_on hint_diff
      (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (le_of_lt hh)] at hmono_int
    have hmul := mul_le_mul_of_nonneg_left hmono_int (le_of_lt Real.pi_pos)
    have hrhs : Real.pi * (h * (Real.pi ^ (m + 2) * maxParallelSection n Q S * h ^ (m + 2))) =
        Real.pi ^ (m + 1 + 2) * maxParallelSection n Q S * h ^ (m + 1 + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, pow_succ]
      ring
    linarith

/-! ### Part 3: Convex Set with Empty Interior Has Volume Zero -/

private lemma volume_eq_zero_of_empty_interior_convex {d : ℕ}
    {C : Set (Euc d)} (hC_conv : Convex ℝ C) (hC_empty : ¬ (interior C).Nonempty) :
    volume C = 0 := by
  by_cases hne : C.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exfalso
      have huniv : C = Set.univ := Set.eq_univ_of_forall fun x => by
        have hx : x = x₀ := Subsingleton.elim x x₀
        rwa [hx]
      exact hC_empty ⟨x₀, by simp [huniv]⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    let S : Submodule ℝ (Euc d) := Submodule.span ℝ ((fun x => x - x₀) '' C)
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      -- By induction, construct `k` linearly independent vectors in `(fun x => x - x₀) '' C` for all `k ≤ d`.
      have hbuild : ∀ k : ℕ, k ≤ d → ∃ (v : Fin k → Euc d),
          (∀ i, v i ∈ (fun x => x - x₀) '' C) ∧ LinearIndependent ℝ v := by
        intro k
        induction k with
        | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
        | succ k ih =>
          intro hk
          obtain ⟨v, hv_mem, hv_li⟩ := ih (by omega)
          let W : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range v)
          have hW_ne_top : W ≠ ⊤ := by
            intro hWtop
            have hdim : Module.finrank ℝ W = Fintype.card (Fin k) := finrank_span_eq_card hv_li
            rw [hWtop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at hdim
            omega
          have hex : ∃ w ∈ (fun x => x - x₀) '' C, w ∉ W := by
            by_contra hall; push Not at hall
            have hle : S ≤ W := Submodule.span_le.mpr hall
            rw [htop, top_le_iff] at hle
            exact hW_ne_top hle
          rcases hex with ⟨w, hw_mem, hw_not⟩
          let v' : Fin (k + 1) → Euc d := Fin.cons w v
          refine ⟨v', fun i => ?_, ?_⟩
          · refine Fin.cases hw_mem (fun j => hv_mem j) i
          · exact linearIndependent_finCons.mpr ⟨hv_li, hw_not⟩
      obtain ⟨v, hv_mem, hv_li⟩ := hbuild d le_rfl
      let p : Fin d → Euc d := fun i => Classical.choose (hv_mem i)
      have hp_mem : ∀ i, p i ∈ C := fun i => (Classical.choose_spec (hv_mem i)).1
      have hp_sub : ∀ i, p i - x₀ = v i := fun i => (Classical.choose_spec (hv_mem i)).2
      let b : Module.Basis (Fin d) ℝ (Euc d) :=
        basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
      let L : (Fin d → ℝ) ≃L[ℝ] Euc d := b.equivFun.symm.toContinuousLinearEquiv
      let Δ : Set (Fin d → ℝ) := {c | (∀ i, 0 < c i) ∧ ∑ i : Fin d, c i < 1}
      have hΔ_open : IsOpen Δ := by
        have hΔ_eq : Δ = (⋂ i ∈ (Finset.univ : Finset (Fin d)), {c : Fin d → ℝ | 0 < c i}) ∩
            {c : Fin d → ℝ | ∑ i : Fin d, c i < 1} := by
          ext c; simp [Δ]
        rw [hΔ_eq]
        exact (isOpen_biInter_finset (s := Finset.univ) fun i _ =>
          isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      have hΔ_ne : Δ.Nonempty := by
        refine ⟨fun _ => 1 / ((d : ℝ) + 1), fun _ => by positivity, ?_⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        rw [mul_one_div, div_lt_one hd1]; linarith
      let φ : (Fin d → ℝ) → Euc d := fun c => x₀ + L c
      have hφ_open : IsOpen (φ '' Δ) := by
        let hhomeo : Homeomorph (Fin d → ℝ) (Euc d) :=
          L.toHomeomorph.trans (Homeomorph.addLeft x₀)
        have hφ_eq : φ = fun c => hhomeo c := by ext c; rfl
        rw [hφ_eq]
        exact hhomeo.isOpenMap Δ hΔ_open
      have hφ_sub : φ '' Δ ⊆ C := by
        rintro _ ⟨c, ⟨hc_pos, hc_sum⟩, rfl⟩
        have hLc : L c = ∑ i : Fin d, c i • (p i - x₀) := by
          dsimp only [L]
          change b.equivFun.symm c = _
          rw [Module.Basis.equivFun_symm_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hbi : b i = v i := by simp [b]
          rw [hbi, hp_sub i]
        let w₀ : ℝ := 1 - ∑ i : Fin d, c i
        have hw₀_nn : 0 ≤ w₀ := by linarith
        have hcomb : φ c = w₀ • x₀ + ∑ i : Fin d, c i • p i := by
          dsimp only [φ]
          rw [hLc]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, w₀, sub_smul, one_smul]
          abel
        rw [hcomb]
        let s : Finset (Option (Fin d)) := Finset.univ
        let w : Option (Fin d) → ℝ := fun
          | none => w₀
          | some i => c i
        let q : Option (Fin d) → Euc d := fun
          | none => x₀
          | some i => p i
        have hsum_w : ∑ a ∈ s, w a = 1 := by
          simp [s, Fintype.sum_option, w, w₀]
        have hsum_q : ∑ a ∈ s, w a • q a = w₀ • x₀ + ∑ i : Fin d, c i • p i := by
          simp [s, Fintype.sum_option, w, q]
        rw [← hsum_q]
        exact hC_conv.sum_mem (fun a _ => by cases a <;> [exact hw₀_nn; exact le_of_lt (hc_pos _)])
          hsum_w (fun a _ => by cases a <;> [exact hx₀; exact hp_mem _])
      rcases hΔ_ne with ⟨c₀, hc₀⟩
      exact hC_empty ⟨φ c₀, mem_interior.mpr ⟨φ '' Δ, hφ_sub, hφ_open, ⟨c₀, hc₀, rfl⟩⟩⟩
    have hC_sub : C ⊆ (fun y => x₀ + y) '' (S : Set (Euc d)) := by
      intro x hx
      refine ⟨x - x₀, Submodule.subset_span ⟨x, hx, rfl⟩, by abel⟩
    refine measure_mono_null hC_sub ?_
    have himg : (fun y => x₀ + y) '' (S : Set (Euc d)) = (fun z => -x₀ + z) ⁻¹' (S : Set (Euc d)) := by
      ext z; simp only [mem_image, mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-x₀ + z, hz, by abel_nf⟩
    rw [himg, measure_preimage_add, Measure.addHaar_submodule volume S hS_ne_top]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]

/-! ### Part 4: Per-Cell Tilting Reduction (`A_Q(C ∩ E) ≤ A_P(C)`) -/

private lemma muHE_image_isometry {n d₁ d₂ : ℕ} {g : Euc d₁ → Euc d₂} (hg : Isometry g)
    (s : Set (Euc d₁)) :
    μHE[n] (g '' s) = μHE[n] s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  rw [hg.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]

private lemma muHE_section_le_omega {n d : ℕ} {C : Set (Euc d)}
    (hC : C ⊆ Metric.closedBall (0 : Euc d) 1)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n)
    {b : Euc d} (hb : b ∈ Pᗮ) :
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d)))) ≤ ENNReal.ofReal (omega n) := by
  let eP : Euc n ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr.symm
  let g : Euc n → Euc d := fun y => b + (eP y : Euc d)
  have hg : Isometry g := Isometry.of_dist_eq fun y₁ y₂ => by
    dsimp only [g]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub, ← map_sub,
      show ‖(eP (y₁ - y₂) : Euc d)‖ = ‖eP (y₁ - y₂)‖ from rfl, eP.norm_map]
  have hsub : C ∩ ((fun x => b + x) '' (P : Set (Euc d))) ⊆ g '' Metric.closedBall (0 : Euc n) 1 := by
    rintro z ⟨hzC, x, hxP, rfl⟩
    have hzn : ‖b + x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hzC
    have horth : inner ℝ x b = 0 := (Submodule.mem_orthogonal P _).mp hb _ hxP
    have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
      rw [add_comm b x, norm_add_sq_real, horth]; ring
    have hxn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg (b + x), sq_nonneg ‖b‖]
    exact ⟨eP.symm ⟨x, hxP⟩, by simpa [Metric.mem_closedBall, dist_zero_right, eP.symm.norm_map] using hxn,
      by simp [g]⟩
  have hmu_eq : (μHE[n] : Measure (Euc n)) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc n)
    rwa [finrank_euclideanSpace_fin] at h
  calc
    μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))
      ≤ μHE[n] (g '' Metric.closedBall (0 : Euc n) 1) := measure_mono hsub
    _ = μHE[n] (Metric.closedBall (0 : Euc n) 1) := muHE_image_isometry hg _
    _ = ENNReal.ofReal (omega n) := by rw [hmu_eq, volume_closedBall_euc n zero_le_one, one_pow, mul_one]

private lemma maxParallelSection_bddAbove {n d : ℕ} {C : Set (Euc d)}
    (hC : C ⊆ Metric.closedBall (0 : Euc d) 1)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n) :
    BddAbove {v : ℝ | ∃ b : Euc d, b ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b + x) '' (P : Set (Euc d))))).toReal} := by
  refine ⟨omega n, ?_⟩
  rintro w ⟨b, hb, rfl⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (muHE_section_le_omega hC hP hb)
  rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto

private lemma muHE_image_smul_add {n d₁ d₂ : ℕ} {R : ℝ} (hR : 0 < R)
    (b : Euc d₂) (L : Euc d₁ →ₗᵢ[ℝ] Euc d₂) (s : Set (Euc d₁)) :
    μHE[n] ((fun x => b + R • L x) '' s) = ENNReal.ofReal (R ^ n) * μHE[n] s := by
  let f : Euc d₁ → Euc d₂ := fun x => b + R • L x
  have hcomp : f '' s = (fun y => b + L y) '' ((fun x => R • x) '' s) := by
    ext z; simp only [mem_image, f]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨R • x, ⟨x, hx, rfl⟩, by rw [map_smul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [map_smul]⟩
  have hiso : Isometry (fun y : Euc d₁ => b + L y) := Isometry.of_dist_eq fun y₁ y₂ => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, L.norm_map]
  rw [hcomp, muHE_image_isometry hiso]
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  have hsmul : Measure.hausdorffMeasure (n : ℝ) ((fun x : Euc d₁ => R • x) '' s) =
      ENNReal.ofReal (R ^ n) * Measure.hausdorffMeasure (n : ℝ) s := by
    let KR : NNReal := ⟨R, le_of_lt hR⟩
    let KRi : NNReal := ⟨R⁻¹, le_of_lt (inv_pos.mpr hR)⟩
    have hlip1 : LipschitzWith KR (fun x : Euc d₁ => R • x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hR)]; rfl
    have hlip2 : LipschitzWith KRi (fun x : Euc d₁ => R⁻¹ • x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hR))]; rfl
    have hle1 := hlip1.hausdorffMeasure_image_le (Nat.cast_nonneg n) s
    have hle2 := hlip2.hausdorffMeasure_image_le (Nat.cast_nonneg n) ((fun x : Euc d₁ => R • x) '' s)
    have hback : (fun x : Euc d₁ => R⁻¹ • x) '' ((fun x : Euc d₁ => R • x) '' s) = s := by
      ext x; simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [inv_smul_smul₀ (ne_of_gt hR)]
      · intro hx; exact ⟨R • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ (ne_of_gt hR) x⟩
    rw [hback] at hle2
    have hKR_eq : (KR : ℝ≥0∞) = ENNReal.ofReal R := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hR)]; rfl
    have hKRi_eq : (KRi : ℝ≥0∞) = ENNReal.ofReal R⁻¹ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt (inv_pos.mpr hR))]; rfl
    have hKR_pow : ((KR : ℝ≥0∞) ^ (n : ℝ)) = ENNReal.ofReal (R ^ n) := by
      rw [ENNReal.rpow_natCast, hKR_eq, ENNReal.ofReal_pow (le_of_lt hR)]
    have hKRi_pow : ((KRi : ℝ≥0∞) ^ (n : ℝ)) = ENNReal.ofReal ((R ^ n)⁻¹) := by
      rw [ENNReal.rpow_natCast, hKRi_eq, ← inv_pow, ENNReal.ofReal_pow (le_of_lt (inv_pos.mpr hR))]
    rw [hKR_pow] at hle1
    rw [hKRi_pow] at hle2
    apply le_antisymm hle1
    have hmul : ENNReal.ofReal (R ^ n) * μH[↑n] s ≤
        ENNReal.ofReal (R ^ n) * (ENNReal.ofReal (R ^ n)⁻¹ * μH[↑n] ((fun x => R • x) '' s)) :=
      mul_le_mul' le_rfl hle2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) n),
      mul_inv_cancel₀ (pow_ne_zero n (ne_of_gt hR)), ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  rw [hsmul]
  simp only [ENNReal.smul_def]
  ring

set_option maxHeartbeats 800000 in
/-- **Per-cell cylinder tilting reduction** (`graph_capacity.tex:113–118`):
Given a cell `C = B^d ∩ {z | ∀ a, ⟨u a, z⟩ ≤ s a}` whose normals lie in an `(n+4)`-space `E`,
and an `n`-plane `Q ≤ E` containing `Π_E(P)`, we have `A_{Q_E}(C_E) ≤ A_P(C)`. -/
lemma maxParallelSection_slice_le_of_cuttingSpace {n d m : ℕ} (hn : 1 ≤ n) (hd : n + 4 ≤ d)
    {u : Fin m → Euc d} {s : Fin m → ℝ}
    (E : Submodule ℝ (Euc d)) (hE_dim : Module.finrank ℝ E = n + 4)
    (hu_mem : ∀ a : Fin m, u a ∈ E)
    (eE : Euc (n + 4) ≃ₗᵢ[ℝ] E)
    (P : Submodule ℝ (Euc d)) (hP : Module.finrank ℝ P = n) :
    ∃ Q : Submodule ℝ (Euc (n + 4)), Module.finrank ℝ Q = n ∧
      maxParallelSection n Q
        (Metric.closedBall (0 : Euc (n + 4)) 1 ∩
          {x : Euc (n + 4) | ∀ a : Fin m, inner ℝ (u a) (eE x : Euc d) ≤ s a}) ≤
      maxParallelSection n P
        (Metric.closedBall (0 : Euc d) 1 ∩ {z : Euc d | ∀ a : Fin m, inner ℝ (u a) z ≤ s a}) := by
  let C : Set (Euc d) := Metric.closedBall (0 : Euc d) 1 ∩ {z : Euc d | ∀ a : Fin m, inner ℝ (u a) z ≤ s a}
  let CE : Set (Euc (n + 4)) := Metric.closedBall (0 : Euc (n + 4)) 1 ∩
    {x : Euc (n + 4) | ∀ a : Fin m, inner ℝ (u a) (eE x : Euc d) ≤ s a}
  -- Choose an `n`-plane `Q_d ≤ E` containing `Π_E(P)`.
  have : E.HasOrthogonalProjection := inferInstance
  let P_E : Submodule ℝ E := P.map (E.orthogonalProjectionOnto.toLinearMap)
  have hPE_dim : Module.finrank ℝ P_E ≤ n := by
    calc
      Module.finrank ℝ P_E ≤ Module.finrank ℝ P := Submodule.finrank_map_le _ _
      _ = n := hP
  -- Extend `P_E` inside `E` (dimension `n + 4`) to a subspace `Q_d` of dimension `n`.
  have hQ_exists : ∃ Q_d : Submodule ℝ E, P_E ≤ Q_d ∧ Module.finrank ℝ Q_d = n := by
    have hrem : Module.finrank ℝ P_E + Module.finrank ℝ P_Eᗮ = n + 4 := by
      have h := Submodule.finrank_add_finrank_orthogonal P_E
      omega
    let k : ℕ := n - Module.finrank ℝ P_E
    have hk_le : k ≤ Module.finrank ℝ P_Eᗮ := by omega
    let bperp := stdOrthonormalBasis ℝ P_Eᗮ
    let addVecs : Fin k → E := fun i => (bperp (Fin.castLE hk_le i) : E)
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range addVecs)
    have hW_le : W ≤ P_Eᗮ := Submodule.span_le.mpr fun x ⟨i, hi⟩ => hi ▸ (bperp (Fin.castLE hk_le i)).2
    have hW_dim : Module.finrank ℝ W = k := by
      have hli : LinearIndependent ℝ addVecs := by
        have horth : Orthonormal ℝ addVecs :=
          ⟨fun i => bperp.orthonormal.1 _, fun i j hne =>
            bperp.orthonormal.2 (fun h => hne (Fin.castLE_injective hk_le h))⟩
        exact horth.linearIndependent
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hinf : P_E ⊓ W = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ => by
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal P_E _).mp (hW_le hx2) x hx1)
    refine ⟨P_E ⊔ W, le_sup_left, ?_⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq P_E W
    rw [hinf, finrank_bot, add_zero, hW_dim] at h
    omega
  obtain ⟨Q_d, hPE_le_Q, hQd_dim⟩ := hQ_exists
  let Q : Submodule ℝ (Euc (n + 4)) := Q_d.comap eE.toLinearEquiv.toLinearMap
  have hQ_dim : Module.finrank ℝ Q = n := by
    let eqv : Q ≃ₗ[ℝ] Q_d :=
      { toFun := fun x => ⟨eE x.1, x.2⟩
        invFun := fun y => ⟨eE.symm y.1, by change eE (eE.symm y.1) ∈ Q_d; simp [y.2]⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp
        map_smul' := fun _ _ => by apply Subtype.ext; simp
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun y => by apply Subtype.ext; simp }
    rw [eqv.finrank_eq, hQd_dim]
  refine ⟨Q, hQ_dim, ?_⟩
  -- Prove `maxParallelSection n Q CE ≤ maxParallelSection n P C` via `cylinder_tilting`.
  let Q_amb : Submodule ℝ (Euc d) := Q_d.map E.subtype
  have hQamb_le_E : Q_amb ≤ E := fun z ⟨y, _, hy⟩ => hy ▸ y.2
  have hQamb_dim : Module.finrank ℝ Q_amb = n := by
    have hinj : Function.Injective (E.subtype.comp Q_d.subtype) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hr : LinearMap.range (E.subtype.comp Q_d.subtype) = Q_amb := by
      ext z; simp [Q_amb, LinearMap.mem_range, Submodule.mem_map]
    rw [← hr]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm.trans hQd_dim
  let F : Submodule ℝ (Euc d) := Q_amb ⊔ Eᗮ
  have hP_le_F : P ≤ F := by
    intro x hxP
    have hsplit : (E.orthogonalProjectionOnto x : Euc d) + (Eᗮ.orthogonalProjectionOnto x : Euc d) = x := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal]
      simp
    rw [← hsplit]
    have h1 : (E.orthogonalProjectionOnto x : Euc d) ∈ Q_amb :=
      ⟨E.orthogonalProjectionOnto x, hPE_le_Q ⟨x, hxP, rfl⟩, rfl⟩
    exact Submodule.add_mem_sup h1 (Eᗮ.orthogonalProjectionOnto x).2
  unfold maxParallelSection
  have hne_Q : {v : ℝ | ∃ b : Euc (n + 4), b ∈ Qᗮ ∧
      v = (μHE[n] (CE ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))).toReal}.Nonempty :=
    ⟨_, 0, Submodule.zero_mem _, rfl⟩
  refine csSup_le hne_Q ?_
  rintro v ⟨b, hbQ, rfl⟩
  -- Nonnegativity helper for RHS.
  have hC_sub_ball : C ⊆ Metric.closedBall (0 : Euc d) 1 := inter_subset_left
  have hrhs_nn : 0 ≤ sSup {v : ℝ | ∃ b' : Euc d, b' ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b' + x) '' (P : Set (Euc d))))).toReal} :=
    le_trans ENNReal.toReal_nonneg (le_csSup (maxParallelSection_bddAbove hC_sub_ball hP) ⟨0, Submodule.zero_mem _, rfl⟩)
  by_cases hb1 : 1 ≤ ‖b‖
  · -- When `‖b‖ ≥ 1`, the slice `CE ∩ (b + Q)` is at most `{b}`, which has `μHE[n] = 0`.
    have hsub : CE ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))) ⊆ ({b} : Set (Euc (n + 4))) := by
      rintro z ⟨hzCE, x, hxQ, rfl⟩
      have hzn : ‖b + x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzCE.1
      have horth : inner ℝ x b = 0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hxQ
      have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
        rw [add_comm b x, norm_add_sq_real, horth]; ring
      have hx0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x, norm_nonneg b, norm_nonneg (b + x)]
      simp [norm_eq_zero.mp hx0]
    have hzero : μHE[n] ({b} : Set (Euc (n + 4))) = 0 := by
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
      have := Measure.nullSingletonClass_hausdorff (Euc (n + 4)) (by positivity : (0 : ℝ) < n)
      rw [measure_singleton]
      simp
    rw [measure_mono_null hsub hzero, ENNReal.toReal_zero]
    exact hrhs_nn
  · push Not at hb1
    let R : ℝ := Real.sqrt (1 - ‖b‖ ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg b])
    let b_d : Euc d := (eE b : Euc d)
    have hb_d_norm : ‖b_d‖ = ‖b‖ := eE.norm_map b
    have hb_d_Fperp : b_d ∈ Fᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hzF
      rcases Submodule.mem_sup.mp hzF with ⟨q, hq, y, hy, rfl⟩
      rw [inner_add_left]
      have h1 : inner ℝ q b_d = 0 := by
        rcases hq with ⟨q', hq', rfl⟩
        have hqQ : eE.symm q' ∈ Q := by change eE (eE.symm q') ∈ Q_d; rw [eE.apply_symm_apply]; exact hq'
        have h0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hqQ
        calc
          inner ℝ (q' : Euc d) b_d = inner ℝ (eE (eE.symm q') : Euc d) (eE b : Euc d) := by simp [b_d]
          _ = inner ℝ (eE.symm q') b := eE.inner_map_map _ _
          _ = 0 := h0
      have h2 : inner ℝ y b_d = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal E _).mp hy b_d (eE b).2
      rw [h1, h2, add_zero]
    -- Set up `Euc D ≃ₗᵢ[ℝ] F` and pull `Q_amb`, `P` back to `Euc D`.
    let D : ℕ := Module.finrank ℝ F
    have hD : n ≤ D := by
      calc
        n = Module.finrank ℝ P := hP.symm
        _ ≤ Module.finrank ℝ F := Submodule.finrank_mono hP_le_F
    let eF : Euc D ≃ₗᵢ[ℝ] F := ((stdOrthonormalBasis ℝ F).reindex (finCongr rfl)).repr.symm
    let Q_F : Submodule ℝ (Euc D) := Q_amb.comap (F.subtype.comp eF.toLinearEquiv.toLinearMap)
    let P_F : Submodule ℝ (Euc D) := P.comap (F.subtype.comp eF.toLinearEquiv.toLinearMap)
    have hQF_dim : Module.finrank ℝ Q_F = n := by
      have hQ_le_F : Q_amb ≤ F := le_sup_left
      let eqv : Q_F ≃ₗ[ℝ] Q_amb :=
        { toFun := fun x => ⟨(eF x.1 : Euc d), x.2⟩
          invFun := fun y => ⟨eF.symm ⟨y.1, hQ_le_F y.2⟩, by change (eF (eF.symm ⟨y.1, _⟩) : Euc d) ∈ Q_amb; simp [y.2]⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp
          map_smul' := fun _ _ => by apply Subtype.ext; simp
          left_inv := fun x => by apply Subtype.ext; simp
          right_inv := fun y => by apply Subtype.ext; simp }
      rw [eqv.finrank_eq, hQamb_dim]
    have hPF_dim : Module.finrank ℝ P_F = n := by
      let eqv : P_F ≃ₗ[ℝ] P :=
        { toFun := fun x => ⟨(eF x.1 : Euc d), x.2⟩
          invFun := fun y => ⟨eF.symm ⟨y.1, hP_le_F y.2⟩, by change (eF (eF.symm ⟨y.1, _⟩) : Euc d) ∈ P; simp [y.2]⟩
          map_add' := fun _ _ => by apply Subtype.ext; simp
          map_smul' := fun _ _ => by apply Subtype.ext; simp
          left_inv := fun x => by apply Subtype.ext; simp
          right_inv := fun y => by apply Subtype.ext; simp }
      rw [eqv.finrank_eq, hP]
    let eQ : Euc n ≃ₗᵢ[ℝ] Q_F := ((stdOrthonormalBasis ℝ Q_F).reindex (finCongr hQF_dim)).repr.symm
    -- Define the rescaled polyhedron `A ⊆ Euc n`.
    let A : Set (Euc n) :=
      {y : Euc n | ∀ a : Fin m, inner ℝ (u a) (b_d + R • (eF (eQ y : Euc D) : Euc d)) ≤ s a}
    have hA_poly : IsPolyhedron A := by
      let φ : Fin m → (Euc n →L[ℝ] ℝ) := fun a =>
        (innerSL ℝ (u a)).comp
          (R • (F.subtype.toContinuousLinearMap.comp
            (eF.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (Q_F.subtype.toContinuousLinearMap.comp eQ.toContinuousLinearEquiv.toContinuousLinearMap))))
      refine ⟨m, fun a => (InnerProductSpace.toDual ℝ (Euc n)).symm (φ a),
        fun a => s a - inner ℝ (u a) b_d, ?_⟩
      ext y
      simp only [A, mem_ofPred_eq]
      refine forall_congr' fun a => ?_
      rw [InnerProductSpace.toDual_symm_apply]
      have hφ : φ a y = inner ℝ (u a) (R • (eF (eQ y : Euc D) : Euc d)) := rfl
      rw [hφ, inner_add_right]
      constructor <;> intro h <;> linarith
    -- Apply Cylinder Tilting in `Euc D`!
    have htilt := cylinder_tilting hn hD Q_F eQ hA_poly P_F hPF_dim
    let CF : Set (Euc D) := Metric.closedBall (0 : Euc D) 1 ∩
      {w : Euc D | eQ.symm (Q_F.orthogonalProjectionOnto w) ∈ A}
    -- Relate LHS: `R ^ n * (volume (A ∩ B^n)).toReal = (μHE[n] (CE ∩ (b + Q))).toReal`.
    have hlhs : (μHE[n] (CE ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))))).toReal =
        R ^ n * (volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal := by
      let L_QE : Euc n →ₗᵢ[ℝ] Euc (n + 4) :=
        { toLinearMap :=
            { toFun := fun y => eE.symm ⟨(eF (eQ y : Euc D) : Euc d), hQamb_le_E (eQ y).2⟩
              map_add' := fun y₁ y₂ => by
                rw [← map_add eE.symm]; congr 1; apply Subtype.ext; simp
              map_smul' := fun r y => by
                rw [← map_smul eE.symm]; congr 1; apply Subtype.ext; simp }
          norm_map' := fun y => by
            change ‖eE.symm ⟨(eF (eQ y : Euc D) : Euc d), _⟩‖ = ‖y‖
            rw [eE.symm.norm_map]
            change ‖(eF (eQ y : Euc D) : Euc d)‖ = ‖y‖
            rw [show ‖(eF (eQ y : Euc D) : Euc d)‖ = ‖eF (eQ y : Euc D)‖ from rfl,
              eF.norm_map, show ‖(eQ y : Euc D)‖ = ‖eQ y‖ from rfl, eQ.norm_map] }
      have himg : (fun y => b + R • L_QE y) '' (A ∩ Metric.closedBall (0 : Euc n) 1) =
          CE ∩ ((fun x => b + x) '' (Q : Set (Euc (n + 4)))) := by
        ext z
        simp only [CE, mem_image, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
          have hL_in_Q : L_QE y ∈ Q := by
            change eE (L_QE y) ∈ Q_d
            have heq : (eE (L_QE y) : Euc d) = (eF (eQ y : Euc D) : Euc d) := by
              change (eE (eE.symm ⟨(eF (eQ y : Euc D) : Euc d), _⟩) : Euc d) = _
              simp
            rcases (eQ y).2 with ⟨q', hq', hq'eq⟩
            have : eE (L_QE y) = q' := Subtype.ext (heq.trans hq'eq.symm)
            rwa [this]
          have horth : inner ℝ (R • L_QE y) b = 0 :=
            (Submodule.mem_orthogonal Q _).mp hbQ _ (Q.smul_mem R hL_in_Q)
          have hnorm_sq : ‖b + R • L_QE y‖ ^ 2 = ‖b‖ ^ 2 + R ^ 2 * ‖y‖ ^ 2 := by
            rw [add_comm b _, norm_add_sq_real, horth, norm_smul, L_QE.norm_map,
              Real.norm_of_nonneg (le_of_lt hR_pos)]
            ring
          refine ⟨⟨?_, fun a => ?_⟩, R • L_QE y, Q.smul_mem R hL_in_Q, rfl⟩
          · have hR2 : R ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg b])
            have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
            have hle1 : ‖b + R • L_QE y‖ ^ 2 ≤ 1 := by
              rw [hnorm_sq, hR2]; nlinarith [norm_nonneg b]
            nlinarith [norm_nonneg (b + R • L_QE y)]
          · have heE_val : (eE (b + R • L_QE y) : Euc d) = b_d + R • (eF (eQ y : Euc D) : Euc d) := by
              rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
              congr 2
              change (eE (eE.symm ⟨(eF (eQ y : Euc D) : Euc d), _⟩) : Euc d) = _
              simp
            rw [heE_val]
            exact hyA a
        · rintro ⟨⟨hz1, hz_ineq⟩, x, hxQ, rfl⟩
          have hx_Qamb : (eE x : Euc d) ∈ Q_amb := ⟨eE x, hxQ, rfl⟩
          let w : Euc D := eF.symm ⟨(eE x : Euc d), (le_sup_left : Q_amb ≤ F) hx_Qamb⟩
          have hw_QF : w ∈ Q_F := by
            change (eF w : Euc d) ∈ Q_amb; simp [w, hx_Qamb]
          let y : Euc n := R⁻¹ • eQ.symm ⟨w, hw_QF⟩
          have hRLy : R • L_QE y = x := by
            apply eE.injective
            apply Subtype.ext
            rw [map_smul, Submodule.coe_smul]
            change R • (eE (eE.symm ⟨(eF (eQ y : Euc D) : Euc d), _⟩) : Euc d) = (eE x : Euc d)
            simp only [LinearIsometryEquiv.apply_symm_apply]
            have heQy : (eQ y : Euc D) = R⁻¹ • w := by
              dsimp only [y]
              rw [map_smul, Submodule.coe_smul, eQ.apply_symm_apply]
            rw [heQy, map_smul, Submodule.coe_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos),
              one_smul]
            simp [w]
          refine ⟨y, ⟨fun a => ?_, ?_⟩, by rw [hRLy]⟩
          · have hL_val : (eE (L_QE y) : Euc d) = (eF (eQ y : Euc D) : Euc d) := by
              change (eE (eE.symm ⟨(eF (eQ y : Euc D) : Euc d), _⟩) : Euc d) = _
              simp
            have heval : b_d + R • (eF (eQ y : Euc D) : Euc d) = (eE (b + x) : Euc d) := by
              have h2 : (eE (b + R • L_QE y) : Euc d) = b_d + R • (eF (eQ y : Euc D) : Euc d) := by
                rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, hL_val]
              rw [← hRLy, h2]
            rw [heval]
            exact hz_ineq a
          · have horth : inner ℝ x b = 0 := (Submodule.mem_orthogonal Q _).mp hbQ _ hxQ
            have hsq : ‖x‖ ^ 2 + ‖b‖ ^ 2 = ‖b + x‖ ^ 2 := by
              rw [add_comm b x, norm_add_sq_real, horth]; ring
            have hnx : ‖x‖ = R * ‖y‖ := by
              rw [← hRLy, norm_smul, L_QE.norm_map, Real.norm_of_nonneg (le_of_lt hR_pos)]
            have hR2 : R ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg b])
            have hbx2 : ‖b + x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (b + x)]
            have hle1 : R ^ 2 * ‖y‖ ^ 2 ≤ R ^ 2 := by
              have h1 : ‖x‖ ^ 2 = R ^ 2 * ‖y‖ ^ 2 := by rw [hnx]; ring
              linarith
            have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [pow_pos hR_pos 2]
            nlinarith [norm_nonneg y]
      have hmu_eq : (μHE[n] : Measure (Euc n)) = volume := by
        have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc n)
        rwa [finrank_euclideanSpace_fin] at h
      rw [← himg, muHE_image_smul_add hR_pos b L_QE, hmu_eq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR_pos) n)]
    -- Relate RHS: `R ^ n * maxParallelSection n P_F CF ≤ maxParallelSection n P C`.
    have hrhs : R ^ n * maxParallelSection n P_F CF ≤
        sSup {v : ℝ | ∃ b' : Euc d, b' ∈ Pᗮ ∧
          v = (μHE[n] (C ∩ ((fun x => b' + x) '' (P : Set (Euc d))))).toReal} := by
      unfold maxParallelSection
      have hne_PF : {v : ℝ | ∃ b' : Euc D, b' ∈ P_Fᗮ ∧
          v = (μHE[n] (CF ∩ ((fun x => b' + x) '' (P_F : Set (Euc D))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (pow_nonneg (le_of_lt hR_pos) n)]
      refine csSup_le (hne_PF.image _) ?_
      rintro _ ⟨_, ⟨b', hb'PF, rfl⟩, rfl⟩
      simp only [smul_eq_mul]
      let b_tot : Euc d := b_d + R • (eF b' : Euc d)
      have hb_tot_Pperp : b_tot ∈ Pᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hxP
        rw [inner_add_right, real_inner_smul_right]
        have h1 : inner ℝ x b_d = 0 :=
          (Submodule.mem_orthogonal F _).mp hb_d_Fperp x (hP_le_F hxP)
        have h2 : inner ℝ x (eF b' : Euc d) = 0 := by
          let w : Euc D := eF.symm ⟨x, hP_le_F hxP⟩
          have hw : w ∈ P_F := by change (eF w : Euc d) ∈ P; simp [w, hxP]
          have h0 := (Submodule.mem_orthogonal P_F _).mp hb'PF w hw
          calc
            inner ℝ x (eF b' : Euc d) = inner ℝ (eF w : Euc d) (eF b' : Euc d) := by simp [w]
            _ = inner ℝ w b' := eF.inner_map_map w b'
            _ = 0 := h0
        rw [h1, h2, mul_zero, add_zero]
      let L_F : Euc D →ₗᵢ[ℝ] Euc d := F.subtypeₗᵢ.comp eF.toLinearIsometry
      have hLF : ∀ w : Euc D, L_F w = (eF w : Euc d) := fun _ => rfl
      have hsub : (fun w => b_d + R • L_F w) '' (CF ∩ ((fun x => b' + x) '' (P_F : Set (Euc D)))) ⊆
          C ∩ ((fun x => b_tot + x) '' (P : Set (Euc d))) := by
        rintro _ ⟨w, ⟨⟨hwB, hwA⟩, x, hxPF, rfl⟩, rfl⟩
        refine ⟨⟨?_, fun a => ?_⟩, R • (eF x : Euc d), P.smul_mem R hxPF, ?_⟩
        · simp only [Metric.mem_closedBall, dist_zero_right] at hwB ⊢
          have horth : inner ℝ (R • L_F (b' + x)) b_d = 0 := by
            rw [hLF]
            exact (Submodule.mem_orthogonal F _).mp hb_d_Fperp _ (F.smul_mem R (eF (b' + x)).2)
          have hsq : ‖b_d + R • L_F (b' + x)‖ ^ 2 = ‖b‖ ^ 2 + R ^ 2 * ‖b' + x‖ ^ 2 := by
            rw [add_comm b_d _, norm_add_sq_real, horth, hb_d_norm, norm_smul,
              L_F.norm_map, Real.norm_of_nonneg (le_of_lt hR_pos)]
            ring
          have hR2 : R ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg b])
          have hw2 : ‖b' + x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (b' + x)]
          have hle1 : ‖b_d + R • L_F (b' + x)‖ ^ 2 ≤ 1 := by
            rw [hsq, hR2]; nlinarith [norm_nonneg b]
          nlinarith [norm_nonneg (b_d + R • L_F (b' + x))]
        · -- Key orthogonality: `u a ∈ E` is orthogonal to `eF(w) - eF(Π_{Q_F} w) ∈ Eᗮ`!
          have hdiff_Eperp : (eF (b' + x) : Euc d) - (eF (Q_F.orthogonalProjectionOnto (b' + x) : Euc D) : Euc d) ∈ Eᗮ := by
            have hmemF : (eF (b' + x) : Euc d) ∈ Q_amb ⊔ Eᗮ := (eF (b' + x)).2
            rcases Submodule.mem_sup.mp hmemF with ⟨q, hq, y, hy, hqy⟩
            have hq_QF : eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩ ∈ Q_F := by
              change (eF (eF.symm ⟨q, _⟩) : Euc d) ∈ Q_amb; simp [hq]
            have hy_QFperp : eF.symm ⟨y, (le_sup_right : Eᗮ ≤ F) hy⟩ ∈ Q_Fᗮ := by
              rw [Submodule.mem_orthogonal]
              intro z hzQF
              have h1 : inner ℝ (eF z : Euc d) y = 0 :=
                (Submodule.mem_orthogonal E _).mp hy _ (hQamb_le_E hzQF)
              calc
                inner ℝ z (eF.symm ⟨y, (le_sup_right : Eᗮ ≤ F) hy⟩)
                  = inner ℝ (eF z) (eF (eF.symm ⟨y, (le_sup_right : Eᗮ ≤ F) hy⟩)) := (eF.inner_map_map _ _).symm
                _ = inner ℝ (eF z : Euc d) y := by simp
                _ = 0 := h1
            have hsplit_w : b' + x = eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩ + eF.symm ⟨y, (le_sup_right : Eᗮ ≤ F) hy⟩ := by
              apply eF.injective; apply Subtype.ext; rw [map_add, Submodule.coe_add]; simp [hqy]
            have hproj_eq : (Q_F.orthogonalProjectionOnto (b' + x) : Euc D) = eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩ := by
              rw [hsplit_w, map_add, Submodule.coe_add]
              have h1 : (Q_F.orthogonalProjectionOnto (eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩) : Euc D) =
                  eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩ :=
                congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hq_QF⟩)
              have h2 : Q_F.orthogonalProjectionOnto (eF.symm ⟨y, (le_sup_right : Eᗮ ≤ F) hy⟩) = 0 :=
                Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hy_QFperp
              rw [h1, h2, Submodule.coe_zero, add_zero]
            rw [hproj_eq]
            have hsub_eq : (eF (b' + x) : Euc d) - (eF (eF.symm ⟨q, (le_sup_left : Q_amb ≤ F) hq⟩) : Euc d) = y := by
              rw [eF.apply_symm_apply, ← hqy]; abel
            rwa [hsub_eq]
          have hinner_eq : inner ℝ (u a) (b_d + R • L_F (b' + x)) =
              inner ℝ (u a) (b_d + R • (eF (eQ (eQ.symm (Q_F.orthogonalProjectionOnto (b' + x))) : Euc D) : Euc d)) := by
            rw [eQ.apply_symm_apply, hLF]
            have h0 : inner ℝ (u a) ((eF (b' + x) : Euc d) -
                (eF (Q_F.orthogonalProjectionOnto (b' + x) : Euc D) : Euc d)) = 0 :=
              (Submodule.mem_orthogonal E _).mp hdiff_Eperp (u a) (hu_mem a)
            have h0' : inner ℝ (u a) (eF (b' + x) : Euc d) =
                inner ℝ (u a) (eF (Q_F.orthogonalProjectionOnto (b' + x) : Euc D) : Euc d) :=
              sub_eq_zero.mp (by rwa [inner_sub_right] at h0)
            rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0']
          rw [hinner_eq]
          exact hwA a
        · dsimp only [b_tot]
          rw [hLF, map_add, Submodule.coe_add, smul_add, add_assoc]
      have hmu_le : ENNReal.ofReal (R ^ n) * μHE[n] (CF ∩ ((fun x => b' + x) '' (P_F : Set (Euc D)))) ≤
          μHE[n] (C ∩ ((fun x => b_tot + x) '' (P : Set (Euc d)))) := by
        rw [← muHE_image_smul_add hR_pos b_d L_F]
        exact measure_mono hsub
      have hfin_rhs : μHE[n] (C ∩ ((fun x => b_tot + x) '' (P : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega hC_sub_ball hP hb_tot_Pperp) ENNReal.ofReal_lt_top)
      have hto := ENNReal.toReal_mono hfin_rhs hmu_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR_pos) n)] at hto
      exact le_trans hto (le_csSup (maxParallelSection_bddAbove hC_sub_ball hP) ⟨b_tot, hb_tot_Pperp, rfl⟩)
    rw [hlhs]
    exact le_trans (mul_le_mul_of_nonneg_left htilt (pow_nonneg (le_of_lt hR_pos) n)) hrhs

/-! ### Part 5: Full Cutting-Rank-`≤ n + 4` Theorem 9.1 and Unconditional Theorem 8.7 -/

private lemma cutting_rank_even_fcp {n m M : ℕ} (hn : 1 ≤ n)
    {C : Fin M → Set (Euc (n + 4 + 2 * m))}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc (n + 4 + 2 * m)) 1) C)
    (P : Fin M → Submodule ℝ (Euc (n + 4 + 2 * m)))
    (hP : ∀ i, Module.finrank ℝ (P i) = n)
    (hcut : ∀ i, (interior (C i)).Nonempty → HasCuttingRankAtMost (n + 4) (C i)) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  let d : ℕ := n + 4 + 2 * m
  let r : ℕ := m + 2
  have hd_eq : d = n + 2 * r := by omega
  let S : ℝ := ∑ i : Fin M, maxParallelSection n (P i) (C i)
  -- Per-cell `r`-th forward difference bound `forwardDiff h r V_{C_i} t ≤ π^r * A_{P_i}(C_i) * h^r`.
  have hcell_fd : ∀ (i : Fin M) {t h : ℝ}, 0 < h → 0 ≤ t → t + (r : ℝ) * h ≤ 1 →
      forwardDiff h r
        (fun τ => (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) t ≤
        Real.pi ^ r * maxParallelSection n (P i) (C i) * h ^ r := by
    intro i t h hh ht0 ht1
    by_cases hint : (interior (C i)).Nonempty
    · obtain ⟨k, u, s, hu_rank, hCi_eq⟩ := hcut i hint
      -- Extend `span (range u)` to an `(n+4)`-dimensional subspace `E ≤ Euc d`.
      let U : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range u)
      have hE_exists : ∃ E : Submodule ℝ (Euc d), U ≤ E ∧ Module.finrank ℝ E = n + 4 := by
        have hrem : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = d := by
          have h := Submodule.finrank_add_finrank_orthogonal U
          rwa [finrank_euclideanSpace_fin] at h
        let q : ℕ := (n + 4) - Module.finrank ℝ U
        have hq_le : q ≤ Module.finrank ℝ Uᗮ := by omega
        let bperp := stdOrthonormalBasis ℝ Uᗮ
        let addVecs : Fin q → Euc d := fun j => (bperp (Fin.castLE hq_le j) : Euc d)
        let W : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range addVecs)
        have hW_le : W ≤ Uᗮ := Submodule.span_le.mpr fun x ⟨j, hj⟩ => hj ▸ (bperp (Fin.castLE hq_le j)).2
        have hW_dim : Module.finrank ℝ W = q := by
          have horth : Orthonormal ℝ addVecs :=
            ⟨fun j => bperp.orthonormal.1 _, fun j₁ j₂ hne =>
              bperp.orthonormal.2 (fun h => hne (Fin.castLE_injective hq_le h))⟩
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
        have hinf : U ⊓ W = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ => by
          rw [Submodule.mem_bot]
          exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal U _).mp (hW_le hx2) x hx1)
        refine ⟨U ⊔ W, le_sup_left, ?_⟩
        have h := Submodule.finrank_sup_add_finrank_inf_eq U W
        have hU_rank : Module.finrank ℝ U ≤ n + 4 := hu_rank
        rw [hinf, finrank_bot, add_zero, hW_dim] at h
        dsimp only [q] at h
        omega
      obtain ⟨E, hU_le_E, hE_dim⟩ := hE_exists
      have hu_mem : ∀ a : Fin k, u a ∈ E := fun a => hU_le_E (Submodule.subset_span ⟨a, rfl⟩)
      let eE : Euc (n + 4) ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE_dim)).repr.symm
      have hEp_dim : Module.finrank ℝ Eᗮ = 2 * m := by
        have h := Submodule.finrank_add_finrank_orthogonal E
        rw [finrank_euclideanSpace_fin, hE_dim] at h; omega
      let eEp : Euc (2 * m) ≃ₗᵢ[ℝ] Eᗮ := ((stdOrthonormalBasis ℝ Eᗮ).reindex (finCongr hEp_dim)).repr.symm
      -- Build an orthogonal rotation `O : Euc d ≃ₗᵢ[ℝ] Euc d` sending the first `n+4` coords to `E`.
      let O : Euc d ≃ₗᵢ[ℝ] Euc d := by
        let splitF : Euc d →ₗ[ℝ] Euc d :=
          { toFun := fun z =>
              (eE (WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) : Euc d) +
              (eEp (WithLp.toLp 2 fun j : Fin (2 * m) => z ⟨n + 4 + j.val, by omega⟩) : Euc d)
            map_add' := fun x y => by
              have h1 : (WithLp.toLp 2 fun j : Fin (n + 4) => (x + y) (Fin.castLE (by omega) j)) =
                  (WithLp.toLp 2 fun j : Fin (n + 4) => x (Fin.castLE (by omega) j)) +
                  (WithLp.toLp 2 fun j : Fin (n + 4) => y (Fin.castLE (by omega) j)) := by ext j; rfl
              have h2 : (WithLp.toLp 2 fun j : Fin (2 * m) => (x + y) ⟨n + 4 + j.val, by omega⟩) =
                  (WithLp.toLp 2 fun j : Fin (2 * m) => x ⟨n + 4 + j.val, by omega⟩) +
                  (WithLp.toLp 2 fun j : Fin (2 * m) => y ⟨n + 4 + j.val, by omega⟩) := by ext j; rfl
              rw [h1, h2, map_add, map_add, Submodule.coe_add, Submodule.coe_add]; abel
            map_smul' := fun c x => by
              have h1 : (WithLp.toLp 2 fun j : Fin (n + 4) => (c • x) (Fin.castLE (by omega) j)) =
                  c • (WithLp.toLp 2 fun j : Fin (n + 4) => x (Fin.castLE (by omega) j)) := by ext j; rfl
              have h2 : (WithLp.toLp 2 fun j : Fin (2 * m) => (c • x) ⟨n + 4 + j.val, by omega⟩) =
                  c • (WithLp.toLp 2 fun j : Fin (2 * m) => x ⟨n + 4 + j.val, by omega⟩) := by ext j; rfl
              rw [h1, h2, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add]; rfl }
        have hnorm : ∀ z : Euc d, ‖splitF z‖ = ‖z‖ := by
          intro z
          let x1 : Euc (n + 4) := WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)
          let x2 : Euc (2 * m) := WithLp.toLp 2 fun j : Fin (2 * m) => z ⟨n + 4 + j.val, by omega⟩
          have horth : inner ℝ (eE x1 : Euc d) (eEp x2 : Euc d) = 0 :=
            (Submodule.mem_orthogonal E _).mp (eEp x2).2 _ (eE x1).2
          have hsq : ‖splitF z‖ ^ 2 = ‖z‖ ^ 2 := by
            change ‖(eE x1 : Euc d) + (eEp x2 : Euc d)‖ ^ 2 = ‖z‖ ^ 2
            rw [norm_add_sq_real, horth, mul_zero, add_zero,
              show ‖(eE x1 : Euc d)‖ = ‖eE x1‖ from rfl, eE.norm_map,
              show ‖(eEp x2 : Euc d)‖ = ‖eEp x2‖ from rfl, eEp.norm_map,
              EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.val < n + 4)]
            congr 1
            · symm; refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨Fin.castLE (by omega) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
                (fun _ _ => rfl)
            · symm; refine Finset.sum_bij (fun j hj => ⟨j.val - (n + 4), by have := (Finset.mem_filter.mp hj).2; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun j₁ hj₁ j₂ hj₂ h => by
                  have h1 := (Finset.mem_filter.mp hj₁).2
                  have h2 := (Finset.mem_filter.mp hj₂).2
                  have hv := congrArg Fin.val h; dsimp only at hv
                  exact Fin.ext (by omega))
                (fun j _ => ⟨⟨n + 4 + j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  by apply Fin.ext; dsimp only; omega⟩)
                (fun j hj => by
                  have hnot := (Finset.mem_filter.mp hj).2
                  change ‖z j‖ ^ 2 = ‖z ⟨n + 4 + (j.val - (n + 4)), _⟩‖ ^ 2
                  exact congrArg (fun a => ‖z a‖ ^ 2) (Fin.ext (by dsimp only; omega)))
          nlinarith [norm_nonneg (splitF z), norm_nonneg z]
        let L : Euc d →ₗᵢ[ℝ] Euc d := { toLinearMap := splitF, norm_map' := hnorm }
        have hsurj : Function.Surjective L.toLinearMap :=
          LinearMap.injective_iff_surjective.mp L.injective
        exact { toLinearEquiv := LinearEquiv.ofBijective L.toLinearMap ⟨L.injective, hsurj⟩
                norm_map' := L.norm_map }
      let CE : Set (Euc (n + 4)) := Metric.closedBall (0 : Euc (n + 4)) 1 ∩
        {x : Euc (n + 4) | ∀ a : Fin k, inner ℝ (u a) (eE x : Euc d) ≤ s a}
      have hCE_closed : IsClosed CE := by
        refine Metric.isClosed_closedBall.inter ?_
        have heq : {x : Euc (n + 4) | ∀ a : Fin k, inner ℝ (u a) (eE x : Euc d) ≤ s a} =
            ⋂ a : Fin k, {x : Euc (n + 4) | inner ℝ (u a) (eE x : Euc d) ≤ s a} := by
          ext x; simp
        rw [heq]
        exact isClosed_iInter fun a =>
          isClosed_le (continuous_const.inner (continuous_subtype_val.comp eE.continuous)) continuous_const
      have hCE_conv : Convex ℝ CE := by
        refine (convex_closedBall (0 : Euc (n + 4)) 1).inter fun x hx y hy a b ha hb hab j => ?_
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
          inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1 := mul_le_mul_of_nonneg_left (hx j) ha
        have h2 := mul_le_mul_of_nonneg_left (hy j) hb
        have hsum : a * s j + b * s j = s j := by rw [← add_mul, hab, one_mul]
        linarith
      let C_rot : Set (Euc d) := O ⁻¹' (C i)
      have hC_rot_eq : C_rot = Metric.closedBall (0 : Euc d) 1 ∩
          (fun z : Euc d => WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) ⁻¹' CE := by
        ext z
        simp only [C_rot, mem_preimage, hCi_eq, CE, mem_inter_iff, mem_ofPred_eq,
          Metric.mem_closedBall, dist_zero_right, O.norm_map]
        have hproj_norm : ‖WithLp.toLp 2 (fun j : Fin (n + 4) => z (Fin.castLE (by omega) j))‖ ≤ ‖z‖ := by
          have hsq : ‖WithLp.toLp 2 (fun j : Fin (n + 4) => z (Fin.castLE (by omega) j))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            change ∑ j : Fin (n + 4), ‖z (Fin.castLE (by omega) j)‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2
            rw [← Finset.sum_image (f := fun i => ‖z i‖ ^ 2) (g := Fin.castLE (by omega))
              (fun _ _ _ _ h => Fin.castLE_injective (by omega) h)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (n + 4) => z (Fin.castLE (by omega) j))), norm_nonneg z]
        have hinner_O : ∀ a : Fin k, inner ℝ (u a) (O z) =
            inner ℝ (u a) (eE (WithLp.toLp 2 fun j : Fin (n + 4) => z (Fin.castLE (by omega) j)) : Euc d) := by
          intro a
          change inner ℝ (u a) ((eE _ : Euc d) + (eEp _ : Euc d)) = _
          rw [inner_add_right, (Submodule.mem_orthogonal E _).mp (eEp _).2 (u a) (hu_mem a), add_zero]
        constructor
        · rintro ⟨hz1, hall⟩
          exact ⟨hz1, le_trans hproj_norm hz1, fun a => by rw [← hinner_O a]; exact hall a⟩
        · rintro ⟨hz1, _, hall⟩
          exact ⟨hz1, fun a => by rw [hinner_O a]; exact hall a⟩
      have hvol_rot : ∀ τ : ℝ,
          (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal =
          (volume (C_rot ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal := by
        intro τ
        have hpre : O ⁻¹' (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) =
            C_rot ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ) := by
          ext z; simp [C_rot, Metric.mem_closedBall, dist_zero_right]
        rw [← hpre, O.measurePreserving.measure_preimage
          ((hpart.1 i).1.measurableSet.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet]
      have hfd_eq :
          forwardDiff h r (fun τ => (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) t =
          forwardDiff h r (fun τ => (volume (C_rot ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) t :=
        forwardDiff_congr fun j _ => hvol_rot _
      rw [hfd_eq]
      obtain ⟨Q, hQ_dim, hQ_le⟩ :=
        maxParallelSection_slice_le_of_cuttingSpace hn (by omega : n + 4 ≤ d) E hE_dim hu_mem eE (P i) (hP i)
      rw [← hCi_eq] at hQ_le
      have hfd_bound := forwardDiff_cylindrical_le hn m
        ((hpart.1 i).1.measurableSet.preimage O.continuous.measurable)
        (by change C_rot ⊆ Metric.closedBall 0 1; rw [hC_rot_eq]; exact inter_subset_left)
        hCE_closed hCE_conv inter_subset_left hC_rot_eq hQ_dim hh ht0 ht1
      exact le_trans hfd_bound
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ_le (pow_nonneg (le_of_lt Real.pi_pos) r))
          (pow_nonneg (le_of_lt hh) r))
    · -- Cell with empty interior has volume 0, so `forwardDiff = 0 ≤ RHS`!
      have hvol0 : volume (C i) = 0 := volume_eq_zero_of_empty_interior_convex (hpart.1 i).2.1 hint
      have hfun0 : (fun τ => (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) =
          fun _ => 0 := by
        ext τ; rw [measure_mono_null inter_subset_left hvol0, ENNReal.toReal_zero]
      rw [hfun0, forwardDiff_zero_fun]
      have hsec_nn : 0 ≤ maxParallelSection n (P i) (C i) := by
        unfold maxParallelSection
        exact le_trans ENNReal.toReal_nonneg
          (le_csSup (maxParallelSection_bddAbove (hpart.1 i).2.2 (hP i)) ⟨0, Submodule.zero_mem _, rfl⟩)
      exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt Real.pi_pos) r) hsec_nn)
        (pow_nonneg (le_of_lt hh) r)
  -- Sum over cells and let `h ↓ 0`, then `t ↑ 1⁻`.
  have hfor_t : ∀ t : ℝ, 0 < t → t < 1 → omega n * t ^ ((n : ℝ) / 2) ≤ S := by
    intro t ht0 ht1
    have hbound : ∀ h : ℝ, 0 < h → t + (r : ℝ) * h ≤ 1 →
        forwardDiff h r (fun u => u ^ (((n : ℝ) + 2 * (r : ℝ)) / 2)) t ≤
          (Real.pi ^ r * S / omega (n + 2 * r)) * h ^ r := by
      intro h hh hth1
      have hsum_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          ∑ i : Fin M, (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal =
            omega (n + 2 * r) * τ ^ (((n : ℝ) + 2 * (r : ℝ)) / 2) := by
        intro τ hτ0 hτ1
        have hsub : Metric.closedBall (0 : Euc d) (Real.sqrt τ) ⊆ Metric.closedBall (0 : Euc d) 1 :=
          Metric.closedBall_subset_closedBall (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1)
        have hfin : volume (Metric.closedBall (0 : Euc d) (Real.sqrt τ)) ≠ ⊤ := by
          rw [volume_closedBall_euc d (Real.sqrt_nonneg τ)]; exact ENNReal.ofReal_ne_top
        -- Partition volume additivity.
        have hC_meas : ∀ i : Fin M, MeasurableSet (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) :=
          fun i => (hpart.1 i).1.measurableSet.inter Metric.isClosed_closedBall.measurableSet
        have hvol_sum : volume (Metric.closedBall (0 : Euc d) (Real.sqrt τ)) =
            ∑ i : Fin M, volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) := by
          have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin M)), C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) =
              Metric.closedBall (0 : Euc d) (Real.sqrt τ) := by
            simp only [Finset.mem_univ, iUnion_true]
            rw [← Set.iUnion_inter, hpart.2.1, Set.inter_eq_right.mpr hsub]
          conv_lhs => rw [← hunion]
          induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            have hdisj_a : volume ((C a ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) ∩
                ⋃ i ∈ s, C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) = 0 := by
              rw [Set.inter_iUnion₂]
              refine (measure_biUnion_null_iff s.countable_toSet).mpr fun i hi => ?_
              exact measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left)
                (hpart.2.2 a i fun hEq => ha (hEq ▸ hi))
            have hmeas_s : MeasurableSet (⋃ i ∈ s, C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) :=
              Finset.measurableSet_biUnion s fun i _ => hC_meas i
            have hadd := measure_union_add_inter (μ := volume)
              (C a ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ)) hmeas_s
            rw [hdisj_a, add_zero] at hadd
            rw [hadd, ihs]
        have hto : (volume (Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal =
            ∑ i : Fin M, (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal := by
          rw [hvol_sum, ENNReal.toReal_sum fun i _ =>
            ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) hfin.lt_top)]
        rw [← hto, volume_closedBall_euc d (Real.sqrt_nonneg τ),
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (omega_pos _)) (pow_nonneg (Real.sqrt_nonneg _) _))]
        rw [hd_eq]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]
        congr 1; push_cast; ring
      have hfd_sum :
          omega (n + 2 * r) * forwardDiff h r (fun u => u ^ (((n : ℝ) + 2 * (r : ℝ)) / 2)) t =
          ∑ i : Fin M, forwardDiff h r
            (fun τ => (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) t := by
        rw [← forwardDiff_const_mul, ← forwardDiff_sum]
        refine forwardDiff_congr fun j hj => ?_
        have hτ0 : 0 ≤ t + (j : ℝ) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hτ1 : t + (j : ℝ) * h ≤ 1 := by
          have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
          nlinarith
        exact (hsum_step (t + (j : ℝ) * h) hτ0 hτ1).symm
      have hle : omega (n + 2 * r) * forwardDiff h r (fun u => u ^ (((n : ℝ) + 2 * (r : ℝ)) / 2)) t ≤
          Real.pi ^ r * S * h ^ r := by
        rw [hfd_sum]
        calc
          ∑ i : Fin M, forwardDiff h r
              (fun τ => (volume (C i ∩ Metric.closedBall (0 : Euc d) (Real.sqrt τ))).toReal) t
            ≤ ∑ i : Fin M, (Real.pi ^ r * maxParallelSection n (P i) (C i) * h ^ r) :=
              Finset.sum_le_sum fun i _ => hcell_fd i hh (le_of_lt ht0) hth1
          _ = Real.pi ^ r * S * h ^ r := by
              dsimp only [S]; rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hω : 0 < omega (n + 2 * r) := omega_pos (n + 2 * r)
      rw [div_mul_eq_mul_div, le_div_iff₀ hω]
      linarith
    have hderiv := rpow_forwardDiff_bound ht0 ht1 r hbound
    have hω : 0 < omega (n + 2 * r) := omega_pos (n + 2 * r)
    have hpi : 0 < Real.pi ^ r := pow_pos Real.pi_pos r
    have hmul := (le_div_iff₀ hω).mp hderiv
    have hexp : (((n : ℝ) + 2 * (r : ℝ)) / 2) - (r : ℝ) = (n : ℝ) / 2 := by ring
    rw [hexp] at hmul
    have hcoef :
        (∏ j ∈ Finset.range r, (((n : ℝ) + 2 * (r : ℝ)) / 2 - (j : ℝ))) *
          t ^ ((n : ℝ) / 2) * omega (n + 2 * r) =
        Real.pi ^ r * (omega n * t ^ ((n : ℝ) / 2)) := by
      have h1 := omega_add_two_mul n r
      calc
        (∏ j ∈ Finset.range r, (((n : ℝ) + 2 * (r : ℝ)) / 2 - (j : ℝ))) *
            t ^ ((n : ℝ) / 2) * omega (n + 2 * r)
          = (omega (n + 2 * r) *
              ∏ j ∈ Finset.range r, (((n : ℝ) + 2 * (r : ℝ)) / 2 - (j : ℝ))) *
              t ^ ((n : ℝ) / 2) := by ring
        _ = (Real.pi ^ r * omega n) * t ^ ((n : ℝ) / 2) := by rw [h1]
        _ = Real.pi ^ r * (omega n * t ^ ((n : ℝ) / 2)) := by ring
    rw [hcoef] at hmul
    exact le_of_mul_le_mul_left hmul hpi
  have hlim : Filter.Tendsto (fun t : ℝ => omega n * t ^ ((n : ℝ) / 2)) (nhdsWithin 1 (Iio 1))
      (nhds (omega n)) := by
    have hc : ContinuousAt (fun t : ℝ => omega n * t ^ ((n : ℝ) / 2)) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), omega n * t ^ ((n : ℝ) / 2) ≤ S := by
    have hpos : ∀ᶠ (t : ℝ) in nhdsWithin 1 (Iio 1), (0 : ℝ) < t :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht1 ht0
    exact hfor_t t ht0 ht1
  have : Filter.NeBot (nhdsWithin (1 : ℝ) (Iio 1)) := nhdsWithin_Iio_neBot le_rfl
  exact le_of_tendsto hlim hev

/-- **Theorem 9.1 (Cutting-Rank `≤ n + 4` Finite Convex-Partition Inequality, `gc:thm:profiles`,
`graph_capacity.tex:14–120`)**:
For EVERY `1 ≤ n ≤ d`, EVERY finite convex partition `{C_i}` of `B^d` whose full-dimensional cells
each have cutting rank `≤ n + 4` (with individual cutting subspaces allowed to vary arbitrarily by
cell), and arbitrary `n`-planes `P_i`, `∑_i A_{P_i}(C_i) ≥ ω_n`. -/
theorem thm_9_1_cutting_rank_fcp {n d M : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {C : Fin M → Set (Euc d)}
    (hpart : IsFiniteConvexPartition (Metric.closedBall (0 : Euc d) 1) C)
    (P : Fin M → Submodule ℝ (Euc d)) (hP : ∀ i, Module.finrank ℝ (P i) = n)
    (hcut : ∀ i, (interior (C i)).Nonempty → HasCuttingRankAtMost (n + 4) (C i)) :
    omega n ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := by
  by_cases hd : d ≤ n + 4
  · exact fcp_codim_le4 hn hnd hd hpart P hP
  · -- Extend cylindrically by `0` or `1` coordinate to `D = n + 4 + 2 * m` (`d ≤ D`).
    let m : ℕ := (d - (n + 4) + 1) / 2
    let D : ℕ := n + 4 + 2 * m
    have hdD : d ≤ D := by omega
    let ι : Euc d →ₗᵢ[ℝ] Euc D :=
      { toLinearMap :=
          { toFun := fun x => WithLp.toLp 2 fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0
            map_add' := fun x y => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
            map_smul' := fun r x => by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }
        norm_map' := fun x => by
          have hsq : ‖WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            change ∑ i : Fin D, ‖if hi : i.val < d then x ⟨i.val, hi⟩ else 0‖ ^ 2 = ∑ j : Fin d, ‖x j‖ ^ 2
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D => i.val < d)]
            have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < d),
                ‖if hi : i.val < d then x ⟨i.val, hi⟩ else 0‖ ^ 2 = 0 :=
              Finset.sum_eq_zero fun i hi => by have h := (Finset.mem_filter.mp hi).2; simp [h]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨Fin.castLE hdD j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by have h := (Finset.mem_filter.mp hi).2; simp [h])
          change ‖WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)‖ = ‖x‖
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin D => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)), norm_nonneg x] }
    let π : Euc D →L[ℝ] Euc d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z => WithLp.toLp 2 fun j : Fin d => z (Fin.castLE hdD j)
          map_add' := fun _ _ => by ext j; rfl
          map_smul' := fun _ _ => by ext j; rfl }
    have hπι : ∀ x : Euc d, π (ι x) = x := fun x => by
      ext j; change (if hi : j.val < d then x ⟨j.val, hi⟩ else 0) = x j; simp [j.isLt]
    have hnormπ : ∀ z : Euc D, ‖π z‖ ≤ ‖z‖ := fun z => by
      have hsq : ‖π z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        change ∑ j : Fin d, ‖z (Fin.castLE hdD j)‖ ^ 2 ≤ ∑ i : Fin D, ‖z i‖ ^ 2
        rw [← Finset.sum_image (f := fun i => ‖z i‖ ^ 2) (g := Fin.castLE hdD)
          (fun _ _ _ _ h => Fin.castLE_injective hdD h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      nlinarith [norm_nonneg (π z), norm_nonneg z]
    have hinner_ιπ : ∀ (x : Euc d) (z : Euc D), inner ℝ (ι x) z = inner ℝ x (π z) := by
      intro x z
      rw [PiLp.inner_apply, PiLp.inner_apply]
      change ∑ i : Fin D, z i * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) =
        ∑ j : Fin d, z (Fin.castLE hdD j) * x j
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D => i.val < d)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < d),
          z i * (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by have h := (Finset.mem_filter.mp hi).2; simp [h]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨Fin.castLE hdD j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => by have h := (Finset.mem_filter.mp hi).2; simp [h])
    let C' : Fin M → Set (Euc D) := fun i => Metric.closedBall (0 : Euc D) 1 ∩ π ⁻¹' (C i)
    let P' : Fin M → Submodule ℝ (Euc D) := fun i => (P i).map ι.toLinearMap
    have hP'_dim : ∀ i, Module.finrank ℝ (P' i) = n := fun i => by
      have hinj : Function.Injective (ι.toLinearMap.comp (P i).subtype) :=
        ι.injective.comp Subtype.val_injective
      have hr : LinearMap.range (ι.toLinearMap.comp (P i).subtype) = P' i := by
        ext z; simp [P', LinearMap.mem_range, Submodule.mem_map]
      rw [← hr]
      exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm.trans (hP i)
    have hpart' : IsFiniteConvexPartition (Metric.closedBall (0 : Euc D) 1) C' := by
      refine ⟨fun i => ?_, ?_, fun i j hne => ?_⟩
      · exact ⟨Metric.isClosed_closedBall.inter ((hpart.1 i).1.preimage π.continuous),
          (convex_closedBall (0 : Euc D) 1).inter ((hpart.1 i).2.1.linear_preimage π.toLinearMap),
          inter_subset_left⟩
      · apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
        intro z hz
        have hπz : π z ∈ Metric.closedBall (0 : Euc d) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
          exact le_trans (hnormπ z) hz
        rcases mem_iUnion.mp (hpart.2.1.symm ▸ hπz) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hz, hi⟩
      · have hsub : C' i ∩ C' j ⊆ π ⁻¹' (C i ∩ C j) := fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩
        refine measure_mono_null hsub ?_
        let K : Submodule ℝ (Euc D) := LinearMap.range ι.toLinearMap
        have hK_dim : Module.finrank ℝ K = d := by
          rw [(LinearEquiv.ofInjective ι.toLinearMap ι.injective).finrank_eq.symm, finrank_euclideanSpace_fin]
        have hKp_dim : Module.finrank ℝ Kᗮ = D - d := by
          have h := Submodule.finrank_add_finrank_orthogonal K
          rw [finrank_euclideanSpace_fin, hK_dim] at h; omega
        let eK : Euc d ≃ₗᵢ[ℝ] K :=
          { toLinearEquiv := LinearEquiv.ofInjective ι.toLinearMap ι.injective
            norm_map' := ι.norm_map }
        let eKp : Euc (D - d) ≃ₗᵢ[ℝ] Kᗮ :=
          ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hKp_dim)).repr.symm
        let Φ : Euc d × Euc (D - d) → Euc D := fun q => (eK q.1 : Euc D) + (eKp q.2 : Euc D)
        have hmp := measurePreserving_volume_split (d := D) (by omega) K eK eKp
        have hπΦ : ∀ q : Euc d × Euc (D - d), π (Φ q) = q.1 := fun ⟨x, y⟩ => by
          have hπy : π (eKp y : Euc D) = 0 := by
            apply ext_inner_right ℝ; intro w
            rw [inner_zero_left, real_inner_comm, ← hinner_ιπ w (eKp y : Euc D)]
            exact (Submodule.mem_orthogonal K _).mp (eKp y).2 _ ⟨w, rfl⟩
          change π (ι x + (eKp y : Euc D)) = x
          rw [map_add, hπι x, hπy, add_zero]
        have hmeas_ij : MeasurableSet (C i ∩ C j) :=
          (hpart.1 i).1.measurableSet.inter (hpart.1 j).1.measurableSet
        rw [← hmp.measure_preimage (hmeas_ij.preimage π.continuous.measurable).nullMeasurableSet]
        have hpre : Φ ⁻¹' (π ⁻¹' (C i ∩ C j)) = (C i ∩ C j) ×ˢ Set.univ := by ext ⟨x, y⟩; simp [hπΦ]
        rw [hpre, Measure.prod_prod, hpart.2.2 i j hne, zero_mul]
    have hcut' : ∀ i, (interior (C' i)).Nonempty → HasCuttingRankAtMost (n + 4) (C' i) := by
      intro i ⟨z₀, hz₀⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
      have hx₀_ball : Metric.ball (π z₀) ε ⊆ C i := by
        intro x hx
        let z : Euc D := z₀ + ι (x - π z₀)
        have hdist : dist z z₀ < ε := by
          rw [dist_eq_norm, show z - z₀ = ι (x - π z₀) by simp [z], ι.norm_map, ← dist_eq_norm]
          exact Metric.mem_ball.mp hx
        have hz_mem : z ∈ C' i := hball hdist
        have hπz : π z = x := by
          dsimp only [z]; rw [map_add, hπι]; abel
        have := hz_mem.2
        rwa [mem_preimage, hπz] at this
      have hx₀_int : (interior (C i)).Nonempty :=
        ⟨π z₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε, hε, hx₀_ball⟩)⟩
      obtain ⟨k, u, s, hu_rank, hCi_eq⟩ := hcut i hx₀_int
      refine ⟨k, fun a => ι (u a), s, ?_, ?_⟩
      · have hspan : Submodule.span ℝ (Set.range fun a => ι (u a)) =
            (Submodule.span ℝ (Set.range u)).map ι.toLinearMap := by
          rw [Submodule.map_span]; congr 1; ext y; simp
        rw [hspan]
        have hinj : Function.Injective (ι.toLinearMap.comp (Submodule.span ℝ (Set.range u)).subtype) :=
          ι.injective.comp Subtype.val_injective
        have hr : LinearMap.range (ι.toLinearMap.comp (Submodule.span ℝ (Set.range u)).subtype) =
            (Submodule.span ℝ (Set.range u)).map ι.toLinearMap := by
          ext y; simp [LinearMap.mem_range, Submodule.mem_map]
        rw [← hr, (LinearEquiv.ofInjective _ hinj).finrank_eq.symm]
        exact hu_rank
      · ext z
        simp only [C', mem_inter_iff, mem_preimage, hCi_eq, mem_ofPred_eq, Metric.mem_closedBall,
          dist_zero_right, hinner_ιπ]
        exact ⟨fun ⟨hz1, _, hall⟩ => ⟨hz1, hall⟩, fun ⟨hz1, hall⟩ => ⟨hz1, le_trans (hnormπ z) hz1, hall⟩⟩
    have hsec_le : ∀ i : Fin M, maxParallelSection n (P' i) (C' i) ≤ maxParallelSection n (P i) (C i) := by
      intro i
      unfold maxParallelSection
      have hne : {v : ℝ | ∃ b : Euc D, b ∈ (P' i)ᗮ ∧
          v = (μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc D))))).toReal}.Nonempty :=
        ⟨_, 0, Submodule.zero_mem _, rfl⟩
      refine csSup_le hne ?_
      rintro v ⟨b, hbP', rfl⟩
      let b₀ : Euc d := π b
      have hb₀ : b₀ ∈ (P i)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro x hxP
        have h0 := (Submodule.mem_orthogonal (P' i) _).mp hbP' _ ⟨x, hxP, rfl⟩
        change inner ℝ (ι x) b = 0 at h0
        rwa [hinner_ιπ x b] at h0
      let g : Euc d → Euc D := fun w => ι w + (b - ι b₀)
      have hg : Isometry g := Isometry.of_dist_eq fun w₁ w₂ => by
        dsimp only [g]; rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, ι.norm_map]
      have hsub : C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc D))) ⊆
          g '' (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := by
        rintro _ ⟨⟨_, hπz⟩, _, ⟨x, hxP, rfl⟩, rfl⟩
        refine ⟨b₀ + x, ⟨?_, x, hxP, rfl⟩, by change ι (b₀ + x) + (b - ι b₀) = b + ι x; rw [ι.map_add]; abel⟩
        have hπq : π (b + ι x) = b₀ + x := by rw [map_add, hπι x]
        change π (b + ι x) ∈ C i at hπz
        rwa [hπq] at hπz
      have hmu_le : μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc D)))) ≤
          μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := by
        calc
          μHE[n] (C' i ∩ ((fun x => b + x) '' (P' i : Set (Euc D))))
            ≤ μHE[n] (g '' (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d))))) := measure_mono hsub
          _ = μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) := muHE_image_isometry hg _
      have hfin : μHE[n] (C i ∩ ((fun x => b₀ + x) '' (P i : Set (Euc d)))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (muHE_section_le_omega (hpart.1 i).2.2 (hP i) hb₀) ENNReal.ofReal_lt_top)
      exact le_trans (ENNReal.toReal_mono hfin hmu_le)
        (le_csSup (maxParallelSection_bddAbove (hpart.1 i).2.2 (hP i)) ⟨b₀, hb₀, rfl⟩)
    calc
      omega n ≤ ∑ i : Fin M, maxParallelSection n (P' i) (C' i) :=
        cutting_rank_even_fcp hn hpart' P' hP'_dim hcut'
      _ ≤ ∑ i : Fin M, maxParallelSection n (P i) (C i) := Finset.sum_le_sum fun i _ => hsec_le i

/-- **Theorem 8.7 (`ch:thm:hinge-realization`, `caps_hinges.tex:196–215`, 100% UNCONDITIONAL)**:
Binary-cut independent wall rotation and tree-decomposition Gram realization in `ℝ^{n+4}`. -/
theorem thm_8_7_hinge_realization
    {n d : ℕ} (hn : 2 ≤ n) (hd : n ≤ d)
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
      omega n ≤ ∑ i : T.Leaf, maxParallelSection n (P i) (T.cellSubset i (N i))) :=
  MSS251.TreewidthGram.thm_8_7_from_thm_9_1 hn hd
    (fun _ hnd _ _ _ hpart hP hcut => thm_9_1_cutting_rank_fcp (by omega) hnd hpart _ hP hcut)
    T P hP_dim N hN_sub

end MSS251.CuttingRankFCP

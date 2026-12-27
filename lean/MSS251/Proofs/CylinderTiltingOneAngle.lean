-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Proofs.CylinderTilting
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# MSS251.Proofs.CylinderTiltingOneAngle

Part 2 of **Cylinder Tilting** (`graph_capacity.tex:89–108`):
- Unified polar-cutoff differentiation (`hasDerivAt_polar_cutoff`)
- 1-angle tilted slice volume (`tiltSlice`, `tiltVol`, `tiltMax`) and its continuity
- Interior-maximum derivative positivity (`deriv_theta_nonneg_at_max`) via `prekopa_sphere_second_moment`
- 1-angle monotonicity `cylinder_tilt_one_angle` on `[0, π/2]` (both `n = 1` and `n ≥ 2`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.InverseProfiles MSS251.CylinderTilting

namespace MSS251.CylinderTilting

/-! ### Part 2: Unified Polar-Cutoff Derivative & One-Angle Cylinder Tilting -/

/-- Unified derivative of the polar integral `t ↦ ∫ ω, ∫ r in Ioc 0 (ρ t ω), 1_{r•ω ∈ C'} r^{n-1}`
for a uniformly Lipschitz family of radial cutoffs `ρ t ω` with `ρ 0 ω = R₀`. -/
lemma hasDerivAt_polar_cutoff {n : ℕ} (hn : 2 ≤ n)
    {C' : Set (Euc n)} (hC' : IsPolyhedron C') (hne : C'.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ρ : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ)
    (ρ' : Metric.sphere (0 : Euc n) 1 → ℝ)
    (hρ0 : ∀ ω, ρ 0 ω = R₀)
    (hρ_deriv : ∀ ω, HasDerivAt (fun t => ρ t ω) (ρ' ω) 0)
    (hρ_lip : ∃ δ > 0, ∃ L > 0, ∀ t, |t| < δ → ∀ ω,
      R₀ / 2 ≤ ρ t ω ∧ ρ t ω ≤ 2 * R₀ ∧ |ρ t ω - R₀| ≤ L * |t|)
    (hρ_meas : ∀ t, Measurable (ρ t)) :
    let SD : Set (Metric.sphere (0 : Euc n) 1) := {ω | R₀ • (ω : Euc n) ∈ interior C'}
    HasDerivAt
      (fun t => ∫ ω : Metric.sphere (0 : Euc n) 1,
        (∫ r in Ioc (0 : ℝ) (ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
        ∂((volume : Measure (Euc n)).toSphere))
      (R₀ ^ (n - 1) * ∫ ω in SD, ρ' ω ∂((volume : Measure (Euc n)).toSphere)) 0 := by
  intro SD
  have hC'_closed : IsClosed C' := hC'.isClosed
  rcases hρ_lip with ⟨δ, hδ_pos, L, hL_pos, hlip⟩
  let I : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ := fun t ω =>
    ∫ r in Ioc (0 : ℝ) (ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))
  let F : ℝ → ℝ := fun t => ∫ ω : Metric.sphere (0 : Euc n) 1, I t ω ∂((volume : Measure (Euc n)).toSphere)
  have hI_meas : ∀ t, |t| < δ → AEStronglyMeasurable (I t) ((volume : Measure (Euc n)).toSphere) := by
    intro t ht
    have hjoint : Measurable (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
        (if 0 < p.2 ∧ p.2 ≤ ρ t p.1 then (1 : ℝ) else 0) *
          C'.indicator (fun _ => p.2 ^ (n - 1)) (p.2 • (p.1 : Euc n))) := by
      have h1 : Measurable (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
          if 0 < p.2 ∧ p.2 ≤ ρ t p.1 then (1 : ℝ) else 0) :=
        Measurable.ite
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd ((hρ_meas t).comp measurable_fst)))
          measurable_const measurable_const
      have hmap : Continuous (fun p : Metric.sphere (0 : Euc n) 1 × ℝ => p.2 • (p.1 : Euc n)) :=
        continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
      have heq : (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
          C'.indicator (fun _ => p.2 ^ (n - 1)) (p.2 • (p.1 : Euc n))) =
          ((fun p : Metric.sphere (0 : Euc n) 1 × ℝ => p.2 • (p.1 : Euc n)) ⁻¹' C').indicator
            (fun p => p.2 ^ (n - 1)) := by
        ext p; by_cases hp : p.2 • (p.1 : Euc n) ∈ C' <;> simp [hp]
      have h2 : Measurable (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
          C'.indicator (fun _ => p.2 ^ (n - 1)) (p.2 • (p.1 : Euc n))) := by
        rw [heq]
        exact (continuous_snd.pow (n - 1)).measurable.indicator
          (hC'_closed.measurableSet.preimage hmap.measurable)
      exact h1.mul h2
    have hI_eq : I t = fun ω => ∫ r : ℝ,
        (if 0 < r ∧ r ≤ ρ t ω then (1 : ℝ) else 0) *
          C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)) := by
      ext ω
      dsimp only [I]
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr : 0 < r ∧ r ≤ ρ t ω <;> simp [hr, mem_Ioc]
    rw [hI_eq]
    exact hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hI_int : ∀ t, |t| < δ → Integrable (I t) ((volume : Measure (Euc n)).toSphere) := by
    intro t ht
    refine Integrable.mono' (integrable_const ((2 * R₀) * (2 * R₀) ^ (n - 1))) (hI_meas t ht) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have hρ_lo : R₀ / 2 ≤ ρ t ω := (hlip t ht ω).1
    have hρ_hi : ρ t ω ≤ 2 * R₀ := (hlip t ht ω).2.1
    dsimp only [I]
    have hnn : ∀ r ∈ Ioc (0 : ℝ) (ρ t ω),
        0 ≤ C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)) ∧
        C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)) ≤ (2 * R₀) ^ (n - 1) := by
      intro r hr
      by_cases hmem : r • (ω : Euc n) ∈ C'
      · rw [indicator_of_mem hmem]
        exact ⟨pow_nonneg (le_of_lt hr.1) _, pow_le_pow_left₀ (le_of_lt hr.1) (le_trans hr.2 hρ_hi) _⟩
      · rw [indicator_of_notMem hmem]; exact ⟨le_rfl, by positivity⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun r hr => (hnn r hr).1)]
    have hint_r : IntegrableOn (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
        (Ioc 0 (ρ t ω)) volume := by
      have hmap : Continuous (fun r : ℝ => r • (ω : Euc n)) := continuous_id.smul continuous_const
      have heq : (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))) =
          ((fun r : ℝ => r • (ω : Euc n)) ⁻¹' C').indicator (fun r => r ^ (n - 1)) := by
        ext r; by_cases hr : r • (ω : Euc n) ∈ C' <;> simp [hr]
      have hm : Measurable (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))) := by
        rw [heq]; exact (continuous_pow (n - 1)).measurable.indicator
          (hC'_closed.measurableSet.preimage hmap.measurable)
      refine Integrable.mono'
        (integrableOn_const (C := (2 * R₀) ^ (n - 1)) (hs := by simp [Real.volume_Ioc]))
        hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn r hr).1]
      exact (hnn r hr).2
    calc
      ∫ r in Ioc (0 : ℝ) (ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))
        ≤ ∫ _ in Ioc (0 : ℝ) (ρ t ω), ((2 * R₀) ^ (n - 1)) :=
          setIntegral_mono_on hint_r (integrableOn_const (hs := by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun r hr => (hnn r hr).2
      _ = ρ t ω * (2 * R₀) ^ (n - 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ (2 * R₀) * (2 * R₀) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hρ_hi (by positivity)
  have hI_diff : ∀ t, |t| < δ → ∀ ω,
      I t ω - I 0 ω =
        ∫ r in R₀..(ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)) := by
    intro t ht ω
    have hρ_lo : R₀ / 2 ≤ ρ t ω := (hlip t ht ω).1
    have hρ_hi : ρ t ω ≤ 2 * R₀ := (hlip t ht ω).2.1
    dsimp only [I]
    rw [hρ0 ω]
    have hint_any : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * R₀ →
        IntervalIntegrable (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))) volume a b := by
      intro a b ha hab hb
      have hmap : Continuous (fun r : ℝ => r • (ω : Euc n)) := continuous_id.smul continuous_const
      have heq : (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))) =
          ((fun r : ℝ => r • (ω : Euc n)) ⁻¹' C').indicator (fun r => r ^ (n - 1)) := by
        ext r; by_cases hr : r • (ω : Euc n) ∈ C' <;> simp [hr]
      have hm : Measurable (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))) := by
        rw [heq]; exact (continuous_pow (n - 1)).measurable.indicator
          (hC'_closed.measurableSet.preimage hmap.measurable)
      have hint : IntegrableOn (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
          (Ioc a b) volume := by
        refine Integrable.mono'
          (integrableOn_const (C := (2 * R₀) ^ (n - 1)) (hs := by simp [Real.volume_Ioc]))
          hm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr => ?_)
        by_cases hmem : r • (ω : Euc n) ∈ C'
        · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hr.1]) _)]
          exact pow_le_pow_left₀ (by linarith [hr.1]) (le_trans hr.2 hb) _
        · rw [indicator_of_notMem hmem, norm_zero]; positivity
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ ρ t ω),
      ← intervalIntegral.integral_of_le (le_of_lt hR₀)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := R₀) (c := ρ t ω)
      (f := fun r => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
      (hint_any 0 R₀ le_rfl (le_of_lt hR₀) (by linarith))
      (by
        rcases le_total R₀ (ρ t ω) with hle | hle
        · exact hint_any R₀ (ρ t ω) (le_of_lt hR₀) hle hρ_hi
        · exact (hint_any (ρ t ω) R₀ (by linarith) hle (by linarith)).symm)
    linarith
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hrew : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      t⁻¹ • (F (0 + t) - F 0) =
      ∫ ω : Metric.sphere (0 : Euc n) 1, (I t ω - I 0 ω) / t
        ∂((volume : Measure (Euc n)).toSphere) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with t ht
    have htd : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    dsimp only [F]
    rw [zero_add, smul_eq_mul, ← integral_sub (hI_int t htd) (hI_int 0 (by simpa using hδ_pos)),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    ring
  rw [Filter.tendsto_congr' hrew]
  let M_lip : ℝ := (2 * R₀) ^ (n - 1) * L
  have hmeas_q : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      AEStronglyMeasurable (fun ω => (I t ω - I 0 ω) / t) ((volume : Measure (Euc n)).toSphere) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with t ht
    have htd : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hmul : AEStronglyMeasurable (fun ω => (I t ω - I 0 ω) * t⁻¹)
        ((volume : Measure (Euc n)).toSphere) :=
      ((hI_meas t htd).sub (hI_meas 0 (by simpa using hδ_pos))).mul_const t⁻¹
    simpa only [div_eq_mul_inv] using hmul
  have hdom_q : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      ∀ᵐ ω ∂((volume : Measure (Euc n)).toSphere), ‖(I t ω - I 0 ω) / t‖ ≤ M_lip := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with t ht0 ht
    have htd : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [hI_diff t htd ω, norm_div, Real.norm_eq_abs]
    have hρ_lo : R₀ / 2 ≤ ρ t ω := (hlip t htd ω).1
    have hρ_hi : ρ t ω ≤ 2 * R₀ := (hlip t htd ω).2.1
    have hρ_dist : |ρ t ω - R₀| ≤ L * |t| := (hlip t htd ω).2.2
    have hint_bd : ‖∫ r in R₀..(ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))‖ ≤
        (2 * R₀) ^ (n - 1) * |ρ t ω - R₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      have hr_lo : R₀ / 2 ≤ r := by
        rcases le_total R₀ (ρ t ω) with hle | hle
        · rw [uIoc_of_le hle] at hr; linarith [hr.1]
        · rw [uIoc_of_ge hle] at hr; linarith [hr.1]
      have hr_hi : r ≤ 2 * R₀ := by
        rcases le_total R₀ (ρ t ω) with hle | hle
        · rw [uIoc_of_le hle] at hr; linarith [hr.2]
        · rw [uIoc_of_ge hle] at hr; linarith [hr.2]
      by_cases hmem : r • (ω : Euc n) ∈ C'
      · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_pow_left₀ (by linarith) hr_hi _
      · rw [indicator_of_notMem hmem, norm_zero]; positivity
    have hle1 : ‖∫ r in R₀..(ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n))‖ ≤
        M_lip * |t| := by
      calc
        _ ≤ (2 * R₀) ^ (n - 1) * |ρ t ω - R₀| := hint_bd
        _ ≤ (2 * R₀) ^ (n - 1) * (L * |t|) := mul_le_mul_of_nonneg_left hρ_dist (by positivity)
        _ = M_lip * |t| := by dsimp only [M_lip]; ring
    exact (div_le_iff₀ (abs_pos.mpr ht0)).mpr hle1
  let limQ : Metric.sphere (0 : Euc n) 1 → ℝ := SD.indicator (fun ω => R₀ ^ (n - 1) * ρ' ω)
  have hlim_q : ∀ᵐ ω ∂((volume : Measure (Euc n)).toSphere),
      Filter.Tendsto (fun t => (I t ω - I 0 ω) / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (limQ ω)) := by
    have hfr0 := toSphere_frontier_polyhedron_eq_zero hn hC' hne hR₀
    have hae : ∀ᵐ (ω : Metric.sphere (0 : Euc n) 1) ∂((volume : Measure (Euc n)).toSphere),
        R₀ • (ω : Euc n) ∉ frontier C' := by
      rw [ae_iff]
      have hset : {ω : Metric.sphere (0 : Euc n) 1 | ¬ R₀ • (ω : Euc n) ∉ frontier C'} =
          {ω : Metric.sphere (0 : Euc n) 1 | R₀ • (ω : Euc n) ∈ frontier C'} := by
        ext ω; simp
      rw [hset]
      exact hfr0
    filter_upwards [hae] with ω hnotfr
    have hω_norm : ‖(ω : Euc n)‖ = 1 := by simp
    by_cases hmem_int : R₀ • (ω : Euc n) ∈ interior C'
    · have hωSD : ω ∈ SD := hmem_int
      rw [show limQ ω = R₀ ^ (n - 1) * ρ' ω by simp [limQ, hωSD]]
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem_int)
      let δ₁ : ℝ := min δ (ε / (2 * L))
      have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (by positivity)
      have hev_eq : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
          (I t ω - I 0 ω) / t = (∫ r in R₀..(ρ t ω), r ^ (n - 1)) / t := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos)] with t ht
        have ht_lt : |t| < δ₁ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have htd : |t| < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
        rw [hI_diff t htd ω]
        congr 1
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hdist : dist (r • (ω : Euc n)) (R₀ • (ω : Euc n)) < ε := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, hω_norm, mul_one, Real.norm_eq_abs]
          have hr_bound : |r - R₀| ≤ |ρ t ω - R₀| := by
            rcases le_total R₀ (ρ t ω) with hle | hle
            · rw [uIcc_of_le hle] at hr
              rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hr.2]
            · rw [uIcc_of_ge hle] at hr
              rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hr.1]
          have h1 : |ρ t ω - R₀| ≤ L * |t| := (hlip t htd ω).2.2
          have h2 : |t| < ε / (2 * L) := lt_of_lt_of_le ht_lt (min_le_right _ _)
          have h3 : L * (ε / (2 * L)) = ε / 2 := by field_simp [ne_of_gt hL_pos]
          nlinarith
        have hmemC : r • (ω : Euc n) ∈ C' := hε_ball hdist
        rw [indicator_of_mem hmemC]
      rw [Filter.tendsto_congr' hev_eq]
      have hftc : HasDerivAt (fun u : ℝ => ∫ r in R₀..u, r ^ (n - 1)) (R₀ ^ (n - 1)) (ρ 0 ω) := by
        rw [hρ0 ω]
        exact intervalIntegral.integral_hasDerivAt_right
          ((continuous_pow (n - 1)).intervalIntegrable R₀ R₀)
          ((continuous_pow (n - 1)).stronglyMeasurableAtFilter volume (nhds R₀))
          (continuous_pow (n - 1)).continuousAt
      have hcomp := hftc.comp (0 : ℝ) (hρ_deriv ω)
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
      refine hslope.congr' (Filter.Eventually.of_forall fun t => ?_)
      simp only [zero_add, Function.comp_apply, hρ0 ω, intervalIntegral.integral_same, sub_zero,
        smul_eq_mul]
      ring
    · have hωSD : ω ∉ SD := hmem_int
      rw [show limQ ω = 0 by simp [limQ, hωSD]]
      have hnotC : R₀ • (ω : Euc n) ∉ C' := by
        intro hmemC
        exact hnotfr ⟨hC'_closed.closure_eq.symm ▸ hmemC, hmem_int⟩
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.mem_nhds_iff.mp (hC'_closed.isOpen_compl.mem_nhds hnotC)
      let δ₁ : ℝ := min δ (ε / (2 * L))
      have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (by positivity)
      have hev0 : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, (I t ω - I 0 ω) / t = 0 := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos)] with t ht
        have ht_lt : |t| < δ₁ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have htd : |t| < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
        rw [hI_diff t htd ω]
        have hzero : ∫ r in R₀..(ρ t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)) = 0 := by
          have hcongr : EqOn (fun r : ℝ => C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
              (fun _ => 0) (uIcc R₀ (ρ t ω)) := by
            intro r hr
            have hdist : dist (r • (ω : Euc n)) (R₀ • (ω : Euc n)) < ε := by
              rw [dist_eq_norm, ← sub_smul, norm_smul, hω_norm, mul_one, Real.norm_eq_abs]
              have hr_bound : |r - R₀| ≤ |ρ t ω - R₀| := by
                rcases le_total R₀ (ρ t ω) with hle | hle
                · rw [uIcc_of_le hle] at hr
                  rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hle)]
                  linarith [hr.2]
                · rw [uIcc_of_ge hle] at hr
                  rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hle)]
                  linarith [hr.1]
              have h1 : |ρ t ω - R₀| ≤ L * |t| := (hlip t htd ω).2.2
              have h2 : |t| < ε / (2 * L) := lt_of_lt_of_le ht_lt (min_le_right _ _)
              have h3 : L * (ε / (2 * L)) = ε / 2 := by field_simp [ne_of_gt hL_pos]
              nlinarith
            have hnotmem : r • (ω : Euc n) ∉ C' := hε_ball hdist
            dsimp only
            rw [indicator_of_notMem hnotmem]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        rw [hzero, zero_div]
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M_lip) hmeas_q hdom_q (integrable_const M_lip) hlim_q
  have hSD_meas : MeasurableSet SD := by
    have hcont : Continuous (fun ω : Metric.sphere (0 : Euc n) 1 => R₀ • (ω : Euc n)) :=
      continuous_subtype_val.const_smul R₀
    exact (isOpen_interior.preimage hcont).measurableSet
  have hlim_int : ∫ ω, limQ ω ∂((volume : Measure (Euc n)).toSphere) =
      R₀ ^ (n - 1) * ∫ ω in SD, ρ' ω ∂((volume : Measure (Euc n)).toSphere) := by
    dsimp only [limQ]
    rw [integral_indicator hSD_meas, integral_const_mul]
  rwa [hlim_int] at htend

/-- Scaling coordinate `i₀` by `α > 0` and translating it by `β` scales `volume` of preimages
by `α⁻¹`. -/
private lemma volume_coord_affine_preimage {n : ℕ} (i₀ : Fin n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (S : Set (Euc n)) :
    volume ((fun u : Euc n =>
      WithLp.toLp 2 fun j : Fin n => if j = i₀ then α * u i₀ + β else u j) ⁻¹' S) =
    ENNReal.ofReal α⁻¹ * volume S := by
  let L : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun u => WithLp.toLp 2 fun j : Fin n => if j = i₀ then α * u i₀ else u j
      invFun := fun v => WithLp.toLp 2 fun j : Fin n => if j = i₀ then α⁻¹ * v i₀ else v j
      map_add' := fun x y => by
        ext j
        change (if j = i₀ then α * (x i₀ + y i₀) else x j + y j) =
          (if j = i₀ then α * x i₀ else x j) + (if j = i₀ then α * y i₀ else y j)
        split_ifs <;> ring
      map_smul' := fun r x => by
        ext j
        change (if j = i₀ then α * (r * x i₀) else r * x j) =
          r * (if j = i₀ then α * x i₀ else x j)
        split_ifs <;> ring
      left_inv := fun u => by
        ext j
        change (if j = i₀ then α⁻¹ * (if i₀ = i₀ then α * u i₀ else u i₀)
          else if j = i₀ then α * u i₀ else u j) = u j
        simp only [↓reduceIte]
        split_ifs with h
        · subst h; rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα), one_mul]
        · rfl
      right_inv := fun v => by
        ext j
        change (if j = i₀ then α * (if i₀ = i₀ then α⁻¹ * v i₀ else v i₀)
          else if j = i₀ then α⁻¹ * v i₀ else v j) = v j
        simp only [↓reduceIte]
        split_ifs with h
        · subst h; rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα), one_mul]
        · rfl }
  let w : Euc n := WithLp.toLp 2 fun j : Fin n => if j = i₀ then β else 0
  have hdecomp : (fun u : Euc n =>
      WithLp.toLp 2 fun j : Fin n => if j = i₀ then α * u i₀ + β else u j) ⁻¹' S =
      L ⁻¹' ((fun y => y + w) ⁻¹' S) := by
    ext u
    simp only [mem_preimage]
    have heq : (WithLp.toLp 2 fun j : Fin n => if j = i₀ then α * u i₀ + β else u j) = L u + w := by
      ext j; change (if j = i₀ then α * u i₀ + β else u j) =
        (if j = i₀ then α * u i₀ else u j) + (if j = i₀ then β else 0)
      split_ifs <;> ring
    rw [heq]
  rw [hdecomp, Measure.addHaar_preimage_linearEquiv volume L]
  have hdet_symm : LinearMap.det (L.symm : Euc n →ₗ[ℝ] Euc n) = α⁻¹ := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (L.symm : Euc n →ₗ[ℝ] Euc n) =
        Matrix.diagonal (fun j : Fin n => if j = i₀ then α⁻¹ else 1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hrepr : ∀ v : Euc n, (b.toBasis.repr v) i = v i := fun v => by
        simp [b, EuclideanSpace.basisFun_repr]
      rw [hrepr]
      change (if i = i₀ then α⁻¹ * (b j) i₀ else (b j) i) = (if i = j then (if i = i₀ then α⁻¹ else 1) else 0)
      have hbj : ∀ k : Fin n, (b j) k = if k = j then 1 else 0 := fun k => by
        simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
      rw [hbj i₀, hbj i]
      by_cases hi : i = i₀ <;> by_cases hij : i = j <;> simp_all
    rw [hmat, Matrix.det_diagonal]
    rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => α⁻¹)]
    simp
  rw [hdet_symm, abs_of_pos (inv_pos.mpr hα)]
  congr 1
  exact measure_preimage_add_right volume w S

/-- The 1-angle tilted slice of a polyhedron `K ⊆ Euc n` along coordinate `i₀ = 0`. -/
def tiltSlice {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (θ b : ℝ) : Set (Euc n) :=
  let i₀ : Fin n := ⟨0, by omega⟩
  {u : Euc n | ‖u‖ ^ 2 + b ^ 2 ≤ 1 ∧
    (WithLp.toLp 2 fun j : Fin n =>
      if j = i₀ then Real.cos θ * u i₀ - Real.sin θ * b else u j) ∈ K}

/-- Volume of the 1-angle tilted slice. -/
noncomputable def tiltVol {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (θ b : ℝ) : ℝ :=
  (volume (tiltSlice hn K θ b)).toReal

/-- Maximal 1-angle tilted slice volume over `b ∈ [-1, 1]`. -/
noncomputable def tiltMax {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (θ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ b ∈ Icc (-1 : ℝ) 1, v = tiltVol hn K θ b}

lemma tiltVol_le_omega {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (θ b : ℝ) :
    tiltVol hn K θ b ≤ omega n := by
  have hsub : tiltSlice hn K θ b ⊆ Metric.closedBall (0 : Euc n) 1 := by
    intro u hu
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [hu.1, sq_nonneg b]
    nlinarith [norm_nonneg u]
  have hle : volume (tiltSlice hn K θ b) ≤ ENNReal.ofReal (omega n) := by
    calc
      volume (tiltSlice hn K θ b) ≤ volume (Metric.closedBall (0 : Euc n) 1) := measure_mono hsub
      _ = ENNReal.ofReal (omega n) := by rw [volume_closedBall_euc n zero_le_one, one_pow, mul_one]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto

lemma bddAbove_tiltMax {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (θ : ℝ) :
    BddAbove {v : ℝ | ∃ b ∈ Icc (-1 : ℝ) 1, v = tiltVol hn K θ b} :=
  ⟨omega n, by rintro _ ⟨b, _, rfl⟩; exact tiltVol_le_omega hn K θ b⟩

private lemma tiltVol_zero_le_zero {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) (b : ℝ) :
    tiltVol hn K 0 b ≤ (volume (K ∩ Metric.closedBall (0 : Euc n) 1)).toReal := by
  have hsub : tiltSlice hn K 0 b ⊆ K ∩ Metric.closedBall (0 : Euc n) 1 := by
    intro u ⟨hu1, huK⟩
    have heq : (WithLp.toLp 2 fun j : Fin n =>
        if j = ⟨0, by omega⟩ then Real.cos 0 * u ⟨0, by omega⟩ - Real.sin 0 * b else u j) = u := by
      ext j
      change (if j = ⟨0, by omega⟩ then Real.cos 0 * u ⟨0, by omega⟩ - Real.sin 0 * b else u j) = u j
      by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj]
    rw [heq] at huK
    have hle1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    exact ⟨huK, by simp only [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg u]⟩
  exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
    (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)) (measure_mono hsub)

lemma tiltMax_zero_eq {n : ℕ} (hn : 1 ≤ n) (K : Set (Euc n)) :
    tiltMax hn K 0 = (volume (K ∩ Metric.closedBall (0 : Euc n) 1)).toReal := by
  apply le_antisymm
  · refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨b, _, rfl⟩
    exact tiltVol_zero_le_zero hn K b
  · have h0 : tiltSlice hn K 0 0 = K ∩ Metric.closedBall (0 : Euc n) 1 := by
      ext u
      have heq : (WithLp.toLp 2 fun j : Fin n =>
          if j = ⟨0, by omega⟩ then Real.cos 0 * u ⟨0, by omega⟩ - Real.sin 0 * 0 else u j) = u := by
        ext j
        change (if j = ⟨0, by omega⟩ then Real.cos 0 * u ⟨0, by omega⟩ - Real.sin 0 * 0 else u j) = u j
        by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj]
      simp only [tiltSlice, mem_setOf_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
        zero_pow two_ne_zero, add_zero]
      rw [heq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by nlinarith [norm_nonneg u]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith [norm_nonneg u], h1⟩
    have hmem : (volume (K ∩ Metric.closedBall (0 : Euc n) 1)).toReal ∈
        {v : ℝ | ∃ b ∈ Icc (-1 : ℝ) 1, v = tiltVol hn K 0 b} :=
      ⟨0, by norm_num, by simp [tiltVol, h0]⟩
    exact le_csSup (bddAbove_tiltMax hn K 0) hmem

private lemma tiltVol_continuousOn {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Euc n)} (hK : IsPolyhedron K) :
    ContinuousOn (fun p : ℝ × ℝ => tiltVol (by omega) K p.1 p.2)
      (Ico (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  have : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  let i₀ : Fin n := ⟨0, by omega⟩
  have hK_closed : IsClosed K := hK.isClosed
  let q : ℝ → ℝ → Euc n → ℝ := fun θ b x =>
    ((x i₀ + Real.sin θ * b) / Real.cos θ) ^ 2 + (‖x‖ ^ 2 - (x i₀) ^ 2) + b ^ 2
  have hq_cont_x : ∀ θ b : ℝ, Continuous (fun x : Euc n => q θ b x) := fun θ b => by
    have hcoord : Continuous (fun x : Euc n => x i₀) :=
      (continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)
    dsimp only [q]
    exact ((((hcoord.add continuous_const).div_const _).pow 2).add
      ((continuous_norm.pow 2).sub (hcoord.pow 2))).add continuous_const
  have hq_ge : ∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), ∀ b : ℝ, ∀ x : Euc n, ‖x‖ ^ 2 ≤ q θ b x := by
    intro θ hθ b x
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hid : q θ b x = ‖x‖ ^ 2 + (Real.tan θ * x i₀ + b / Real.cos θ) ^ 2 := by
      dsimp only [q]
      rw [Real.tan_eq_sin_div_cos]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      field_simp [ne_of_gt hc]
      nlinarith [hsc]
    rw [hid]; linarith [sq_nonneg (Real.tan θ * x i₀ + b / Real.cos θ)]
  have hvol_eq : ∀ θ ∈ Ico (0 : ℝ) (Real.pi / 2), ∀ b : ℝ,
      tiltVol (by omega) K θ b =
        (Real.cos θ)⁻¹ * ∫ x in Metric.closedBall (0 : Euc n) 1,
          (if x ∈ K ∧ q θ b x ≤ 1 then (1 : ℝ) else 0) := by
    intro θ hθ b
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    let S : Set (Euc n) := {x : Euc n | x ∈ K ∧ q θ b x ≤ 1}
    have hpre : tiltSlice (by omega) K θ b =
        (fun u : Euc n =>
          WithLp.toLp 2 fun j : Fin n => if j = i₀ then Real.cos θ * u i₀ - Real.sin θ * b else u j) ⁻¹' S := by
      ext u
      simp only [tiltSlice, S, mem_preimage, mem_setOf_eq]
      let x : Euc n := WithLp.toLp 2 fun j : Fin n => if j = i₀ then Real.cos θ * u i₀ - Real.sin θ * b else u j
      have hx0 : x i₀ = Real.cos θ * u i₀ - Real.sin θ * b := by simp [x]
      have hnorm_diff : ‖x‖ ^ 2 - (x i₀) ^ 2 = ‖u‖ ^ 2 - (u i₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : ∑ j : Fin n, ‖x j‖ ^ 2 = ‖x i₀‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ‖x j‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => ‖x j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have h2 : ∑ j : Fin n, ‖u j‖ ^ 2 = ‖u i₀‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ‖u j‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => ‖u j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, ‖x j‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ‖u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [x, hne]
        rw [h1, h2, hsum_eq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        ring
      have hqx : q θ b x = ‖u‖ ^ 2 + b ^ 2 := by
        dsimp only [q]
        rw [hnorm_diff, hx0]
        have h1 : (Real.cos θ * u i₀ - Real.sin θ * b + Real.sin θ * b) / Real.cos θ = u i₀ := by
          field_simp [ne_of_gt hc]; ring
        rw [h1]; ring
      change (‖u‖ ^ 2 + b ^ 2 ≤ 1 ∧ x ∈ K) ↔ (x ∈ K ∧ q θ b x ≤ 1)
      rw [hqx, and_comm]
    have hvol := volume_coord_affine_preimage i₀ hc (-(Real.sin θ * b)) S
    have hpre' : tiltSlice (by omega) K θ b =
        (fun u : Euc n =>
          WithLp.toLp 2 fun j : Fin n => if j = i₀ then Real.cos θ * u i₀ + -(Real.sin θ * b) else u j) ⁻¹' S := by
      simpa [sub_eq_add_neg] using hpre
    dsimp only [tiltVol]
    rw [hpre', hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hc))]
    congr 1
    have hS_sub : S ⊆ Metric.closedBall (0 : Euc n) 1 := by
      intro x hx
      have h1 := le_trans (hq_ge θ hθ b x) hx.2
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    have hS_meas : MeasurableSet S :=
      hK_closed.measurableSet.inter (isClosed_le (hq_cont_x θ b) continuous_const).measurableSet
    have hint_eq : ∫ x in Metric.closedBall (0 : Euc n) 1, (if x ∈ K ∧ q θ b x ≤ 1 then (1 : ℝ) else 0) =
        (volume S).toReal := by
      have hcongr : ∫ x in Metric.closedBall (0 : Euc n) 1, (if x ∈ K ∧ q θ b x ≤ 1 then (1 : ℝ) else 0) =
          ∫ x in Metric.closedBall (0 : Euc n) 1, S.indicator (fun _ => (1 : ℝ)) x :=
        setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ => by
          by_cases hx : x ∈ K ∧ q θ b x ≤ 1
          · rw [if_pos hx, indicator_of_mem (s := S) hx]
          · rw [if_neg hx, indicator_of_notMem (s := S) hx]
      rw [hcongr, setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
    rw [hint_eq]
  intro p hp
  have hc : 0 < Real.cos p.1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1.1, Real.pi_pos], hp.1.2⟩
  have hev : ∀ᶠ q' in nhdsWithin p (Ico (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-1 : ℝ) 1),
      tiltVol (by omega) K q'.1 q'.2 =
      (Real.cos q'.1)⁻¹ * ∫ x in Metric.closedBall (0 : Euc n) 1,
        (if x ∈ K ∧ q q'.1 q'.2 x ≤ 1 then (1 : ℝ) else 0) := by
    filter_upwards [self_mem_nhdsWithin] with q' hq'
    exact hvol_eq q'.1 hq'.1 q'.2
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (hvol_eq p.1 hp.1 p.2)
  refine ContinuousWithinAt.mul
    ((Real.continuous_cos.comp continuous_fst).continuousAt.inv₀ (ne_of_gt hc)).continuousWithinAt ?_
  have hlevel0 : volume {x : Euc n | q p.1 p.2 x = 1} = 0 := by
    have hpre_eq : {u : Euc n | ‖u‖ ^ 2 + p.2 ^ 2 = 1} =
        (fun u : Euc n =>
          WithLp.toLp 2 fun j : Fin n => if j = i₀ then Real.cos p.1 * u i₀ + -(Real.sin p.1 * p.2) else u j) ⁻¹'
          {x : Euc n | q p.1 p.2 x = 1} := by
      ext u
      simp only [mem_preimage, mem_setOf_eq]
      let x : Euc n := WithLp.toLp 2 fun j : Fin n =>
        if j = i₀ then Real.cos p.1 * u i₀ + -(Real.sin p.1 * p.2) else u j
      have hx0 : x i₀ = Real.cos p.1 * u i₀ - Real.sin p.1 * p.2 := by simp [x, sub_eq_add_neg]
      have hnorm_diff : ‖x‖ ^ 2 - (x i₀) ^ 2 = ‖u‖ ^ 2 - (u i₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 : ∑ j : Fin n, ‖x j‖ ^ 2 = ‖x i₀‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ‖x j‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => ‖x j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have h2 : ∑ j : Fin n, ‖u j‖ ^ 2 = ‖u i₀‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ‖u j‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => ‖u j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, ‖x j‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ‖u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1; simp [x, hne]
        rw [h1, h2, hsum_eq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]; ring
      have hqx : q p.1 p.2 x = ‖u‖ ^ 2 + p.2 ^ 2 := by
        dsimp only [q]; rw [hnorm_diff, hx0]
        have h1 : (Real.cos p.1 * u i₀ - Real.sin p.1 * p.2 + Real.sin p.1 * p.2) / Real.cos p.1 = u i₀ := by
          field_simp [ne_of_gt hc]; ring
        rw [h1]; ring
      change ‖u‖ ^ 2 + p.2 ^ 2 = 1 ↔ q p.1 p.2 x = 1
      rw [hqx]
    have hvol := volume_coord_affine_preimage i₀ hc (-(Real.sin p.1 * p.2)) {x : Euc n | q p.1 p.2 x = 1}
    rw [← hpre_eq] at hvol
    have hlhs0 : volume {u : Euc n | ‖u‖ ^ 2 + p.2 ^ 2 = 1} = 0 := by
      by_cases hb1 : p.2 ^ 2 < 1
      · have heq : {u : Euc n | ‖u‖ ^ 2 + p.2 ^ 2 = 1} =
            Metric.sphere (0 : Euc n) (Real.sqrt (1 - p.2 ^ 2)) := by
          ext u
          simp only [mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
          constructor
          · intro h; rw [← Real.sqrt_sq (norm_nonneg u)]; congr 1; linarith
          · intro h; rw [h, Real.sq_sqrt (by linarith)]; ring
        rw [heq]; exact Measure.addHaar_sphere volume 0 _
      · have hsub : {u : Euc n | ‖u‖ ^ 2 + p.2 ^ 2 = 1} ⊆ ({(0 : Euc n)} : Set (Euc n)) := by
          intro u hu
          change ‖u‖ ^ 2 + p.2 ^ 2 = 1 at hu
          have h0 : ‖u‖ = 0 := by nlinarith [hu, norm_nonneg u, sq_nonneg ‖u‖]
          exact norm_eq_zero.mp h0
        exact measure_mono_null hsub (measure_singleton 0)
    rw [hlhs0] at hvol
    exact (mul_eq_zero.mp hvol.symm).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (hs := ne_of_lt (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)) ?_
  · refine Filter.Eventually.of_forall fun q' => ?_
    exact (Measurable.ite
      (hK_closed.measurableSet.inter (isClosed_le (hq_cont_x q'.1 q'.2) continuous_const).measurableSet)
      measurable_const measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q' => Filter.Eventually.of_forall fun x => ?_
    by_cases h : x ∈ K ∧ q q'.1 q'.2 x ≤ 1
    · rw [if_pos h, Real.norm_eq_abs, abs_one]
    · rw [if_neg h, norm_zero]; exact zero_le_one
  · have hae : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Euc n) 1)), q p.1 p.2 x ≠ 1 := by
      rw [ae_iff]; push Not
      exact le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq hlevel0)) zero_le
    filter_upwards [hae] with x hxne
    have hq_cont : ContinuousAt (fun r : ℝ × ℝ => q r.1 r.2 x) p := by
      dsimp only [q]
      refine ContinuousAt.add (ContinuousAt.add ?_ continuousAt_const) (by fun_prop)
      refine ContinuousAt.pow ?_ 2
      exact ContinuousAt.div (by fun_prop) (Real.continuous_cos.comp continuous_fst).continuousAt (ne_of_gt hc)
    by_cases hxK : x ∈ K
    · rcases lt_or_gt_of_ne hxne with hlt | hgt
      · have hev1 : ∀ᶠ r in nhdsWithin p (Ico (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-1 : ℝ) 1),
            (if x ∈ K ∧ q r.1 r.2 x ≤ 1 then (1 : ℝ) else 0) = 1 := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hq_cont.eventually (Iio_mem_nhds hlt))] with r hr
          rw [if_pos ⟨hxK, le_of_lt hr⟩]
        rw [if_pos ⟨hxK, le_of_lt hlt⟩]
        exact tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm)
      · have hev0 : ∀ᶠ r in nhdsWithin p (Ico (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-1 : ℝ) 1),
            (if x ∈ K ∧ q r.1 r.2 x ≤ 1 then (1 : ℝ) else 0) = 0 := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hq_cont.eventually (Ioi_mem_nhds hgt))] with r hr
          rw [if_neg (fun h => not_le_of_gt hr h.2)]
        rw [if_neg (fun h => not_le_of_gt hgt h.2)]
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
    · simp only [hxK, false_and, ↓reduceIte]
      exact tendsto_const_nhds

private lemma tiltMax_attained {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Euc n)} (hK : IsPolyhedron K) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    ∃ b₀ ∈ Icc (-1 : ℝ) 1, tiltVol (by omega) K θ b₀ = tiltMax (by omega) K θ := by
  have hcont : ContinuousOn (fun b : ℝ => tiltVol (by omega) K θ b) (Icc (-1 : ℝ) 1) :=
    (tiltVol_continuousOn hn hK).comp
      (f := fun b : ℝ => (θ, b))
      (g := fun p : ℝ × ℝ => tiltVol (by omega) K p.1 p.2)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun b hb => ⟨hθ, hb⟩)
  obtain ⟨b₀, hb₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hcont
  refine ⟨b₀, hb₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_tiltMax (by omega) K θ) ⟨b₀, hb₀, rfl⟩
  · refine csSup_le ⟨_, b₀, hb₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hmax hb

private lemma tiltMax_continuousOn {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Euc n)} (hK : IsPolyhedron K) {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < Real.pi / 2) :
    ContinuousOn (tiltMax (by omega) K) (Icc (0 : ℝ) a) := by
  have hsub : Icc (0 : ℝ) a ×ˢ Icc (-1 : ℝ) 1 ⊆ Ico (0 : ℝ) (Real.pi / 2) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ha1⟩) Subset.rfl
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => tiltVol (by omega) K p.1 p.2)
      (Icc (0 : ℝ) a ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((tiltVol_continuousOn hn hK).mono hsub)
  rw [Metric.continuousOn_iff]
  intro θ hθ ε hε
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  refine ⟨δ, hδ_pos, fun θ' hθ' hdist => ?_⟩
  obtain ⟨b₁, hb₁, hmax₁⟩ := tiltMax_attained hn hK ⟨hθ.1, lt_of_le_of_lt hθ.2 ha1⟩
  obtain ⟨b₂, hb₂, hmax₂⟩ := tiltMax_attained hn hK ⟨hθ'.1, lt_of_le_of_lt hθ'.2 ha1⟩
  have h1 : |tiltVol (by omega) K θ' b₁ - tiltVol (by omega) K θ b₁| < ε := by
    have hd : dist (θ', b₁) (θ, b₁) < δ := by simpa [Prod.dist_eq, hδ_pos] using hdist
    simpa [Real.dist_eq] using hδ (θ', b₁) ⟨hθ', hb₁⟩ (θ, b₁) ⟨hθ, hb₁⟩ hd
  have h2 : |tiltVol (by omega) K θ' b₂ - tiltVol (by omega) K θ b₂| < ε := by
    have hd : dist (θ', b₂) (θ, b₂) < δ := by simpa [Prod.dist_eq, hδ_pos] using hdist
    simpa [Real.dist_eq] using hδ (θ', b₂) ⟨hθ', hb₂⟩ (θ, b₂) ⟨hθ, hb₂⟩ hd
  have hle1 : tiltVol (by omega) K θ' b₁ ≤ tiltMax (by omega) K θ' :=
    le_csSup (bddAbove_tiltMax (by omega) K θ') ⟨b₁, hb₁, rfl⟩
  have hle2 : tiltVol (by omega) K θ b₂ ≤ tiltMax (by omega) K θ :=
    le_csSup (bddAbove_tiltMax (by omega) K θ) ⟨b₂, hb₂, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (abs_lt.mp h1).1; linarith
  · have := (abs_lt.mp h2).2; linarith

/-- Standalone uniform Lipschitz bound for the tilted radial cutoff `ρt t ω` near `t = 0`. -/
private lemma ρt_lip_bound {n : ℕ} (i₀ : Fin n) {θ₀ b₀ R₀ : ℝ}
    (hc₀ : 0 < Real.cos θ₀) (hR₀ : 0 < R₀) (hR₀2 : R₀ ^ 2 = 1 - b₀ ^ 2) :
    let c₀ := Real.cos θ₀
    let s₀ := Real.sin θ₀
    let ρt : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ := fun t ω =>
      let A := (c₀ / Real.cos (θ₀ + t)) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2);
      let B := (c₀ / Real.cos (θ₀ + t) ^ 2) * (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) * ((ω : Euc n) i₀);
      let C₀ := ((Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) ^ 2 + b₀ ^ 2;
      (-B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A
    ∃ δ > 0, ∃ L > 0, ∀ t, |t| < δ → ∀ ω,
      R₀ / 2 ≤ ρt t ω ∧ ρt t ω ≤ 2 * R₀ ∧ |ρt t ω - R₀| ≤ L * |t| := by
  intro c₀ s₀ ρt
  obtain ⟨δ₀, hδ₀_pos, hcos_lo⟩ : ∃ δ₀ > 0, ∀ t, |t| ≤ δ₀ → c₀ / 2 ≤ Real.cos (θ₀ + t) := by
    have hcont : ContinuousAt (fun t : ℝ => Real.cos (θ₀ + t)) 0 := by fun_prop
    have hlt : c₀ / 2 < Real.cos (θ₀ + 0) := by rw [add_zero]; exact half_lt_self hc₀
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hlt))
    refine ⟨δ / 2, by positivity, fun t ht => le_of_lt (hb ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  let cmin : ℝ := c₀ / 2
  have hcmin_pos : 0 < cmin := by positivity
  let K_A : ℝ := (2 / cmin ^ 2) + 1
  let K_B : ℝ := (c₀ / cmin ^ 2) * |b₀| + 1
  let K_C : ℝ := (|b₀| / cmin) ^ 2 * δ₀ + 1
  let M_D : ℝ := K_B ^ 2 * δ₀ + K_A * (1 + K_C * δ₀) + K_C + 1
  let δ : ℝ := min (min δ₀ (1 / (4 * K_A))) (min (R₀ / (8 * (K_B + 1))) (R₀ ^ 2 / (8 * M_D)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos (by positivity)) (lt_min (by positivity) (by positivity))
  let L : ℝ := 2 * (K_B + M_D / R₀ + R₀ * K_A)
  refine ⟨δ, hδ_pos, L, by positivity, fun t ht ω => ?_⟩
  have ht_δ₀ : |t| ≤ δ₀ := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _)))
  have ht_A : K_A * |t| ≤ 1 / 4 := by
    have h1 := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ K_A)
    have h3 : K_A * (1 / (4 * K_A)) = 1 / 4 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < K_A)]
    linarith
  have ht_B : (K_B + 1) * |t| ≤ R₀ / 8 := by
    have h1 := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ K_B + 1)
    have h3 : (K_B + 1) * (R₀ / (8 * (K_B + 1))) = R₀ / 8 := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < K_B + 1)]
    linarith
  have ht_D : M_D * |t| ≤ R₀ ^ 2 / 8 := by
    have h1 := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ M_D)
    have h3 : M_D * (R₀ ^ 2 / (8 * M_D)) = R₀ ^ 2 / 8 := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < M_D)]
    linarith
  have hcos_ge : cmin ≤ Real.cos (θ₀ + t) := hcos_lo t ht_δ₀
  have hcos_pos : 0 < Real.cos (θ₀ + t) := lt_of_lt_of_le hcmin_pos hcos_ge
  have hcos_le1 : Real.cos (θ₀ + t) ≤ 1 := Real.cos_le_one _
  have hc₀_le1 : c₀ ≤ 1 := Real.cos_le_one _
  have hsin_lip : |Real.sin (θ₀ + t) - s₀| ≤ |t| := by
    have h := Real.abs_sin_sub_sin_le (θ₀ + t) θ₀
    simpa [s₀] using h
  have hcos_lip : |Real.cos (θ₀ + t) - c₀| ≤ |t| := by
    have h := Real.abs_cos_sub_cos_le (θ₀ + t) θ₀
    simpa [c₀] using h
  have hω1 : |((ω : Euc n) i₀)| ≤ 1 := by
    have hωn : ‖(ω : Euc n)‖ = 1 := by simp
    calc
      |((ω : Euc n) i₀)| = ‖(ω : Euc n) i₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(ω : Euc n)‖ := PiLp.norm_apply_le (ω : Euc n) i₀
      _ = 1 := hωn
  have hω2 : ((ω : Euc n) i₀) ^ 2 ≤ 1 := by
    rw [← sq_abs ((ω : Euc n) i₀)]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hω1 2
  let A := (c₀ / Real.cos (θ₀ + t)) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2)
  let B := (c₀ / Real.cos (θ₀ + t) ^ 2) * (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) * ((ω : Euc n) i₀)
  let C₀ := ((Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) ^ 2 + b₀ ^ 2
  have hcos2_ge : cmin ^ 2 ≤ Real.cos (θ₀ + t) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hcmin_pos) hcos_ge 2
  have hA_diff : |A - 1| ≤ K_A * |t| := by
    have heq : A - 1 = ((c₀ / Real.cos (θ₀ + t)) ^ 2 - 1) * ((ω : Euc n) i₀) ^ 2 := by dsimp only [A]; ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ((ω : Euc n) i₀))]
    have hfrac : |(c₀ / Real.cos (θ₀ + t)) ^ 2 - 1| ≤ (2 / cmin ^ 2) * |t| := by
      have h1 : (c₀ / Real.cos (θ₀ + t)) ^ 2 - 1 =
          (c₀ - Real.cos (θ₀ + t)) * (c₀ + Real.cos (θ₀ + t)) / Real.cos (θ₀ + t) ^ 2 := by
        field_simp [ne_of_gt hcos_pos]; ring
      rw [h1, abs_div, abs_mul, abs_of_pos (pow_pos hcos_pos 2)]
      have hnum1 : |c₀ - Real.cos (θ₀ + t)| ≤ |t| := by rw [abs_sub_comm]; exact hcos_lip
      have hnum2 : |c₀ + Real.cos (θ₀ + t)| ≤ 2 := by
        rw [abs_of_pos (by linarith : 0 < c₀ + Real.cos (θ₀ + t))]; linarith
      calc
        |c₀ - Real.cos (θ₀ + t)| * |c₀ + Real.cos (θ₀ + t)| / Real.cos (θ₀ + t) ^ 2
          ≤ |t| * 2 / cmin ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (abs_nonneg _) (abs_nonneg _))
              (pow_pos hcmin_pos 2) hcos2_ge
        _ = (2 / cmin ^ 2) * |t| := by ring
    have hKA_ge : 2 / cmin ^ 2 ≤ K_A := by dsimp only [K_A]; linarith
    calc
      |(c₀ / Real.cos (θ₀ + t)) ^ 2 - 1| * ((ω : Euc n) i₀) ^ 2
        ≤ (2 / cmin ^ 2) * |t| * 1 := mul_le_mul hfrac hω2 (sq_nonneg _) (by positivity)
      _ = (2 / cmin ^ 2) * |t| := mul_one _
      _ ≤ K_A * |t| := mul_le_mul_of_nonneg_right hKA_ge (abs_nonneg t)
  have hA_lo : (3 / 4 : ℝ) ≤ A := by linarith [(abs_le.mp hA_diff).1]
  have hA_hi : A ≤ 5 / 4 := by linarith [(abs_le.mp hA_diff).2]
  have hB_bd : |B| ≤ K_B * |t| := by
    have hB_eq : B = (c₀ / Real.cos (θ₀ + t) ^ 2) * ((Real.sin (θ₀ + t) - s₀) * b₀) * ((ω : Euc n) i₀) := by
      dsimp only [B]; ring
    rw [hB_eq, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hc₀, abs_of_pos (pow_pos hcos_pos 2)]
    have h1 : c₀ / Real.cos (θ₀ + t) ^ 2 ≤ c₀ / cmin ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hc₀) (pow_pos hcmin_pos 2) hcos2_ge
    have hKB_ge : (c₀ / cmin ^ 2) * |b₀| ≤ K_B := by dsimp only [K_B]; linarith
    calc
      c₀ / Real.cos (θ₀ + t) ^ 2 * (|Real.sin (θ₀ + t) - s₀| * |b₀|) * |((ω : Euc n) i₀)|
        ≤ (c₀ / cmin ^ 2) * (|t| * |b₀|) * 1 := by gcongr
      _ = ((c₀ / cmin ^ 2) * |b₀|) * |t| := by ring
      _ ≤ K_B * |t| := mul_le_mul_of_nonneg_right hKB_ge (abs_nonneg t)
  have hC_diff : |C₀ - b₀ ^ 2| ≤ K_C * |t| := by
    have hC_eq : C₀ - b₀ ^ 2 = ((Real.sin (θ₀ + t) - s₀) * b₀ / Real.cos (θ₀ + t)) ^ 2 := by
      dsimp only [C₀]; ring
    rw [hC_eq, abs_of_nonneg (sq_nonneg _)]
    have hbase : |(Real.sin (θ₀ + t) - s₀) * b₀ / Real.cos (θ₀ + t)| ≤ (|b₀| / cmin) * |t| := by
      rw [abs_div, abs_mul, abs_of_pos hcos_pos]
      calc
        |Real.sin (θ₀ + t) - s₀| * |b₀| / Real.cos (θ₀ + t)
          ≤ |t| * |b₀| / cmin :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsin_lip (abs_nonneg b₀)) hcmin_pos hcos_ge
        _ = (|b₀| / cmin) * |t| := by ring
    have hsq : ((Real.sin (θ₀ + t) - s₀) * b₀ / Real.cos (θ₀ + t)) ^ 2 ≤ ((|b₀| / cmin) * |t|) ^ 2 := by
      rw [← sq_abs ((Real.sin (θ₀ + t) - s₀) * b₀ / Real.cos (θ₀ + t))]
      exact pow_le_pow_left₀ (abs_nonneg _) hbase 2
    have hmul : ((|b₀| / cmin) * |t|) ^ 2 ≤ (|b₀| / cmin) ^ 2 * δ₀ * |t| := by
      have h1 : |t| ^ 2 ≤ δ₀ * |t| := by rw [sq]; exact mul_le_mul_of_nonneg_right ht_δ₀ (abs_nonneg t)
      calc
        ((|b₀| / cmin) * |t|) ^ 2 = (|b₀| / cmin) ^ 2 * |t| ^ 2 := by ring
        _ ≤ (|b₀| / cmin) ^ 2 * (δ₀ * |t|) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (|b₀| / cmin) ^ 2 * δ₀ * |t| := by ring
    have hle_KC : (|b₀| / cmin) ^ 2 * δ₀ ≤ K_C := by dsimp only [K_C]; linarith
    exact le_trans (le_trans hsq hmul) (mul_le_mul_of_nonneg_right hle_KC (abs_nonneg t))
  have hD_diff : |(B ^ 2 + A * (1 - C₀)) - R₀ ^ 2| ≤ M_D * |t| := by
    have hid : (B ^ 2 + A * (1 - C₀)) - R₀ ^ 2 =
        B ^ 2 + (A - 1) * (1 - C₀) - (C₀ - b₀ ^ 2) := by rw [hR₀2]; ring
    rw [hid]
    have hB2 : |B ^ 2| ≤ K_B ^ 2 * δ₀ * |t| := by
      rw [abs_of_nonneg (sq_nonneg B)]
      have h1 : B ^ 2 ≤ (K_B * |t|) ^ 2 := by
        rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg B) hB_bd 2
      have h2 : |t| ^ 2 ≤ δ₀ * |t| := by rw [sq]; exact mul_le_mul_of_nonneg_right ht_δ₀ (abs_nonneg t)
      calc
        B ^ 2 ≤ (K_B * |t|) ^ 2 := h1
        _ = K_B ^ 2 * |t| ^ 2 := by ring
        _ ≤ K_B ^ 2 * (δ₀ * |t|) := mul_le_mul_of_nonneg_left h2 (sq_nonneg K_B)
        _ = K_B ^ 2 * δ₀ * |t| := by ring
    have h1mC : |1 - C₀| ≤ 1 + K_C * δ₀ := by
      have h1 : 1 - C₀ = R₀ ^ 2 - (C₀ - b₀ ^ 2) := by rw [hR₀2]; ring
      rw [h1]
      have hR2_le1 : R₀ ^ 2 ≤ 1 := by rw [hR₀2]; linarith [sq_nonneg b₀]
      have hC_d : |C₀ - b₀ ^ 2| ≤ K_C * δ₀ := le_trans hC_diff (mul_le_mul_of_nonneg_left ht_δ₀ (by positivity))
      have htri := abs_sub (R₀ ^ 2) (C₀ - b₀ ^ 2)
      rw [abs_of_pos (pow_pos hR₀ 2)] at htri
      linarith
    have hA_term : |(A - 1) * (1 - C₀)| ≤ K_A * (1 + K_C * δ₀) * |t| := by
      rw [abs_mul]
      calc
        |A - 1| * |1 - C₀| ≤ (K_A * |t|) * (1 + K_C * δ₀) :=
          mul_le_mul hA_diff h1mC (abs_nonneg _) (by positivity)
        _ = K_A * (1 + K_C * δ₀) * |t| := by ring
    have htri1 := abs_sub (B ^ 2 + (A - 1) * (1 - C₀)) (C₀ - b₀ ^ 2)
    have htri2 := abs_add_le (B ^ 2) ((A - 1) * (1 - C₀))
    have hM_le : K_B ^ 2 * δ₀ + K_A * (1 + K_C * δ₀) + K_C ≤ M_D := by dsimp only [M_D]; linarith
    have hsum_le : K_B ^ 2 * δ₀ * |t| + K_A * (1 + K_C * δ₀) * |t| + K_C * |t| ≤ M_D * |t| := by
      calc
        K_B ^ 2 * δ₀ * |t| + K_A * (1 + K_C * δ₀) * |t| + K_C * |t|
          = (K_B ^ 2 * δ₀ + K_A * (1 + K_C * δ₀) + K_C) * |t| := by ring
        _ ≤ M_D * |t| := mul_le_mul_of_nonneg_right hM_le (abs_nonneg t)
    linarith
  have hD_lo : (7 / 8 : ℝ) * R₀ ^ 2 ≤ B ^ 2 + A * (1 - C₀) := by linarith [(abs_le.mp hD_diff).1]
  have hD_hi : B ^ 2 + A * (1 - C₀) ≤ (9 / 8 : ℝ) * R₀ ^ 2 := by linarith [(abs_le.mp hD_diff).2]
  have hsqrt_lo : (7 / 8 : ℝ) * R₀ ≤ Real.sqrt (B ^ 2 + A * (1 - C₀)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ((7 / 8 : ℝ) * R₀) ^ 2 = (49 / 64 : ℝ) * R₀ ^ 2 := by ring
    rw [h1]; linarith [pow_pos hR₀ 2]
  have hsqrt_hi : Real.sqrt (B ^ 2 + A * (1 - C₀)) ≤ (9 / 8 : ℝ) * R₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have h1 : ((9 / 8 : ℝ) * R₀) ^ 2 = (81 / 64 : ℝ) * R₀ ^ 2 := by ring
    rw [h1]; linarith [pow_pos hR₀ 2]
  have hsqrt_diff : |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| ≤ (M_D / R₀) * |t| := by
    have hprod : (Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀) * (Real.sqrt (B ^ 2 + A * (1 - C₀)) + R₀) =
        (B ^ 2 + A * (1 - C₀)) - R₀ ^ 2 := by
      have hsq := Real.sq_sqrt (by linarith : 0 ≤ B ^ 2 + A * (1 - C₀))
      linear_combination hsq
    have hsum_pos : 0 < Real.sqrt (B ^ 2 + A * (1 - C₀)) + R₀ := by linarith
    have habs_eq : |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| * (Real.sqrt (B ^ 2 + A * (1 - C₀)) + R₀) =
        |(B ^ 2 + A * (1 - C₀)) - R₀ ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]
    have h1 : |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| * R₀ ≤ M_D * |t| := by
      calc
        |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| * R₀
          ≤ |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| * (Real.sqrt (B ^ 2 + A * (1 - C₀)) + R₀) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |(B ^ 2 + A * (1 - C₀)) - R₀ ^ 2| := habs_eq
        _ ≤ M_D * |t| := hD_diff
    rw [div_mul_eq_mul_div, le_div_iff₀ hR₀]; exact h1
  have hB_le : |B| ≤ R₀ / 8 := by
    have h1 : K_B * |t| ≤ (K_B + 1) * |t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
    linarith
  have hA_pos : 0 < A := by linarith
  dsimp only [ρt]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hA_pos]
    have h1 : R₀ / 2 * A ≤ (5 / 8 : ℝ) * R₀ := by
      calc
        R₀ / 2 * A ≤ R₀ / 2 * (5 / 4) := mul_le_mul_of_nonneg_left hA_hi (by positivity)
        _ = (5 / 8 : ℝ) * R₀ := by ring
    linarith [(abs_le.mp hB_le).2]
  · rw [div_le_iff₀ hA_pos]
    have h2 : (3 / 2 : ℝ) * R₀ ≤ 2 * R₀ * A := by
      calc
        (3 / 2 : ℝ) * R₀ = 2 * R₀ * (3 / 4) := by ring
        _ ≤ 2 * R₀ * A := mul_le_mul_of_nonneg_left hA_lo (by positivity)
    linarith [(abs_le.mp hB_le).1]
  · have hsub_eq : (-B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A - R₀ =
        (-B + (Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀) - (A - 1) * R₀) / A := by
      field_simp [ne_of_gt hA_pos]; ring
    rw [hsub_eq, abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    have htri1 := abs_sub (-B + (Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀)) ((A - 1) * R₀)
    have htri2 := abs_add_le (-B) (Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀)
    rw [abs_neg] at htri2
    have hAR : |(A - 1) * R₀| ≤ R₀ * K_A * |t| := by
      rw [abs_mul, abs_of_pos hR₀]
      calc
        |A - 1| * R₀ ≤ (K_A * |t|) * R₀ := mul_le_mul_of_nonneg_right hA_diff (le_of_lt hR₀)
        _ = R₀ * K_A * |t| := by ring
    have hsum_num : |B| + |Real.sqrt (B ^ 2 + A * (1 - C₀)) - R₀| + |(A - 1) * R₀| ≤
        (K_B + M_D / R₀ + R₀ * K_A) * |t| := by
      have h1 : K_B * |t| + (M_D / R₀) * |t| + R₀ * K_A * |t| =
          (K_B + M_D / R₀ + R₀ * K_A) * |t| := by ring
      linarith
    have hLA : (K_B + M_D / R₀ + R₀ * K_A) * |t| ≤ L * |t| * A := by
      have hhalf : (1 : ℝ) ≤ 2 * A := by linarith
      have hnn : 0 ≤ (K_B + M_D / R₀ + R₀ * K_A) * |t| := by positivity
      calc
        (K_B + M_D / R₀ + R₀ * K_A) * |t|
          = ((K_B + M_D / R₀ + R₀ * K_A) * |t|) * 1 := (mul_one _).symm
        _ ≤ ((K_B + M_D / R₀ + R₀ * K_A) * |t|) * (2 * A) := mul_le_mul_of_nonneg_left hhalf hnn
        _ = L * |t| * A := by dsimp only [L]; ring
    linarith

set_option maxHeartbeats 600000 in
/-- Key positivity lemma: at an interior maximizer `b₀ ∈ (-1, 1)` of `b ↦ tiltVol K θ₀ b` with
positive volume, `HasDerivAt (fun θ => tiltVol K θ b₀) dθ θ₀` holds with `0 ≤ dθ`! -/
private lemma deriv_theta_nonneg_at_max {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Euc n)} (hK : IsPolyhedron K)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (Real.pi / 2))
    {b₀ : ℝ} (hb₀_mem : b₀ ∈ Icc (-1 : ℝ) 1)
    (hb₀_max : tiltVol (by omega) K θ₀ b₀ = tiltMax (by omega) K θ₀)
    (hpos : 0 < tiltVol (by omega) K θ₀ b₀) :
    ∃ dθ : ℝ, 0 ≤ dθ ∧ HasDerivAt (fun θ => tiltVol (by omega) K θ b₀) dθ θ₀ := by
  have : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : Euc n := EuclideanSpace.basisFun (Fin n) ℝ i₀
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i₀
  have he₀_inner : ∀ x : Euc n, inner ℝ x e₀ = x i₀ := fun x => by
    rw [real_inner_comm]
    simp [e₀, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Pi.single_apply]
  have hb₀_lt : |b₀| < 1 := by
    by_contra hge; push Not at hge
    have hsq : 1 ≤ b₀ ^ 2 := by nlinarith [sq_abs b₀, abs_nonneg b₀]
    have hsub : tiltSlice (by omega) K θ₀ b₀ ⊆ ({(0 : Euc n)} : Set (Euc n)) := by
      intro u hu
      have h0 : ‖u‖ = 0 := by nlinarith [hu.1, norm_nonneg u, sq_nonneg ‖u‖]
      exact norm_eq_zero.mp h0
    have hvol0 : volume (tiltSlice (by omega) K θ₀ b₀) = 0 :=
      measure_mono_null hsub (measure_singleton 0)
    simp [tiltVol, hvol0] at hpos
  let c₀ : ℝ := Real.cos θ₀
  let s₀ : ℝ := Real.sin θ₀
  have hc₀ : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩
  have hcos0_ne : Real.cos θ₀ ≠ 0 := ne_of_gt hc₀
  let R₀ : ℝ := Real.sqrt (1 - b₀ ^ 2)
  have hR₀2 : R₀ ^ 2 = 1 - b₀ ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs b₀, abs_nonneg b₀])
  have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr (by nlinarith [sq_abs b₀, abs_nonneg b₀])
  -- Change coordinates to `C'` where the `(θ₀, b₀)` slice is `U = C' ∩ closedBall 0 R₀`.
  let C' : Set (Euc n) :=
    {u : Euc n | (WithLp.toLp 2 fun j : Fin n => if j = i₀ then c₀ * u i₀ - s₀ * b₀ else u j) ∈ K}
  have hC'_poly : IsPolyhedron C' := by
    rcases hK with ⟨m, a, c, rfl⟩
    refine ⟨m, fun j => WithLp.toLp 2 fun k : Fin n => if k = i₀ then c₀ * a j i₀ else a j k,
      fun j => c j + s₀ * b₀ * a j i₀, ?_⟩
    ext u
    simp only [C', mem_setOf_eq]
    refine forall_congr' fun j => ?_
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hsum : ∑ k : Fin n,
        (if k = i₀ then c₀ * u i₀ - s₀ * b₀ else u k) * a j k =
        (∑ k : Fin n, u k * (if k = i₀ then c₀ * a j i₀ else a j k)) - s₀ * b₀ * a j i₀ := by
      have h1 := (Finset.add_sum_erase Finset.univ
        (fun k => (if k = i₀ then c₀ * u i₀ - s₀ * b₀ else u k) * a j k) (Finset.mem_univ i₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ
        (fun k => u k * (if k = i₀ then c₀ * a j i₀ else a j k)) (Finset.mem_univ i₀)).symm
      have herase : ∑ k ∈ Finset.univ.erase i₀,
          (if k = i₀ then c₀ * u i₀ - s₀ * b₀ else u k) * a j k =
          ∑ k ∈ Finset.univ.erase i₀, u k * (if k = i₀ then c₀ * a j i₀ else a j k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
        simp [hne]
      rw [h1, h2, herase]; simp; ring
    change (∑ k : Fin n, (if k = i₀ then c₀ * u i₀ - s₀ * b₀ else u k) * a j k) ≤ c j ↔
      (∑ k : Fin n, u k * (if k = i₀ then c₀ * a j i₀ else a j k)) ≤ c j + s₀ * b₀ * a j i₀
    rw [hsum]
    constructor <;> intro h <;> linarith
  have hU_eq : C' ∩ Metric.closedBall (0 : Euc n) R₀ = tiltSlice (by omega) K θ₀ b₀ := by
    ext u
    simp only [C', tiltSlice, mem_inter_iff, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨huK, huR⟩
      have hsq : ‖u‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg u]
      rw [hR₀2] at hsq
      exact ⟨by linarith, huK⟩
    · rintro ⟨h1, huK⟩
      exact ⟨huK, Real.le_sqrt_of_sq_le (by linarith)⟩
  have hU_pos : 0 < (volume (C' ∩ Metric.closedBall (0 : Euc n) R₀)).toReal := by
    rw [hU_eq]; exact hpos
  have hC'_ne : C'.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hU_pos
  have hC'_closed : IsClosed C' := hC'_poly.isClosed
  -- Express `tiltVol K θ b` in `u`-coordinates for `θ ∈ [0, π/2)`.
  let qtilde : ℝ → ℝ → Euc n → ℝ := fun θ b u =>
    ((c₀ * u i₀ - s₀ * b₀ + Real.sin θ * b) / Real.cos θ) ^ 2 + (‖u‖ ^ 2 - (u i₀) ^ 2) + b ^ 2
  have hqtilde_cont : ∀ θ b : ℝ, Continuous (fun u : Euc n => qtilde θ b u) := fun θ b => by
    have hcoord : Continuous (fun u : Euc n => u i₀) :=
      (continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)
    dsimp only [qtilde]
    exact (((((continuous_const.mul hcoord).sub continuous_const).add continuous_const).div_const _).pow 2).add
      ((continuous_norm.pow 2).sub (hcoord.pow 2)) |>.add continuous_const
  have htilt_polar : ∀ (θ b : ℝ), 0 < Real.cos θ →
      let C₀ := ((Real.sin θ * b - s₀ * b₀) / Real.cos θ) ^ 2 + b ^ 2
      C₀ < 1 →
      let ρ_val : Metric.sphere (0 : Euc n) 1 → ℝ := fun ω =>
        let A := (c₀ / Real.cos θ) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2)
        let B := (c₀ / (Real.cos θ) ^ 2) * (Real.sin θ * b - s₀ * b₀) * ((ω : Euc n) i₀)
        (-B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A
      tiltVol (by omega) K θ b = (c₀ / Real.cos θ) *
        ∫ ω : Metric.sphere (0 : Euc n) 1,
          (∫ r in Ioc (0 : ℝ) (ρ_val ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
          ∂((volume : Measure (Euc n)).toSphere) := by
    intro θ b hc C₀ hC₀ ρ_val
    let S : Set (Euc n) := {u ∈ C' | qtilde θ b u ≤ 1}
    have hpre : tiltSlice (by omega) K θ b =
        (fun w : Euc n => WithLp.toLp 2 fun j : Fin n =>
          if j = i₀ then (Real.cos θ / c₀) * w i₀ + ((s₀ * b₀ - Real.sin θ * b) / c₀) else w j) ⁻¹' S := by
      ext w
      simp only [tiltSlice, S, mem_preimage, mem_setOf_eq]
      let u : Euc n := WithLp.toLp 2 fun j : Fin n =>
        if j = i₀ then (Real.cos θ / c₀) * w i₀ + ((s₀ * b₀ - Real.sin θ * b) / c₀) else w j
      have hu0 : c₀ * u i₀ - s₀ * b₀ = Real.cos θ * w i₀ - Real.sin θ * b := by
        change c₀ * (if i₀ = i₀ then (Real.cos θ / c₀) * w i₀ + (s₀ * b₀ - Real.sin θ * b) / c₀ else w i₀) - s₀ * b₀ = _
        simp only [↓reduceIte]; field_simp [ne_of_gt hc₀]; ring
      have hvec : (WithLp.toLp 2 fun j : Fin n => if j = i₀ then c₀ * u i₀ - s₀ * b₀ else u j) =
          (WithLp.toLp 2 fun j : Fin n => if j = i₀ then Real.cos θ * w i₀ - Real.sin θ * b else w j) := by
        ext j; by_cases hj : j = i₀
        · subst hj
          change (if i₀ = i₀ then c₀ * u i₀ - s₀ * b₀ else u i₀) =
            (if i₀ = i₀ then Real.cos θ * w i₀ - Real.sin θ * b else w i₀)
          simp only [↓reduceIte, hu0]
        · change (if j = i₀ then _ else u j) = (if j = i₀ then _ else w j)
          simp [u, hj]
      have hnorm_diff : ‖u‖ ^ 2 - (u i₀) ^ 2 = ‖w‖ ^ 2 - (w i₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h1 := (Finset.add_sum_erase Finset.univ (fun j => ‖u j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have h2 := (Finset.add_sum_erase Finset.univ (fun j => ‖w j‖ ^ 2) (Finset.mem_univ i₀)).symm
        have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, ‖u j‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ‖w j‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => by have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1; simp [u, hne]
        rw [h1, h2, hsum_eq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]; ring
      have hq : qtilde θ b u = ‖w‖ ^ 2 + b ^ 2 := by
        dsimp only [qtilde]; rw [hnorm_diff, hu0]
        have h1 : (Real.cos θ * w i₀ - Real.sin θ * b + Real.sin θ * b) / Real.cos θ = w i₀ := by
          field_simp [ne_of_gt hc]; ring
        rw [h1]; ring
      change (‖w‖ ^ 2 + b ^ 2 ≤ 1 ∧ _) ↔ (u ∈ C' ∧ qtilde θ b u ≤ 1)
      simp only [C', mem_setOf_eq]
      rw [hvec, hq, and_comm]
    have hvol := volume_coord_affine_preimage i₀ (div_pos hc hc₀) ((s₀ * b₀ - Real.sin θ * b) / c₀) S
    dsimp only [tiltVol]
    rw [hpre, hvol, ENNReal.toReal_mul, inv_div, ENNReal.toReal_ofReal (le_of_lt (div_pos hc₀ hc))]
    congr 1
    have hS_meas : MeasurableSet S :=
      hC'_closed.measurableSet.inter (isClosed_le (hqtilde_cont θ b) continuous_const).measurableSet
    have hS_fin : volume S < ⊤ := by
      have h1 : volume (tiltSlice (by omega) K θ b) < ⊤ :=
        lt_of_le_of_lt (measure_mono fun u hu => by
          simp only [Metric.mem_closedBall, dist_zero_right]
          nlinarith [hu.1, sq_nonneg b, norm_nonneg u]) (isCompact_closedBall (0 : Euc n) 1).measure_lt_top
      rw [hpre, hvol] at h1
      by_contra htop; push Not at htop
      rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (div_pos hc hc₀))).ne'] at h1
      exact lt_irrefl ⊤ h1
    have hS_int : Integrable (S.indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := ne_of_lt hS_fin)).integrable_indicator hS_meas
    have hvol_int : (volume S).toReal = ∫ u : Euc n, S.indicator (fun _ => (1 : ℝ)) u := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hvol_int, polar_integral_eq (by omega) hS_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hω_norm : ‖(ω : Euc n)‖ = 1 := by simp
    have hω0_le : ((ω : Euc n) i₀) ^ 2 ≤ 1 := by
      have hsq : ‖(ω : Euc n)‖ ^ 2 = 1 := by rw [hω_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hterm := Finset.single_le_sum (f := fun j : Fin n => ‖(ω : Euc n) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      rw [Real.norm_eq_abs, sq_abs] at hterm
      linarith
    let A := (c₀ / Real.cos θ) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2)
    let B := (c₀ / (Real.cos θ) ^ 2) * (Real.sin θ * b - s₀ * b₀) * ((ω : Euc n) i₀)
    have hA_pos : 0 < A := by
      by_cases h1 : ((ω : Euc n) i₀) ^ 2 = 1
      · dsimp only [A]; rw [h1]; positivity
      · have hlt : ((ω : Euc n) i₀) ^ 2 < 1 := lt_of_le_of_ne hω0_le h1
        dsimp only [A]; nlinarith [sq_nonneg (c₀ / Real.cos θ), sq_nonneg ((ω : Euc n) i₀)]
    have hdisc_pos : 0 < B ^ 2 + A * (1 - C₀) := by nlinarith [sq_nonneg B]
    have hρ_def : ρ_val ω = (-B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A := rfl
    have hρ_pos : 0 < ρ_val ω := by
      rw [hρ_def]
      refine div_pos ?_ hA_pos
      have h1 : |B| < Real.sqrt (B ^ 2 + A * (1 - C₀)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
      linarith [le_abs_self B]
    have hquad_iff : ∀ r : ℝ, 0 < r → (qtilde θ b (r • (ω : Euc n)) ≤ 1 ↔ r ≤ ρ_val ω) := by
      intro r hr
      have hq_ray : qtilde θ b (r • (ω : Euc n)) - 1 = A * r ^ 2 + 2 * B * r - (1 - C₀) := by
        dsimp only [qtilde, A, B, C₀]
        have hrnorm : ‖r • (ω : Euc n)‖ ^ 2 = r ^ 2 := by
          rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
        rw [hrnorm]
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hc]; ring
      have hfac : A * r ^ 2 + 2 * B * r - (1 - C₀) =
          A * (r - ρ_val ω) * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A) := by
        rw [hρ_def]
        have hsq : Real.sqrt (B ^ 2 + A * (1 - C₀)) ^ 2 = B ^ 2 + A * (1 - C₀) :=
          Real.sq_sqrt (le_of_lt hdisc_pos)
        have hA_ne : A ≠ 0 := ne_of_gt hA_pos
        field_simp [hA_ne]
        linear_combination hsq
      have hpos2 : 0 < r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A := by
        have h1 : |B| < Real.sqrt (B ^ 2 + A * (1 - C₀)) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith [mul_pos hA_pos (sub_pos.mpr hC₀)])
        have h2 : 0 < (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A :=
          div_pos (by linarith [neg_le_abs B]) hA_pos
        linarith
      constructor
      · intro hle
        have hprod : (r - ρ_val ω) * (A * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A)) ≤ 0 := by
          have h1 : A * (r - ρ_val ω) * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A) ≤ 0 := by
            rw [← hfac, ← hq_ray]; linarith
          linarith
        have hposA2 : 0 < A * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A) := mul_pos hA_pos hpos2
        have : r - ρ_val ω ≤ 0 := nonpos_of_mul_nonpos_left hprod hposA2
        linarith
      · intro hle
        have hposA2 : 0 < A * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A) := mul_pos hA_pos hpos2
        have hprod : A * (r - ρ_val ω) * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A) ≤ 0 := by
          have h1 : (r - ρ_val ω) * (A * (r + (B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt hposA2)
          linarith
        rw [← hfac, ← hq_ray] at hprod
        linarith
    dsimp only
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr0 : 0 < r
    · rw [indicator_of_mem (s := Ioi (0 : ℝ)) hr0]
      by_cases hrle : r ≤ ρ_val ω
      · have hqle := (hquad_iff r hr0).mpr hrle
        rw [indicator_of_mem (s := Ioc 0 (ρ_val ω)) (⟨hr0, hrle⟩ : r ∈ Ioc 0 (ρ_val ω))]
        by_cases hrC : r • (ω : Euc n) ∈ C'
        · simp [S, hrC, hqle]
        · simp [S, hrC]
      · have hqgt : ¬ qtilde θ b (r • (ω : Euc n)) ≤ 1 := fun h => hrle ((hquad_iff r hr0).mp h)
        rw [indicator_of_notMem (s := Ioc 0 (ρ_val ω)) (fun h : r ∈ Ioc 0 (ρ_val ω) => hrle h.2)]
        simp [S, hqgt]
    · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) hr0,
        indicator_of_notMem (s := Ioc 0 (ρ_val ω)) (fun h : r ∈ Ioc 0 (ρ_val ω) => hr0 h.1)]
  -- Step A: Differentiate in `b` at `b₀` using `hasDerivAt_polar_cutoff`.
  let SD : Set (Metric.sphere (0 : Euc n) 1) := {ω | R₀ • (ω : Euc n) ∈ interior C'}
  have hω_coord_cont : Continuous (fun ω : Metric.sphere (0 : Euc n) 1 => (ω : Euc n) i₀) :=
    (continuous_apply i₀).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hdb_zero : ∫ ω in SD, (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀)
      ∂((volume : Measure (Euc n)).toSphere) = 0 := by
    let ρb : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ := fun t ω =>
      let B := Real.tan θ₀ * t * ((ω : Euc n) i₀);
      let C₀ := (Real.tan θ₀ * t) ^ 2 + (b₀ + t) ^ 2;
      (-B) + Real.sqrt (B ^ 2 + (1 - C₀))
    let ρb' : Metric.sphere (0 : Euc n) 1 → ℝ := fun ω =>
      -(Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) / R₀
    have hρb0 : ∀ ω, ρb 0 ω = R₀ := fun ω => by
      dsimp only [ρb, R₀]; simp
    have hρb_deriv : ∀ ω, HasDerivAt (fun t => ρb t ω) (ρb' ω) 0 := by
      intro ω
      let B : ℝ → ℝ := fun t => Real.tan θ₀ * t * ((ω : Euc n) i₀)
      let D : ℝ → ℝ := fun t => (B t) ^ 2 + (1 - ((Real.tan θ₀ * t) ^ 2 + (b₀ + t) ^ 2))
      have hB : HasDerivAt B (Real.tan θ₀ * (ω : Euc n) i₀) 0 := by
        have h1 : B = fun t => (Real.tan θ₀ * (ω : Euc n) i₀) * t := by ext t; dsimp only [B]; ring
        rw [h1]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.tan θ₀ * (ω : Euc n) i₀)
      have hD : HasDerivAt D (-2 * b₀) 0 := by
        have h1 : HasDerivAt (fun t => (B t) ^ 2) 0 0 := by
          have := hB.pow 2
          convert this using 1; dsimp only [B]; ring
        have h2 : HasDerivAt (fun t => (Real.tan θ₀ * t) ^ 2) 0 0 := by
          have hd : HasDerivAt (fun t => Real.tan θ₀ * t) (Real.tan θ₀) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.tan θ₀)
          have := hd.pow 2
          convert this using 1; ring
        have h3 : HasDerivAt (fun t => (b₀ + t) ^ 2) (2 * b₀) 0 := by
          have hd : HasDerivAt (fun t => b₀ + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add b₀
          have := hd.pow 2
          convert this using 1; ring
        have h4 := h1.add ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h2.add h3))
        convert h4 using 1; ring
      have hD0 : D 0 = R₀ ^ 2 := by dsimp only [D, B]; rw [hR₀2]; ring
      have hsqrt : HasDerivAt (fun t => Real.sqrt (D t)) (-b₀ / R₀) 0 := by
        have hne : D 0 ≠ 0 := by rw [hD0]; exact ne_of_gt (pow_pos hR₀ 2)
        have h1 := (Real.hasDerivAt_sqrt hne).comp (0 : ℝ) hD
        rw [hD0, Real.sqrt_sq (le_of_lt hR₀)] at h1
        have heq : 1 / (2 * R₀) * (-2 * b₀) = -b₀ / R₀ := by
          rw [one_div, mul_inv, div_eq_mul_inv]
          calc
            (2 : ℝ)⁻¹ * R₀⁻¹ * (-2 * b₀) = -b₀ * R₀⁻¹ * ((2 : ℝ)⁻¹ * 2) := by ring
            _ = -b₀ * R₀⁻¹ := by rw [inv_mul_cancel₀ two_ne_zero, mul_one]
        rw [heq] at h1
        exact h1
      have htot := hB.neg.add hsqrt
      convert htot using 1
      dsimp only [ρb']; field_simp [ne_of_gt hR₀]; ring
    have hρb_lip : ∃ δ > 0, ∃ L > 0, ∀ t, |t| < δ → ∀ ω,
        R₀ / 2 ≤ ρb t ω ∧ ρb t ω ≤ 2 * R₀ ∧ |ρb t ω - R₀| ≤ L * |t| := by
      let K₁ : ℝ := |Real.tan θ₀| + 1
      let M_D : ℝ := (|Real.tan θ₀| ^ 2 + 1) + 2 * |b₀| + 1
      let δ : ℝ := min (min (R₀ / (8 * K₁)) 1) (R₀ ^ 2 / (4 * M_D))
      have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
      let L : ℝ := K₁ + M_D / R₀
      refine ⟨δ, hδ_pos, L, by positivity, fun t ht ω => ?_⟩
      have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _)))
      have htK : K₁ * |t| ≤ R₀ / 8 := by
        have h1 : |t| ≤ R₀ / (8 * K₁) := le_of_lt (lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _)))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ K₁)
        have h3 : K₁ * (R₀ / (8 * K₁)) = R₀ / 8 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < K₁)]
        linarith
      have htD : M_D * |t| ≤ R₀ ^ 2 / 4 := by
        have h1 : |t| ≤ R₀ ^ 2 / (4 * M_D) := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ M_D)
        have h3 : M_D * (R₀ ^ 2 / (4 * M_D)) = R₀ ^ 2 / 4 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < M_D)]
        linarith
      have hω1 : |((ω : Euc n) i₀)| ≤ 1 := by
        have hωn : ‖(ω : Euc n)‖ = 1 := by simp
        calc
          |((ω : Euc n) i₀)| = ‖(ω : Euc n) i₀‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(ω : Euc n)‖ := PiLp.norm_apply_le (ω : Euc n) i₀
          _ = 1 := hωn
      let B := Real.tan θ₀ * t * ((ω : Euc n) i₀)
      let C₀ := (Real.tan θ₀ * t) ^ 2 + (b₀ + t) ^ 2
      have hB_bd : |B| ≤ K₁ * |t| := by
        dsimp only [B, K₁]
        rw [abs_mul, abs_mul]
        have h1 : |Real.tan θ₀| * |t| * |((ω : Euc n) i₀)| ≤ |Real.tan θ₀| * |t| * 1 :=
          mul_le_mul_of_nonneg_left hω1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        nlinarith [abs_nonneg t]
      have hD_diff : |(B ^ 2 + (1 - C₀)) - R₀ ^ 2| ≤ M_D * |t| := by
        have heq : (B ^ 2 + (1 - C₀)) - R₀ ^ 2 =
            (Real.tan θ₀ * t) ^ 2 * (((ω : Euc n) i₀) ^ 2 - 1) - 2 * b₀ * t - t ^ 2 := by
          dsimp only [B, C₀]; rw [hR₀2]; ring
        rw [heq]
        have hsq1 : |((ω : Euc n) i₀) ^ 2 - 1| ≤ 1 := by
          have : ((ω : Euc n) i₀) ^ 2 ≤ 1 := by nlinarith [sq_abs ((ω : Euc n) i₀), abs_nonneg ((ω : Euc n) i₀)]
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((ω : Euc n) i₀)]
        have ht2 : t ^ 2 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
        have h1 : |(Real.tan θ₀ * t) ^ 2 * (((ω : Euc n) i₀) ^ 2 - 1)| ≤ |Real.tan θ₀| ^ 2 * |t| := by
          rw [abs_mul, mul_pow, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          calc
            Real.tan θ₀ ^ 2 * t ^ 2 * |((ω : Euc n) i₀) ^ 2 - 1|
              ≤ Real.tan θ₀ ^ 2 * |t| * 1 := by
                gcongr
            _ = |Real.tan θ₀| ^ 2 * |t| := by rw [sq_abs, mul_one]
        have h2 : |2 * b₀ * t| = 2 * |b₀| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have h3 : |t ^ 2| ≤ |t| := by rw [abs_of_nonneg (sq_nonneg t)]; exact ht2
        have htri := abs_sub ((Real.tan θ₀ * t) ^ 2 * (((ω : Euc n) i₀) ^ 2 - 1) - 2 * b₀ * t) (t ^ 2)
        have htri2 := abs_sub ((Real.tan θ₀ * t) ^ 2 * (((ω : Euc n) i₀) ^ 2 - 1)) (2 * b₀ * t)
        have hM_ge : |Real.tan θ₀| ^ 2 + 2 * |b₀| + 1 ≤ M_D := by dsimp only [M_D]; linarith
        have hsum : |Real.tan θ₀| ^ 2 * |t| + 2 * |b₀| * |t| + |t| ≤ M_D * |t| := by
          calc
            |Real.tan θ₀| ^ 2 * |t| + 2 * |b₀| * |t| + |t|
              = (|Real.tan θ₀| ^ 2 + 2 * |b₀| + 1) * |t| := by ring
            _ ≤ M_D * |t| := mul_le_mul_of_nonneg_right hM_ge (abs_nonneg t)
        linarith
      have hD_lo : (3 / 4 : ℝ) * R₀ ^ 2 ≤ B ^ 2 + (1 - C₀) := by
        have := (abs_le.mp hD_diff).1; linarith
      have hD_hi : B ^ 2 + (1 - C₀) ≤ (5 / 4 : ℝ) * R₀ ^ 2 := by
        have := (abs_le.mp hD_diff).2; linarith
      have hsqrt_lo : (3 / 4 : ℝ) * R₀ ≤ Real.sqrt (B ^ 2 + (1 - C₀)) := by
        refine Real.le_sqrt_of_sq_le ?_; nlinarith [pow_pos hR₀ 2]
      have hsqrt_hi : Real.sqrt (B ^ 2 + (1 - C₀)) ≤ (5 / 4 : ℝ) * R₀ := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩; nlinarith [pow_pos hR₀ 2]
      have hsqrt_diff : |Real.sqrt (B ^ 2 + (1 - C₀)) - R₀| ≤ (M_D / R₀) * |t| := by
        have hprod : (Real.sqrt (B ^ 2 + (1 - C₀)) - R₀) * (Real.sqrt (B ^ 2 + (1 - C₀)) + R₀) =
            (B ^ 2 + (1 - C₀)) - R₀ ^ 2 := by
          have := Real.sq_sqrt (by linarith : 0 ≤ B ^ 2 + (1 - C₀)); nlinarith
        have hsum_ge : R₀ ≤ Real.sqrt (B ^ 2 + (1 - C₀)) + R₀ := by linarith
        have hsum_pos : 0 < Real.sqrt (B ^ 2 + (1 - C₀)) + R₀ := by linarith
        have habs_eq : |Real.sqrt (B ^ 2 + (1 - C₀)) - R₀| * (Real.sqrt (B ^ 2 + (1 - C₀)) + R₀) =
            |(B ^ 2 + (1 - C₀)) - R₀ ^ 2| := by
          rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]
        have h1 : |Real.sqrt (B ^ 2 + (1 - C₀)) - R₀| * R₀ ≤ M_D * |t| := by
          calc
            |Real.sqrt (B ^ 2 + (1 - C₀)) - R₀| * R₀
              ≤ |Real.sqrt (B ^ 2 + (1 - C₀)) - R₀| * (Real.sqrt (B ^ 2 + (1 - C₀)) + R₀) :=
                mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
            _ = |(B ^ 2 + (1 - C₀)) - R₀ ^ 2| := habs_eq
            _ ≤ M_D * |t| := hD_diff
        rw [div_mul_eq_mul_div, le_div_iff₀ hR₀]; exact h1
      dsimp only [ρb]
      refine ⟨by linarith [(abs_le.mp hB_bd).2], by linarith [(abs_le.mp hB_bd).1], ?_⟩
      have hrew : ((-B) + Real.sqrt (B ^ 2 + (1 - C₀))) - R₀ =
          (Real.sqrt (B ^ 2 + (1 - C₀)) - R₀) - B := by ring
      rw [hrew]
      have htri := abs_sub (Real.sqrt (B ^ 2 + (1 - C₀)) - R₀) B
      dsimp only [L]; nlinarith
    have hρb_meas : ∀ t, Measurable (ρb t) := fun t => by
      dsimp only [ρb]
      exact ((continuous_const.mul hω_coord_cont).neg.add
        (Real.continuous_sqrt.comp (((continuous_const.mul hω_coord_cont).pow 2).add continuous_const))).measurable
    have hderiv_cut := hasDerivAt_polar_cutoff hn hC'_poly hC'_ne hR₀ ρb ρb' hρb0 hρb_deriv hρb_lip hρb_meas
    have hev_b : ∀ᶠ t in nhds (0 : ℝ),
        tiltVol (by omega) K θ₀ (b₀ + t) =
        ∫ ω : Metric.sphere (0 : Euc n) 1,
          (∫ r in Ioc (0 : ℝ) (ρb t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
          ∂((volume : Measure (Euc n)).toSphere) := by
      have hC₀_cont : ContinuousAt (fun t : ℝ => ((s₀ * (b₀ + t) - s₀ * b₀) / c₀) ^ 2 + (b₀ + t) ^ 2) 0 := by
        fun_prop
      have hC₀_0 : ((s₀ * (b₀ + 0) - s₀ * b₀) / c₀) ^ 2 + (b₀ + 0) ^ 2 < 1 := by
        simp only [add_zero, sub_self, zero_div, zero_pow two_ne_zero, zero_add]
        nlinarith [sq_abs b₀, abs_nonneg b₀]
      filter_upwards [hC₀_cont.eventually (Iio_mem_nhds hC₀_0)] with t ht
      have h1 := htilt_polar θ₀ (b₀ + t) hc₀ ht
      dsimp only at h1
      rw [div_self (ne_of_gt hc₀), one_mul] at h1
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      congr 2
      dsimp only [ρb]
      have hA1 : 1 ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2) = 1 := by ring
      have hB1 : c₀ / Real.cos θ₀ ^ 2 * (Real.sin θ₀ * (b₀ + t) - s₀ * b₀) * (ω : Euc n) i₀ =
          Real.tan θ₀ * t * (ω : Euc n) i₀ := by
        rw [Real.tan_eq_sin_div_cos]; dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
      have hC1 : ((Real.sin θ₀ * (b₀ + t) - s₀ * b₀) / Real.cos θ₀) ^ 2 + (b₀ + t) ^ 2 =
          (Real.tan θ₀ * t) ^ 2 + (b₀ + t) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
      rw [hA1, hB1, hC1, one_mul, div_one]
    have hderiv_b0 : HasDerivAt (fun t => tiltVol (by omega) K θ₀ (b₀ + t))
        (R₀ ^ (n - 1) * ∫ ω in SD, ρb' ω ∂((volume : Measure (Euc n)).toSphere)) 0 :=
      hderiv_cut.congr_of_eventuallyEq hev_b
    have hloc_max : IsLocalMax (fun t => tiltVol (by omega) K θ₀ (b₀ + t)) 0 := by
      have hIoo : Ioo (-1 - b₀) (1 - b₀) ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [(abs_lt.mp hb₀_lt).1]) (by linarith [(abs_lt.mp hb₀_lt).2])
      filter_upwards [hIoo] with t ht
      have hbt : b₀ + t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [add_zero, hb₀_max]
      exact le_csSup (bddAbove_tiltMax (by omega) K θ₀) ⟨b₀ + t, hbt, rfl⟩
    have hzero := hloc_max.hasDerivAt_eq_zero hderiv_b0
    have hRne : R₀ ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hR₀ _)
    have hint0 : ∫ ω in SD, ρb' ω ∂((volume : Measure (Euc n)).toSphere) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hRne
    have hrew : (fun ω : Metric.sphere (0 : Euc n) 1 => ρb' ω) =
        fun (ω : Metric.sphere (0 : Euc n) 1) => (-R₀⁻¹) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) := by
      ext ω; dsimp only [ρb']; ring
    rw [hrew, integral_const_mul] at hint0
    exact (mul_eq_zero.mp hint0).resolve_left (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hR₀)))
  -- Step B: Differentiate in `θ` at `θ₀` using `hasDerivAt_polar_cutoff`.
  let ρt : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ := fun t ω =>
    let A := (c₀ / Real.cos (θ₀ + t)) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2);
    let B := (c₀ / Real.cos (θ₀ + t) ^ 2) * (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) * ((ω : Euc n) i₀);
    let C₀ := ((Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) ^ 2 + b₀ ^ 2;
    (-B + Real.sqrt (B ^ 2 + A * (1 - C₀))) / A
  let ρt' : Metric.sphere (0 : Euc n) 1 → ℝ := fun ω =>
    -(R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) / R₀
  have hρt0 : ∀ ω, ρt 0 ω = R₀ := fun ω => by
    dsimp only [ρt, R₀, c₀, s₀]
    rw [add_zero, div_self (ne_of_gt hc₀)]
    simp [sub_self]
  have hρt_deriv : ∀ ω, HasDerivAt (fun t => ρt t ω) (ρt' ω) 0 := by
    intro ω
    let w := (ω : Euc n) i₀
    let A : ℝ → ℝ := fun t => (c₀ / Real.cos (θ₀ + t)) ^ 2 * w ^ 2 + (1 - w ^ 2)
    let B : ℝ → ℝ := fun t => (c₀ / Real.cos (θ₀ + t) ^ 2) * (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) * w
    let C₀ : ℝ → ℝ := fun t => ((Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) ^ 2 + b₀ ^ 2
    have hcos_d : HasDerivAt (fun t => Real.cos (θ₀ + t)) (-s₀) 0 := by
      have h1 := (Real.hasDerivAt_cos (θ₀ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₀)
      rw [add_zero, mul_one] at h1
      exact h1
    have hsin_d : HasDerivAt (fun t => Real.sin (θ₀ + t)) c₀ 0 := by
      have h1 := (Real.hasDerivAt_sin (θ₀ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₀)
      rw [add_zero, mul_one] at h1
      exact h1
    have hinv_cos : HasDerivAt (fun t => c₀ / Real.cos (θ₀ + t)) (Real.tan θ₀) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) c₀).div hcos_d (by simpa [c₀] using hcos0_ne)
      convert h1 using 1
      simp only [add_zero, Real.tan_eq_sin_div_cos]
      dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
    have hA_d : HasDerivAt A (2 * Real.tan θ₀ * w ^ 2) 0 := by
      have h1 := (hinv_cos.pow 2).mul_const (w ^ 2) |>.add_const (1 - w ^ 2)
      convert h1 using 1
      rw [add_zero, show Real.cos θ₀ = c₀ from rfl, div_self (ne_of_gt hc₀)]; ring
    have hA0 : A 0 = 1 := by dsimp only [A, c₀]; rw [add_zero, div_self (ne_of_gt hc₀)]; ring
    have hdiff_sin : HasDerivAt (fun t => Real.sin (θ₀ + t) * b₀ - s₀ * b₀) (c₀ * b₀) 0 := by
      have h1 := (hsin_d.mul_const b₀).sub_const (s₀ * b₀)
      convert h1 using 1
    have hB_d : HasDerivAt B (b₀ * w) 0 := by
      have hcoef : HasDerivAt (fun t => c₀ / Real.cos (θ₀ + t) ^ 2) (2 * s₀ / c₀ ^ 2) 0 := by
        have hsq : HasDerivAt (fun t => Real.cos (θ₀ + t) ^ 2) (2 * c₀ * (-s₀)) 0 := by
          have := hcos_d.pow 2
          convert this using 1; rw [add_zero]; dsimp only [c₀]; ring
        have hdiv := (hasDerivAt_const (0 : ℝ) c₀).div hsq (by simpa [c₀] using pow_ne_zero 2 hcos0_ne)
        convert hdiv using 1
        simp only [add_zero]; dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
      have hmul := (hcoef.mul hdiff_sin).mul_const w
      convert hmul using 1
      simp only [add_zero]
      dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
    have hB0 : B 0 = 0 := by dsimp only [B, s₀]; simp
    have hC₀_d : HasDerivAt C₀ 0 0 := by
      have hq : HasDerivAt (fun t => (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) b₀ 0 := by
        have h1 := hdiff_sin.div hcos_d (by simpa [c₀] using hcos0_ne)
        convert h1 using 1
        simp only [add_zero]
        dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
      have htot := (hq.pow 2).add_const (b₀ ^ 2)
      convert htot using 1
      simp only [add_zero, show Real.sin θ₀ = s₀ from rfl, sub_self, zero_div]; ring
    have hC₀_0 : C₀ 0 = b₀ ^ 2 := by dsimp only [C₀, s₀]; simp
    let D : ℝ → ℝ := fun t => (B t) ^ 2 + A t * (1 - C₀ t)
    have hD_d : HasDerivAt D (2 * Real.tan θ₀ * w ^ 2 * R₀ ^ 2) 0 := by
      have h1 : HasDerivAt (fun t => (B t) ^ 2) 0 0 := by
        have := hB_d.pow 2
        convert this using 1; rw [hB0]; ring
      have h2 := hA_d.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hC₀_d)
      have htot := h1.add h2
      convert htot using 1
      simp only [Pi.sub_apply, hA0, hC₀_0, hR₀2]; ring
    have hD0 : D 0 = R₀ ^ 2 := by dsimp only [D]; rw [hB0, hA0, hC₀_0, hR₀2]; ring
    have hsqrt : HasDerivAt (fun t => Real.sqrt (D t)) (Real.tan θ₀ * w ^ 2 * R₀) 0 := by
      have hne : D 0 ≠ 0 := by rw [hD0]; exact ne_of_gt (pow_pos hR₀ 2)
      have h1 := (Real.hasDerivAt_sqrt hne).comp (0 : ℝ) hD_d
      rw [hD0, Real.sqrt_sq (le_of_lt hR₀)] at h1
      have hRne : R₀ ≠ 0 := ne_of_gt hR₀
      have heq : 1 / (2 * R₀) * (2 * Real.tan θ₀ * w ^ 2 * R₀ ^ 2) = Real.tan θ₀ * w ^ 2 * R₀ := by
        rw [one_div, mul_inv]
        calc
          (2 : ℝ)⁻¹ * R₀⁻¹ * (2 * Real.tan θ₀ * w ^ 2 * R₀ ^ 2)
            = ((2 : ℝ)⁻¹ * 2) * (R₀⁻¹ * R₀) * (Real.tan θ₀ * w ^ 2 * R₀) := by ring
          _ = Real.tan θ₀ * w ^ 2 * R₀ := by
              rw [inv_mul_cancel₀ two_ne_zero, inv_mul_cancel₀ hRne, one_mul, one_mul]
      rw [heq] at h1
      exact h1
    have hnum : HasDerivAt (fun t => -B t + Real.sqrt (D t)) (-(b₀ * w) + Real.tan θ₀ * w ^ 2 * R₀) 0 :=
      hB_d.neg.add hsqrt
    have hdiv := hnum.div hA_d (by rw [hA0]; exact one_ne_zero)
    convert hdiv using 1
    rw [hA0, hB0, hD0, Real.sqrt_sq (le_of_lt hR₀)]
    dsimp only [ρt', w]
    field_simp [ne_of_gt hR₀]; ring
  -- Uniform Lipschitz bound for `ρt t ω` near `t = 0`.
  have hρt_lip : ∃ δ > 0, ∃ L > 0, ∀ t, |t| < δ → ∀ ω,
      R₀ / 2 ≤ ρt t ω ∧ ρt t ω ≤ 2 * R₀ ∧ |ρt t ω - R₀| ≤ L * |t| :=
    ρt_lip_bound i₀ hc₀ hR₀ hR₀2
  have hρt_meas : ∀ t, Measurable (ρt t) := fun t => by
    dsimp only [ρt]
    have hA_m : Measurable (fun ω : Metric.sphere (0 : Euc n) 1 =>
        (c₀ / Real.cos (θ₀ + t)) ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2)) :=
      ((continuous_const.mul (hω_coord_cont.pow 2)).add (continuous_const.sub (hω_coord_cont.pow 2))).measurable
    have hB_m : Measurable (fun ω : Metric.sphere (0 : Euc n) 1 =>
        (c₀ / Real.cos (θ₀ + t) ^ 2) * (Real.sin (θ₀ + t) * b₀ - s₀ * b₀) * ((ω : Euc n) i₀)) :=
      (continuous_const.mul hω_coord_cont).measurable
    exact (hB_m.neg.add (Real.continuous_sqrt.measurable.comp
      ((hB_m.pow_const 2).add (hA_m.mul measurable_const)))).div hA_m
  have hderiv_cut_t := hasDerivAt_polar_cutoff hn hC'_poly hC'_ne hR₀ ρt ρt' hρt0 hρt_deriv hρt_lip hρt_meas
  have hcos_d0 : HasDerivAt (fun t => c₀ / Real.cos (θ₀ + t)) (Real.tan θ₀) 0 := by
    have hcos_d : HasDerivAt (fun t => Real.cos (θ₀ + t)) (-s₀) 0 := by
      have h1 := (Real.hasDerivAt_cos (θ₀ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₀)
      rw [add_zero, mul_one] at h1
      exact h1
    have h1 := (hasDerivAt_const (0 : ℝ) c₀).div hcos_d (by simpa [c₀] using hcos0_ne)
    convert h1 using 1
    simp only [add_zero, Real.tan_eq_sin_div_cos]; dsimp only [c₀, s₀]; field_simp [hcos0_ne]; ring
  let polarFn : ℝ → ℝ := fun t =>
    ∫ ω : Metric.sphere (0 : Euc n) 1,
      (∫ r in Ioc (0 : ℝ) (ρt t ω), C'.indicator (fun _ => r ^ (n - 1)) (r • (ω : Euc n)))
      ∂((volume : Measure (Euc n)).toSphere)
  have hpolar0 : polarFn 0 = (volume (C' ∩ Metric.closedBall (0 : Euc n) R₀)).toReal := by
    have hC₀_0 : ((s₀ * b₀ - s₀ * b₀) / c₀) ^ 2 + b₀ ^ 2 < 1 := by
      simp only [sub_self, zero_div, zero_pow two_ne_zero, zero_add]
      nlinarith [sq_abs b₀, abs_nonneg b₀]
    have h1 := htilt_polar θ₀ b₀ hc₀ hC₀_0
    dsimp only at h1
    rw [div_self (ne_of_gt hc₀), one_mul] at h1
    have h2 : tiltVol (by omega) K θ₀ b₀ = (volume (C' ∩ Metric.closedBall (0 : Euc n) R₀)).toReal := by
      dsimp only [tiltVol]; rw [hU_eq]
    rw [← h2, h1]
    dsimp only [polarFn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    congr 2
    rw [hρt0 ω]
    have hA1 : 1 ^ 2 * ((ω : Euc n) i₀) ^ 2 + (1 - ((ω : Euc n) i₀) ^ 2) = 1 := by ring
    dsimp only [c₀, s₀]
    simp only [sub_self, mul_zero, zero_mul, zero_div, zero_pow two_ne_zero, zero_add, neg_zero,
      hA1, one_mul, div_one, hR₀2.symm, Real.sqrt_sq (le_of_lt hR₀)]
  have hprod_deriv := hcos_d0.mul hderiv_cut_t
  rw [add_zero, div_self (ne_of_gt hc₀), one_mul] at hprod_deriv
  have hev_t : ∀ᶠ t in nhds (0 : ℝ),
      tiltVol (by omega) K (θ₀ + t) b₀ = (c₀ / Real.cos (θ₀ + t)) * polarFn t := by
    have hcos_cont : ContinuousAt (fun t => Real.cos (θ₀ + t)) 0 := by fun_prop
    have hC₀_cont : ContinuousAt (fun t => ((Real.sin (θ₀ + t) * b₀ - s₀ * b₀) / Real.cos (θ₀ + t)) ^ 2 + b₀ ^ 2) 0 := by
      refine ContinuousAt.add (ContinuousAt.pow ?_ 2) continuousAt_const
      exact ContinuousAt.div (by fun_prop) hcos_cont (by simpa [c₀] using ne_of_gt hc₀)
    have hC₀_0 : ((Real.sin (θ₀ + 0) * b₀ - s₀ * b₀) / Real.cos (θ₀ + 0)) ^ 2 + b₀ ^ 2 < 1 := by
      dsimp only [c₀, s₀]
      simp only [add_zero, sub_self, zero_div, zero_pow two_ne_zero, zero_add]
      nlinarith [sq_abs b₀, abs_nonneg b₀]
    filter_upwards [hcos_cont.eventually (Ioi_mem_nhds (by simpa [c₀] using hc₀)),
      hC₀_cont.eventually (Iio_mem_nhds hC₀_0)] with t hct hC₀t
    exact htilt_polar (θ₀ + t) b₀ hct hC₀t
  have hderiv_shift : HasDerivAt (fun t => tiltVol (by omega) K (θ₀ + t) b₀)
      (Real.tan θ₀ * polarFn 0 +
        R₀ ^ (n - 1) * ∫ ω in SD, ρt' ω ∂((volume : Measure (Euc n)).toSphere)) 0 :=
    hprod_deriv.congr_of_eventuallyEq hev_t
  let dθ : ℝ := Real.tan θ₀ * (volume (C' ∩ Metric.closedBall (0 : Euc n) R₀)).toReal +
    R₀ ^ (n - 1) * ∫ ω in SD, ρt' ω ∂((volume : Measure (Euc n)).toSphere)
  have hderiv_at_θ₀ : HasDerivAt (fun θ => tiltVol (by omega) K θ b₀) dθ θ₀ := by
    have hsub_d : HasDerivAt (fun θ : ℝ => θ - θ₀) 1 θ₀ := by
      simpa using (hasDerivAt_id θ₀).sub_const θ₀
    have hcomp : HasDerivAt ((fun t : ℝ => tiltVol (by omega) K (θ₀ + t) b₀) ∘ (fun θ : ℝ => θ - θ₀))
        (dθ * 1) θ₀ :=
      HasDerivAt.comp θ₀ (by dsimp only [dθ]; rw [sub_self, ← hpolar0]; exact hderiv_shift) hsub_d
    have hfun : (fun t => tiltVol (by omega) K (θ₀ + t) b₀) ∘ (fun θ => θ - θ₀) =
        fun θ => tiltVol (by omega) K θ b₀ := by ext θ; simp
    rw [hfun, mul_one] at hcomp
    exact hcomp
  -- Step C: Show `0 ≤ dθ` using `hdb_zero` + `prekopa_sphere_second_moment`!
  refine ⟨dθ, ?_, hderiv_at_θ₀⟩
  have htan_nn : 0 ≤ Real.tan θ₀ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ₀.1 (le_of_lt hθ₀.2)
  have hrew_ρt' : R₀ ^ (n - 1) * ∫ ω in SD, ρt' ω ∂((volume : Measure (Euc n)).toSphere) =
      -(R₀ ^ (n - 2) * ∫ ω in SD, (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀)
        ∂((volume : Measure (Euc n)).toSphere)) := by
    have hfn : (fun ω : Metric.sphere (0 : Euc n) 1 => ρt' ω) =
        fun (ω : Metric.sphere (0 : Euc n) 1) =>
          (-R₀⁻¹) * ((R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀)) := by
      ext ω; dsimp only [ρt']; ring
    rw [hfn, integral_const_mul]
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, pow_succ]
    set X := ∫ ω in SD, (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀)
      ∂((volume : Measure (Euc n)).toSphere)
    calc
      R₀ ^ (n - 2) * R₀ * (-R₀⁻¹ * X) = -(R₀ ^ (n - 2) * X) * (R₀ * R₀⁻¹) := by ring
      _ = -(R₀ ^ (n - 2) * X) := by rw [mul_inv_cancel₀ (ne_of_gt hR₀), mul_one]
  dsimp only [dθ]
  rw [hrew_ρt']
  let μS := (volume : Measure (Euc n)).toSphere
  by_cases hSD0 : μS SD = 0
  · have hint0 : ∫ ω in SD, (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS = 0 := by
      rw [Measure.restrict_eq_zero.mpr hSD0, integral_zero_measure]
    rw [hint0, mul_zero, neg_zero, add_zero]
    exact mul_nonneg htan_nn ENNReal.toReal_nonneg
  · have hSD_pos : 0 < (μS SD).toReal :=
      ENNReal.toReal_pos hSD0 (measure_ne_top μS SD)
    let ubar : ℝ := (μS SD).toReal⁻¹ * ∫ ω in SD, (R₀ * (ω : Euc n) i₀) ∂μS
    have hSD_meas : MeasurableSet SD := by
      have hcont : Continuous (fun ω : Metric.sphere (0 : Euc n) 1 => R₀ • (ω : Euc n)) :=
        continuous_subtype_val.const_smul R₀
      exact (isOpen_interior.preimage hcont).measurableSet
    have hint_u : IntegrableOn (fun ω : Metric.sphere (0 : Euc n) 1 => R₀ * (ω : Euc n) i₀) SD μS :=
      (continuous_const.mul hω_coord_cont).continuousOn.integrableOn_compact isCompact_univ |>.mono_set (subset_univ SD)
    have hint_u2 : IntegrableOn (fun ω : Metric.sphere (0 : Euc n) 1 => (R₀ * (ω : Euc n) i₀) ^ 2) SD μS :=
      ((continuous_const.mul hω_coord_cont).pow 2).continuousOn.integrableOn_compact isCompact_univ |>.mono_set (subset_univ SD)
    have hb₀_eq : b₀ = -Real.tan θ₀ * ubar := by
      have h1 : ∫ ω in SD, (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS =
          Real.tan θ₀ * (∫ ω in SD, R₀ * (ω : Euc n) i₀ ∂μS) + (μS SD).toReal * b₀ := by
        rw [integral_add (hint_u.const_mul (Real.tan θ₀))
          (integrableOn_const (C := b₀) (hs := measure_ne_top μS SD)),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      have h0 : Real.tan θ₀ * (∫ ω in SD, R₀ * (ω : Euc n) i₀ ∂μS) + (μS SD).toReal * b₀ = 0 := by
        rw [← h1]; exact hdb_zero
      have hne : (μS SD).toReal ≠ 0 := ne_of_gt hSD_pos
      dsimp only [ubar]; field_simp [hne]; linarith
    let U := C' ∩ Metric.closedBall (0 : Euc n) R₀
    let mU : Euc n := ((volume U).toReal)⁻¹ • ∫ x in U, x
    let c : ℝ := mU i₀
    have hint_sub : ∀ k : ℝ,
        IntegrableOn (fun ω : Metric.sphere (0 : Euc n) 1 =>
          (R₀ * (ω : Euc n) i₀) ^ 2 - k * (R₀ * (ω : Euc n) i₀)) SD μS := fun k =>
      hint_u2.sub (hint_u.const_mul k)
    let I1 : ℝ := ∫ ω in SD, R₀ * (ω : Euc n) i₀ ∂μS
    let I2 : ℝ := ∫ ω in SD, (R₀ * (ω : Euc n) i₀) ^ 2 ∂μS
    have hquad_int : ∀ a : ℝ,
        ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - a) ^ 2 ∂μS =
        I2 - 2 * a * I1 + a ^ 2 * (μS SD).toReal := fun a => by
      have hexp : (fun ω : Metric.sphere (0 : Euc n) 1 => (R₀ * (ω : Euc n) i₀ - a) ^ 2) =
          fun (ω : Metric.sphere (0 : Euc n) 1) =>
            ((R₀ * (ω : Euc n) i₀) ^ 2 - (2 * a) * (R₀ * (ω : Euc n) i₀)) + a ^ 2 := by
        ext ω; ring
      rw [hexp, integral_add (hint_sub (2 * a)) (integrableOn_const (hs := measure_ne_top μS SD)),
        integral_sub hint_u2 (hint_u.const_mul (2 * a)),
        integral_const_mul (2 * a), setIntegral_const, smul_eq_mul, Measure.real]
      dsimp only [I1, I2]; ring
    have hubar_mul : ubar * (μS SD).toReal = I1 := by
      dsimp only [ubar, I1]; field_simp [ne_of_gt hSD_pos]
    have hvar_le :
        ∫ ω in SD, (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS ≤
        Real.tan θ₀ * ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS := by
      have hlhs_eq :
          ∫ ω in SD, (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS =
          Real.tan θ₀ * ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - ubar) ^ 2 ∂μS := by
        have h1 : (fun ω : Metric.sphere (0 : Euc n) 1 =>
            (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀)) =
            fun (ω : Metric.sphere (0 : Euc n) 1) =>
              Real.tan θ₀ * ((R₀ * (ω : Euc n) i₀) ^ 2 - ubar * (R₀ * (ω : Euc n) i₀)) := by
          ext ω; rw [hb₀_eq]; ring
        rw [h1, integral_const_mul]
        congr 1
        rw [hquad_int ubar, integral_sub hint_u2 (hint_u.const_mul ubar), integral_const_mul ubar]
        change I2 - ubar * I1 = I2 - 2 * ubar * I1 + ubar ^ 2 * (μS SD).toReal
        linear_combination -ubar * hubar_mul
      rw [hlhs_eq]
      refine mul_le_mul_of_nonneg_left ?_ htan_nn
      have hdiff_eq :
          (∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS) -
          (∫ ω in SD, (R₀ * (ω : Euc n) i₀ - ubar) ^ 2 ∂μS) = (ubar - c) ^ 2 * (μS SD).toReal := by
        rw [hquad_int c, hquad_int ubar]
        linear_combination -2 * (ubar - c) * hubar_mul
      linarith [mul_nonneg (sq_nonneg (ubar - c)) (le_of_lt hSD_pos)]
    have hprek := prekopa_sphere_second_moment hn hC'_poly hR₀ hU_pos he₀_norm
    have hinner_eq : ∀ ω : Metric.sphere (0 : Euc n) 1,
        (inner ℝ (R₀ • (ω : Euc n) - mU) e₀) ^ 2 = (R₀ * (ω : Euc n) i₀ - c) ^ 2 := by
      intro ω
      rw [he₀_inner]
      simp [c]
    have hprek' : R₀ ^ (n - 2) * ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS ≤ (volume U).toReal := by
      have hcongr : ∫ ω in SD, (inner ℝ (R₀ • (ω : Euc n) - mU) e₀) ^ 2 ∂μS =
          ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS :=
        setIntegral_congr_fun hSD_meas fun ω _ => hinner_eq ω
      rw [← hcongr]; exact hprek
    have hbound : R₀ ^ (n - 2) * ∫ ω in SD,
        (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS ≤
        Real.tan θ₀ * (volume U).toReal := by
      calc
        R₀ ^ (n - 2) * ∫ ω in SD,
            (R₀ * (ω : Euc n) i₀) * (Real.tan θ₀ * (R₀ * (ω : Euc n) i₀) + b₀) ∂μS
          ≤ R₀ ^ (n - 2) * (Real.tan θ₀ * ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS) :=
            mul_le_mul_of_nonneg_left hvar_le (pow_nonneg (le_of_lt hR₀) _)
        _ = Real.tan θ₀ * (R₀ ^ (n - 2) * ∫ ω in SD, (R₀ * (ω : Euc n) i₀ - c) ^ 2 ∂μS) := by ring
        _ ≤ Real.tan θ₀ * (volume U).toReal := mul_le_mul_of_nonneg_left hprek' htan_nn
    linarith

/-- **One-Angle Cylinder Tilting Monotonicity (`graph_capacity.tex:69–108`)**:
For every `n ≥ 1`, every closed convex polyhedron `K ⊆ Euc n`, and every `θ ∈ [0, π/2]`:
`tiltMax K 0 ≤ tiltMax K θ`. -/
theorem cylinder_tilt_one_angle {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Euc n)} (hK : IsPolyhedron K)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    tiltMax hn K 0 ≤ tiltMax hn K θ := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [tiltMax_zero_eq]
    by_cases h0 : (volume (K ∩ Metric.closedBall (0 : Euc 1) 1)).toReal = 0
    · rw [h0]
      exact le_trans ENNReal.toReal_nonneg (le_csSup (bddAbove_tiltMax le_rfl K θ) ⟨0, by norm_num, rfl⟩)
    · have hpos : 0 < (volume (K ∩ Metric.closedBall (0 : Euc 1) 1)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      let e1 : ℝ ≃ₗᵢ[ℝ] Euc 1 :=
        { toLinearEquiv :=
            { toFun := fun t => WithLp.toLp 2 fun _ : Fin 1 => t
              invFun := fun u => u 0
              map_add' := fun _ _ => by ext i; fin_cases i; rfl
              map_smul' := fun _ _ => by ext i; fin_cases i; rfl
              left_inv := fun _ => rfl
              right_inv := fun u => by ext i; fin_cases i; rfl }
          norm_map' := fun t => by
            dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
            have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => t)‖ ^ 2 = |t| ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp
            rw [Real.norm_eq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => t)), abs_nonneg t] }
      let S : Set ℝ := e1 ⁻¹' (K ∩ Metric.closedBall (0 : Euc 1) 1)
      have hS_compact : IsCompact S :=
        e1.toHomeomorph.isCompact_preimage.mpr ((isCompact_closedBall (0 : Euc 1) 1).inter_left hK.isClosed)
      have hS_conv : Convex ℝ S :=
        (hK.convex.inter (convex_closedBall _ _)).linear_preimage e1.toLinearEquiv.toLinearMap
      have hS_ne : S.Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        have hemp : K ∩ Metric.closedBall (0 : Euc 1) 1 = ∅ := by
          ext u; simp only [mem_empty_iff_false, iff_false]
          intro hu
          have hmem : e1.symm u ∈ S := by
            change e1 (e1.symm u) ∈ K ∩ Metric.closedBall (0 : Euc 1) 1
            rw [e1.apply_symm_apply]; exact hu
          rw [h] at hmem; exact hmem
        simp [hemp] at hpos
      let α : ℝ := sInf S
      let β : ℝ := sSup S
      have hα_mem : α ∈ S := hS_compact.isClosed.csInf_mem hS_ne hS_compact.bddBelow
      have hβ_mem : β ∈ S := hS_compact.isClosed.csSup_mem hS_ne hS_compact.bddAbove
      have hαβ : α ≤ β := csInf_le hS_compact.bddBelow hβ_mem
      have hα_bd : -1 ≤ α ∧ α ≤ 1 := by
        have h : ‖e1 α‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hα_mem.2
        rw [e1.norm_map, Real.norm_eq_abs] at h; exact abs_le.mp h
      have hβ_bd : -1 ≤ β ∧ β ≤ 1 := by
        have h : ‖e1 β‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hβ_mem.2
        rw [e1.norm_map, Real.norm_eq_abs] at h; exact abs_le.mp h
      have hS_sub : S ⊆ Icc α β := fun t ht =>
        ⟨csInf_le hS_compact.bddBelow ht, le_csSup hS_compact.bddAbove ht⟩
      have hIcc_sub : Icc α β ⊆ S := fun t ht => by
        rcases eq_or_lt_of_le hαβ with heq | hlt
        · have : t = α := le_antisymm (heq ▸ ht.2) ht.1; rwa [this]
        · let s := (t - α) / (β - α)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le
          have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 α)
          have ht_eq : (1 - s) • α + s • β = t := by
            simp only [smul_eq_mul, s]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          rw [← ht_eq]
          exact hS_conv hα_mem hβ_mem (sub_nonneg.mpr hs1) hs0 (by ring)
      let m : ℝ := (α + β) / 2
      let L : ℝ := (β - α) / 2
      have hL0 : 0 ≤ L := by dsimp only [L]; linarith
      have hmL_le1 : |m| + L ≤ 1 := by
        have hm : |m| ≤ 1 - L := abs_le.mpr ⟨by dsimp only [m, L]; linarith, by dsimp only [m, L]; linarith⟩
        linarith
      let b : ℝ := -Real.sin θ * m
      have hb_mem : b ∈ Icc (-1 : ℝ) 1 := by
        have hsin1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hm1 : |m| ≤ 1 := by linarith
        have habs : |b| ≤ 1 := by
          dsimp only [b]; rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (Real.sin θ), abs_nonneg m]
        exact abs_le.mp habs
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
      have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hsub_tilt : Icc (Real.cos θ * m - L) (Real.cos θ * m + L) ⊆
          e1 ⁻¹' tiltSlice le_rfl K θ b := by
        intro t ht
        let δ := t - Real.cos θ * m
        have hδ : |δ| ≤ L := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht_eq : t = Real.cos θ * m + δ := by dsimp only [δ]; ring
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have h1 : ‖e1 t‖ ^ 2 + b ^ 2 ≤ 1 := by
          rw [e1.norm_map, Real.norm_eq_abs, sq_abs, ht_eq]
          have hcalc : (Real.cos θ * m + δ) ^ 2 + b ^ 2 =
              m ^ 2 + 2 * Real.cos θ * m * δ + δ ^ 2 := by
            dsimp only [b]; linear_combination m ^ 2 * hsc
          rw [hcalc]
          have hmid : 2 * Real.cos θ * m * δ ≤ 2 * |m| * L := by
            have hcs : |2 * Real.cos θ * m * δ| ≤ 2 * |m| * L := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hcos_nn]
              have h1' : Real.cos θ * |m| ≤ 1 * |m| := mul_le_mul_of_nonneg_right hcos_le1 (abs_nonneg m)
              nlinarith [abs_nonneg m, abs_nonneg δ]
            exact le_trans (le_abs_self _) hcs
          have hδ2 : δ ^ 2 ≤ L ^ 2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ 2
          have hsq1 : (|m| + L) ^ 2 ≤ 1 := by nlinarith [abs_nonneg m, hL0, hmL_le1]
          nlinarith [sq_abs m, hsq1, hmid, hδ2]
        have h2 : Real.cos θ * t - Real.sin θ * b ∈ Icc α β := by
          have heq : Real.cos θ * t - Real.sin θ * b = m + Real.cos θ * δ := by
            rw [ht_eq]; dsimp only [b]; linear_combination m * hsc
          rw [heq]
          have hbd : |Real.cos θ * δ| ≤ L := by
            rw [abs_mul, abs_of_nonneg hcos_nn]; nlinarith [abs_nonneg δ]
          have hbd1 := (abs_le.mp hbd).1
          have hbd2 := (abs_le.mp hbd).2
          dsimp only [m, L] at hbd1 hbd2 ⊢
          constructor <;> linarith
        refine ⟨h1, ?_⟩
        have hmemS := hIcc_sub h2
        have hvec : (WithLp.toLp 2 fun j : Fin 1 =>
            if j = ⟨0, by omega⟩ then Real.cos θ * (e1 t) ⟨0, by omega⟩ - Real.sin θ * b else (e1 t) j) =
            e1 (Real.cos θ * t - Real.sin θ * b) := by
          ext j; fin_cases j; rfl
        rw [hvec]; exact hmemS.1
      have hmp1 : MeasurePreserving e1 volume volume := e1.measurePreserving
      have hvol_lhs : volume (K ∩ Metric.closedBall (0 : Euc 1) 1) = volume S :=
        (hmp1.measure_preimage (hK.isClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet).symm
      have hvol_rhs : volume (tiltSlice le_rfl K θ b) = volume (e1 ⁻¹' tiltSlice le_rfl K θ b) := by
        have hmeas : MeasurableSet (tiltSlice le_rfl K θ b) :=
          (isClosed_le ((continuous_norm.pow 2).add continuous_const) continuous_const).measurableSet.inter
            (hK.isClosed.measurableSet.preimage (by
              have : Continuous (fun u : Euc 1 => WithLp.toLp 2 fun j : Fin 1 =>
                  if j = ⟨0, by omega⟩ then Real.cos θ * u ⟨0, by omega⟩ - Real.sin θ * b else u j) := by
                refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
                by_cases hj : j = ⟨0, by omega⟩
                · simp only [hj, ↓reduceIte]
                  exact (continuous_const.mul ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _))).sub continuous_const
                · simp only [hj, ↓reduceIte]
                  exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
              exact this.measurable))
        exact (hmp1.measure_preimage hmeas.nullMeasurableSet).symm
      have hvol_le : volume S ≤ volume (e1 ⁻¹' tiltSlice le_rfl K θ b) := by
        calc
          volume S ≤ volume (Icc α β) := measure_mono hS_sub
          _ = ENNReal.ofReal (β - α) := Real.volume_Icc
          _ = ENNReal.ofReal ((Real.cos θ * m + L) - (Real.cos θ * m - L)) := by
              congr 1; dsimp only [L]; ring
          _ = volume (Icc (Real.cos θ * m - L) (Real.cos θ * m + L)) := Real.volume_Icc.symm
          _ ≤ volume (e1 ⁻¹' tiltSlice le_rfl K θ b) := measure_mono hsub_tilt
      have hfin_rhs : volume (tiltSlice le_rfl K θ b) ≠ ⊤ := by
        have hsubB : tiltSlice le_rfl K θ b ⊆ Metric.closedBall (0 : Euc 1) 1 := fun u hu => by
          simp only [Metric.mem_closedBall, dist_zero_right]; nlinarith [hu.1, sq_nonneg b, norm_nonneg u]
        exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubB) (isCompact_closedBall (0 : Euc 1) 1).measure_lt_top)
      have hto : (volume (K ∩ Metric.closedBall (0 : Euc 1) 1)).toReal ≤ tiltVol le_rfl K θ b := by
        dsimp only [tiltVol]; rw [hvol_lhs, hvol_rhs]
        exact ENNReal.toReal_mono (hvol_rhs ▸ hfin_rhs) hvol_le
      exact le_trans hto (le_csSup (bddAbove_tiltMax le_rfl K θ) ⟨b, hb_mem, rfl⟩)
  · have hn2 : 2 ≤ n := by omega
    have hlt_pi2 : ∀ a : ℝ, 0 ≤ a → a < Real.pi / 2 → tiltMax hn K 0 ≤ tiltMax hn K a := by
      intro a ha0 ha1
      suffices hε : ∀ ε : ℝ, 0 < ε → tiltMax hn K 0 ≤ tiltMax hn K a + ε * a by
        by_contra hgt; push Not at hgt
        rcases eq_or_lt_of_le ha0 with rfl | ha_pos
        · exact lt_irrefl _ hgt
        · have := hε ((tiltMax hn K 0 - tiltMax hn K a) / (2 * a)) (by positivity)
          have hmul : (tiltMax hn K 0 - tiltMax hn K a) / (2 * a) * a =
              (tiltMax hn K 0 - tiltMax hn K a) / 2 := by field_simp [ne_of_gt ha_pos]
          linarith
      intro ε hε
      let h : ℝ → ℝ := fun t => tiltMax hn K t + ε * t
      have hh_cont : ContinuousOn h (Icc 0 a) :=
        (tiltMax_continuousOn hn2 hK ha0 ha1).add (continuous_const.mul continuous_id).continuousOn
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha0) hh_cont
      by_contra hgt; push Not at hgt
      have ht₀_lt : t₀ < a := by
        by_contra hge; push Not at hge
        have heq : t₀ = a := le_antisymm ht₀_mem.2 hge
        have h0le : h 0 ≤ h t₀ := ht₀_max (⟨le_rfl, ha0⟩ : (0 : ℝ) ∈ Icc 0 a)
        rw [heq] at h0le; dsimp only [h] at h0le; linarith
      obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := tiltMax_attained hn2 hK ⟨ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 ha1⟩
      by_cases hM0 : tiltVol hn K t₀ b₀ = 0
      · have ha_le : h a ≤ h t₀ := ht₀_max (⟨ha0, le_rfl⟩ : a ∈ Icc 0 a)
        dsimp only [h] at ha_le
        have hMa_nn : 0 ≤ tiltMax hn K a :=
          le_trans ENNReal.toReal_nonneg (le_csSup (bddAbove_tiltMax hn K a) ⟨0, by norm_num, rfl⟩)
        nlinarith [hb₀_eq]
      · have hpos : 0 < tiltVol hn K t₀ b₀ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM0)
        obtain ⟨dθ, hdθ_nn, hdθ⟩ :=
          deriv_theta_nonneg_at_max hn2 hK ⟨ht₀_mem.1, lt_of_le_of_lt ht₀_mem.2 ha1⟩ hb₀_mem hb₀_eq hpos
        have hlin : HasDerivAt (fun t : ℝ => ε * t) ε t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul ε
        have htot : HasDerivAt (fun t => tiltVol hn K t b₀ + ε * t) (dθ + ε) t₀ :=
          hdθ.add hlin
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp htot
        have hslope_pos : Filter.Tendsto
            (fun u => u⁻¹ • ((tiltVol hn K (t₀ + u) b₀ + ε * (t₀ + u)) - (tiltVol hn K t₀ b₀ + ε * t₀)))
            (nhdsWithin 0 (Ioi 0)) (nhds (dθ + ε)) :=
          hslope.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
        have hnonpos : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0),
            u⁻¹ • ((tiltVol hn K (t₀ + u) b₀ + ε * (t₀ + u)) - (tiltVol hn K t₀ b₀ + ε * t₀)) ≤ 0 := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds (sub_pos.mpr ht₀_lt))] with u hu_pos hu_lt
          have hu0 : 0 < u := hu_pos
          have hmem : t₀ + u ∈ Icc (0 : ℝ) a := ⟨by linarith [ht₀_mem.1], by linarith⟩
          have hle_max : h (t₀ + u) ≤ h t₀ := ht₀_max hmem
          have hvol_le : tiltVol hn K (t₀ + u) b₀ ≤ tiltMax hn K (t₀ + u) :=
            le_csSup (bddAbove_tiltMax hn K (t₀ + u)) ⟨b₀, hb₀_mem, rfl⟩
          dsimp only [h] at hle_max
          rw [smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hu0)) (by linarith)
        have : Filter.NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
        have hle0 := le_of_tendsto hslope_pos hnonpos
        linarith
    rcases lt_or_eq_of_le hθ1 with hlt | rfl
    · exact hlt_pi2 θ hθ0 hlt
    · -- Subcase 2: `θ = π / 2` via compactness of `[-1, 1]` and Reverse Fatou on `B^n`!
      let θseq : ℕ → ℝ := fun k => (Real.pi / 2) * (1 - 1 / ((k : ℝ) + 2))
      have hθseq_mem : ∀ k : ℕ, θseq k ∈ Ico (0 : ℝ) (Real.pi / 2) := fun k => by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
        have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        dsimp only [θseq]
        exact ⟨mul_nonneg (by positivity) (by linarith), by nlinarith [Real.pi_pos]⟩
      have hθseq_lim : Filter.Tendsto θseq Filter.atTop (nhds (Real.pi / 2)) := by
        have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have h2 := (tendsto_const_nhds (x := Real.pi / 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa [θseq] using h2
      let bseq : ℕ → ℝ := fun k => Classical.choose (tiltMax_attained hn2 hK (hθseq_mem k))
      have hbseq_mem : ∀ k : ℕ, bseq k ∈ Icc (-1 : ℝ) 1 :=
        fun k => (Classical.choose_spec (tiltMax_attained hn2 hK (hθseq_mem k))).1
      have hbseq_eq : ∀ k : ℕ, tiltVol hn K (θseq k) (bseq k) = tiltMax hn K (θseq k) :=
        fun k => (Classical.choose_spec (tiltMax_attained hn2 hK (hθseq_mem k))).2
      obtain ⟨bstar, hbstar_mem, φ, hφ_mono, hb_lim⟩ :=
        isCompact_Icc.tendsto_subseq hbseq_mem
      have hθ_sub_lim : Filter.Tendsto (θseq ∘ φ) Filter.atTop (nhds (Real.pi / 2)) :=
        hθseq_lim.comp hφ_mono.tendsto_atTop
      let B : Set (Euc n) := Metric.closedBall (0 : Euc n) 1
      let Sseq : ℕ → Set (Euc n) := fun k => tiltSlice hn K (θseq (φ k)) (bseq (φ k))
      let Sstar : Set (Euc n) := tiltSlice hn K (Real.pi / 2) bstar
      have hS_sub : ∀ k, Sseq k ⊆ B := fun k u hu => by
        simp only [B, Metric.mem_closedBall, dist_zero_right]
        nlinarith [hu.1, sq_nonneg (bseq (φ k)), norm_nonneg u]
      have hSstar_sub : Sstar ⊆ B := fun u hu => by
        simp only [B, Metric.mem_closedBall, dist_zero_right]
        nlinarith [hu.1, sq_nonneg bstar, norm_nonneg u]
      have hS_meas : ∀ k, MeasurableSet (Sseq k) := fun k =>
        (isClosed_le ((continuous_norm.pow 2).add continuous_const) continuous_const).measurableSet.inter
          (hK.isClosed.measurableSet.preimage (by
            have : Continuous (fun u : Euc n => WithLp.toLp 2 fun j : Fin n =>
                if j = ⟨0, by omega⟩ then Real.cos (θseq (φ k)) * u ⟨0, by omega⟩ - Real.sin (θseq (φ k)) * bseq (φ k)
                else u j) := by
              refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
              by_cases hj : j = ⟨0, by omega⟩
              · simp only [hj, ↓reduceIte]
                exact (continuous_const.mul ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _))).sub continuous_const
              · simp only [hj, ↓reduceIte]
                exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
            exact this.measurable))
      have hSstar_meas : MeasurableSet Sstar :=
        (isClosed_le ((continuous_norm.pow 2).add continuous_const) continuous_const).measurableSet.inter
          (hK.isClosed.measurableSet.preimage (by
            have : Continuous (fun u : Euc n => WithLp.toLp 2 fun j : Fin n =>
                if j = ⟨0, by omega⟩ then Real.cos (Real.pi / 2) * u ⟨0, by omega⟩ - Real.sin (Real.pi / 2) * bstar
                else u j) := by
              refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
              by_cases hj : j = ⟨0, by omega⟩
              · simp only [hj, ↓reduceIte]
                exact (continuous_const.mul ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _))).sub continuous_const
              · simp only [hj, ↓reduceIte]
                exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
            exact this.measurable))
      have hcompl_ev : ∀ u ∈ B, u ∉ Sstar → ∀ᶠ k in Filter.atTop, u ∉ Sseq k := by
        intro u _ hu_not
        by_contra hnot
        rw [Filter.not_eventually] at hnot
        have hfreq : ∃ᶠ k in Filter.atTop, u ∈ Sseq k := hnot.mono fun _ h => by simpa using h
        apply hu_not
        have hnorm_lim : Filter.Tendsto (fun k => ‖u‖ ^ 2 + (bseq (φ k)) ^ 2) Filter.atTop
            (nhds (‖u‖ ^ 2 + bstar ^ 2)) :=
          tendsto_const_nhds.add (hb_lim.pow 2)
        have h1 : ‖u‖ ^ 2 + bstar ^ 2 ≤ 1 :=
          le_of_tendsto_of_frequently hnorm_lim (hfreq.mono fun _ hk => hk.1)
        have hvec_lim : Filter.Tendsto (fun k => WithLp.toLp 2 fun j : Fin n =>
            if j = ⟨0, by omega⟩ then Real.cos (θseq (φ k)) * u ⟨0, by omega⟩ - Real.sin (θseq (φ k)) * bseq (φ k)
            else u j) Filter.atTop
            (nhds (WithLp.toLp 2 fun j : Fin n =>
              if j = ⟨0, by omega⟩ then Real.cos (Real.pi / 2) * u ⟨0, by omega⟩ - Real.sin (Real.pi / 2) * bstar
              else u j)) := by
          refine ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).tendsto _).comp ?_
          rw [tendsto_pi_nhds]
          intro j
          by_cases hj : j = ⟨0, by omega⟩
          · simp only [hj, ↓reduceIte]
            exact ((Real.continuous_cos.tendsto _ |>.comp hθ_sub_lim).mul tendsto_const_nhds).sub
              ((Real.continuous_sin.tendsto _ |>.comp hθ_sub_lim).mul hb_lim)
          · simp only [hj, ↓reduceIte]; exact tendsto_const_nhds
        have h2 := hK.isClosed.mem_of_frequently_of_tendsto (hfreq.mono fun _ hk => hk.2) hvec_lim
        exact ⟨h1, h2⟩
      have hfatou :
          ∫⁻ u, Filter.liminf (fun k : ℕ => (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u) Filter.atTop ≤
          Filter.liminf (fun k : ℕ => ∫⁻ u, (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u) Filter.atTop :=
        MeasureTheory.lintegral_liminf_le
          (fun k => measurable_const.indicator (Metric.isClosed_closedBall.measurableSet.diff (hS_meas k)))
      have hpt_le : (B \ Sstar).indicator (fun _ => (1 : ℝ≥0∞)) ≤
          fun u => Filter.liminf (fun k => (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u) Filter.atTop := by
        intro u
        by_cases hu : u ∈ B \ Sstar
        · rw [indicator_of_mem hu]
          have hev1 : ∀ᶠ k in Filter.atTop, (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u = 1 :=
            (hcompl_ev u hu.1 hu.2).mono fun k hk =>
              indicator_of_mem (s := B \ Sseq k) ⟨hu.1, hk⟩ (fun _ => (1 : ℝ≥0∞))
          dsimp only
          rw [Filter.liminf_congr hev1, Filter.liminf_const]
        · rw [indicator_of_notMem hu]; exact bot_le
      have hle1 : volume (B \ Sstar) ≤
          Filter.liminf (fun k => volume (B \ Sseq k)) Filter.atTop := by
        calc
          volume (B \ Sstar)
            = ∫⁻ u, (B \ Sstar).indicator (fun _ => (1 : ℝ≥0∞)) u :=
              (lintegral_indicator_one (Metric.isClosed_closedBall.measurableSet.diff hSstar_meas)).symm
          _ ≤ ∫⁻ u, Filter.liminf (fun k => (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u) Filter.atTop :=
              lintegral_mono hpt_le
          _ ≤ Filter.liminf (fun k => ∫⁻ u, (B \ Sseq k).indicator (fun _ => (1 : ℝ≥0∞)) u) Filter.atTop :=
              hfatou
          _ = Filter.liminf (fun k => volume (B \ Sseq k)) Filter.atTop := by
              congr 1; ext k
              exact lintegral_indicator_one (Metric.isClosed_closedBall.measurableSet.diff (hS_meas k))
      have hB_fin : volume B ≠ ⊤ := ne_of_lt (isCompact_closedBall (0 : Euc n) 1).measure_lt_top
      have hM0_nn : 0 ≤ tiltMax hn K 0 := by
        rw [tiltMax_zero_eq]; exact ENNReal.toReal_nonneg
      have hSk_ge : ∀ k, ENNReal.ofReal (tiltMax hn K 0) ≤ volume (Sseq k) := fun k => by
        have h1 : tiltMax hn K 0 ≤ tiltVol hn K (θseq (φ k)) (bseq (φ k)) := by
          rw [hbseq_eq (φ k)]
          exact hlt_pi2 (θseq (φ k)) (hθseq_mem (φ k)).1 (hθseq_mem (φ k)).2
        have hfin : volume (Sseq k) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (hS_sub k)) (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal h1
      have hdiff_le : ∀ k, volume (B \ Sseq k) ≤ volume B - ENNReal.ofReal (tiltMax hn K 0) := fun k => by
        have hfin : volume (Sseq k) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (hS_sub k)) (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)
        rw [measure_diff (hS_sub k) (hS_meas k).nullMeasurableSet hfin]
        exact tsub_le_tsub_left (hSk_ge k) (volume B)
      have hlim_le : volume (B \ Sstar) ≤ volume B - ENNReal.ofReal (tiltMax hn K 0) :=
        le_trans hle1 (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hdiff_le))
      have hSstar_fin : volume Sstar ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hSstar_sub) (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)
      rw [measure_diff hSstar_sub hSstar_meas.nullMeasurableSet hSstar_fin] at hlim_le
      have hvol_ge : ENNReal.ofReal (tiltMax hn K 0) ≤ volume Sstar := by
        have h1 := ENNReal.toReal_mono (ENNReal.sub_ne_top hB_fin) hlim_le
        rw [ENNReal.toReal_sub_of_le (measure_mono hSstar_sub) hB_fin,
          ENNReal.toReal_sub_of_le (le_trans (hSk_ge 0) (measure_mono (hS_sub 0))) hB_fin,
          ENNReal.toReal_ofReal hM0_nn] at h1
        rw [← ENNReal.ofReal_toReal hSstar_fin]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hto : tiltMax hn K 0 ≤ tiltVol hn K (Real.pi / 2) bstar := by
        have := ENNReal.toReal_mono hSstar_fin hvol_ge
        rwa [ENNReal.toReal_ofReal hM0_nn] at this
      exact le_trans hto (le_csSup (bddAbove_tiltMax hn K (Real.pi / 2)) ⟨bstar, hbstar_mem, rfl⟩)

end MSS251.CylinderTilting

/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# MSS251.Proofs.RayFourthPow

Elementary 1D ray estimates for the inverse radial profile proof of `m = 2` and `m = 4`
(`graph_capacity.tex:40–65`):
- `rayRadius_sq_lipschitz`: `ρ(t₂)² - ρ(t₁)² ≤ t₂ - t₁` (`m = 2`)
- `rayRadius_fourth_pow_second_diff_le`: `ρ(t + h)⁴ - 2 ρ(t)⁴ + ρ(t - h)⁴ ≤ 2 h²` (`m = 4`)

Proved completely algebraically + 1D MVT via monotonicity of the derivative of
`s ↦ s² - q_p(s)` where `q_p(s) = ((-p + √(p² + 4s)) / 2)⁴` for `s ≥ 0` and `0` for `s < 0`.
-/

open Set

namespace MSS251.RayFourthPow

/-! ### Part 1: Explicit 1D Comparison Function `q_p(s)` -/

/-- For `p ≥ 0`, `r_p(s) = (-p + √(p² + 4 s)) / 2` for `s ≥ 0` (the unique nonnegative solution
of `r² + p r = s`) and `0` for `s < 0`. -/
noncomputable def rp (p s : ℝ) : ℝ :=
  if 0 ≤ s then (-p + Real.sqrt (p ^ 2 + 4 * s)) / 2 else 0

/-- Fourth power `q_p(s) = (r_p(s))⁴`. -/
noncomputable def qp (p s : ℝ) : ℝ := (rp p s) ^ 4

lemma rp_nonneg {p : ℝ} (hp : 0 ≤ p) (s : ℝ) : 0 ≤ rp p s := by
  unfold rp
  split_ifs with hs
  · have h : p ≤ Real.sqrt (p ^ 2 + 4 * s) := by
      calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp).symm
      _ ≤ Real.sqrt (p ^ 2 + 4 * s) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · exact le_rfl

lemma rp_of_nonpos {p s : ℝ} (hp : 0 ≤ p) (hs : s ≤ 0) : rp p s = 0 := by
  unfold rp
  split_ifs with hs0
  · have h0 : s = 0 := le_antisymm hs hs0
    subst h0
    simp [Real.sqrt_sq hp]
  · rfl

lemma qp_of_nonpos {p s : ℝ} (hp : 0 ≤ p) (hs : s ≤ 0) : qp p s = 0 := by
  simp [qp, rp_of_nonpos hp hs]

lemma rp_sq_add_mul {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (rp p s) ^ 2 + p * rp p s = s := by
  unfold rp
  rw [if_pos hs]
  have hnn : 0 ≤ p ^ 2 + 4 * s := by positivity
  have hsq : Real.sqrt (p ^ 2 + 4 * s) ^ 2 = p ^ 2 + 4 * s := Real.sq_sqrt hnn
  nlinarith

lemma rp_of_eq {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    rp p (r ^ 2 + p * r) = r := by
  have hs : 0 ≤ r ^ 2 + p * r := by positivity
  unfold rp
  rw [if_pos hs]
  have harg : p ^ 2 + 4 * (r ^ 2 + p * r) = (p + 2 * r) ^ 2 := by ring
  rw [harg, Real.sqrt_sq (by linarith)]
  ring

lemma qp_of_eq {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    qp p (r ^ 2 + p * r) = r ^ 4 := by
  rw [qp, rp_of_eq hp hr]

lemma rp_mono {p : ℝ} (hp : 0 ≤ p) : Monotone (rp p) := by
  intro s₁ s₂ hle
  by_cases hs₁ : 0 ≤ s₁
  · have hs₂ : 0 ≤ s₂ := le_trans hs₁ hle
    unfold rp
    rw [if_pos hs₁, if_pos hs₂]
    have hsq : Real.sqrt (p ^ 2 + 4 * s₁) ≤ Real.sqrt (p ^ 2 + 4 * s₂) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [rp_of_nonpos hp (le_of_not_ge hs₁)]
    exact rp_nonneg hp s₂

lemma qp_mono {p : ℝ} (hp : 0 ≤ p) : Monotone (qp p) := fun _ _ hle =>
  pow_le_pow_left₀ (rp_nonneg hp _) (rp_mono hp hle) 4

private lemma two_rp_add_p_eq_sqrt {p s : ℝ} (hs : 0 ≤ s) :
    2 * rp p s + p = Real.sqrt (p ^ 2 + 4 * s) := by
  unfold rp
  rw [if_pos hs]
  ring

private lemma hasDerivAt_rp_pos {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) :
    HasDerivAt (rp p) (1 / (2 * rp p s + p)) s := by
  have hpos : 0 < p ^ 2 + 4 * s := by positivity
  have hev : rp p =ᶠ[nhds s] fun x => (-p + Real.sqrt (p ^ 2 + 4 * x)) / 2 := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    simp only [rp, if_pos (le_of_lt hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun x : ℝ => p ^ 2 + 4 * x) 4 s := by
    have h := (hasDerivAt_const s (p ^ 2)).add ((hasDerivAt_id s).const_mul 4)
    have hfun : (fun x : ℝ => p ^ 2 + 4 * x) = (fun _ => p ^ 2) + fun y => 4 * id y := by
      ext x; simp
    rw [hfun]
    convert h using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (p ^ 2 + 4 * x))
      (4 / (2 * Real.sqrt (p ^ 2 + 4 * s))) s := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (p ^ 2 + 4 * s))) (p ^ 2 + 4 * s) := by
      have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
      have heq : Real.sqrt = fun y : ℝ => y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [heq]
      convert h using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpos)]
      dsimp only
      ring
    have hcomp := hsq.comp s h1
    have hfun : (fun x : ℝ => Real.sqrt (p ^ 2 + 4 * x)) = Real.sqrt ∘ fun x => p ^ 2 + 4 * x := rfl
    rw [hfun]
    convert hcomp using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ => (-p + Real.sqrt (p ^ 2 + 4 * x)) / 2)
      ((4 / (2 * Real.sqrt (p ^ 2 + 4 * s))) / 2) s := by
    convert ((hasDerivAt_const s (-p)).add h2).div_const 2 using 1
    ring
  convert h3 using 1
  rw [two_rp_add_p_eq_sqrt (le_of_lt hs)]
  have hsq_ne : Real.sqrt (p ^ 2 + 4 * s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp
  norm_num

private lemma hasDerivAt_qp_pos {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) :
    HasDerivAt (qp p) (4 * (rp p s) ^ 3 / (2 * rp p s + p)) s := by
  have h := (hasDerivAt_pow 4 (rp p s)).comp s (hasDerivAt_rp_pos hp hs)
  have hfun : qp p = (fun x => x ^ 4) ∘ rp p := rfl
  rw [hfun]
  convert h using 1
  norm_num
  ring

private lemma deriv_qp_pos_le {p s₁ s₂ : ℝ} (hp : 0 ≤ p) (hs₁ : 0 < s₁) (hs₂ : s₁ ≤ s₂) :
    2 * s₁ - 4 * (rp p s₁) ^ 3 / (2 * rp p s₁ + p) ≤
    2 * s₂ - 4 * (rp p s₂) ^ 3 / (2 * rp p s₂ + p) := by
  let g : ℝ → ℝ := fun s => 2 * s - 4 * (rp p s) ^ 3 / (2 * rp p s + p)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt g (2 - (3 * (2 * rp p s / (2 * rp p s + p)) ^ 2 -
        (2 * rp p s / (2 * rp p s + p)) ^ 3)) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hden_pos : 0 < 2 * rp p s + p := by
      rw [two_rp_add_p_eq_sqrt (le_of_lt hs_pos)]
      exact Real.sqrt_pos.mpr (by positivity)
    have hr := hasDerivAt_rp_pos hp hs_pos
    have hnum : HasDerivAt (fun x : ℝ => 4 * (rp p x) ^ 3)
        (12 * (rp p s) ^ 2 / (2 * rp p s + p)) s := by
      have h := ((hasDerivAt_pow 3 (rp p s)).comp s hr).const_mul 4
      convert h using 1
      norm_num
      ring
    have hden : HasDerivAt (fun x : ℝ => 2 * rp p x + p) (2 / (2 * rp p s + p)) s := by
      have h := (hr.const_mul 2).add_const p
      convert h using 1
      ring
    have hquot := hnum.div hden (ne_of_gt hden_pos)
    have hsub := ((hasDerivAt_id s).const_mul 2).sub hquot
    have hfun : g = (fun y => 2 * id y) - (fun x => 4 * rp p x ^ 3) / fun x => 2 * rp p x + p := by
      ext x; simp [g]
    rw [hfun]
    convert hsub using 1
    have hden_ne : 2 * rp p s + p ≠ 0 := ne_of_gt hden_pos
    field_simp
    ring
  have hmono : MonotoneOn g (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (by simpa using hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 < s := by simpa using hs
      rw [(hderiv s hs').deriv]
      set z := 2 * rp p s / (2 * rp p s + p)
      have hden_pos : 0 < 2 * rp p s + p := by
        rw [two_rp_add_p_eq_sqrt (le_of_lt hs')]
        exact Real.sqrt_pos.mpr (by positivity)
      have hz0 : 0 ≤ z := div_nonneg (by linarith [rp_nonneg hp s]) (le_of_lt hden_pos)
      have hz1 : z ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      have hfac : 2 - (3 * z ^ 2 - z ^ 3) = (1 - z) * (2 + 2 * z - z ^ 2) := by ring
      rw [hfac]
      have h1 : 0 ≤ 1 - z := by linarith
      have h2 : 0 ≤ 2 + 2 * z - z ^ 2 := by nlinarith
      exact mul_nonneg h1 h2
  exact hmono hs₁ (lt_of_lt_of_le hs₁ hs₂) hs₂

private lemma hasDerivAt_sq_sub_qp_zero {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (fun s : ℝ => s ^ 2 - qp p s) 0 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have h2 : HasDerivAt (qp p) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (qp p (0 + t) - qp p 0)‖ ≤ |t| := by
      intro t ht
      rw [zero_add, qp_of_nonpos hp le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv]
      by_cases ht0 : 0 ≤ t
      · have hr2 : (rp p t) ^ 2 ≤ t := by
          have := rp_sq_add_mul hp ht0
          nlinarith [rp_nonneg hp t]
        have hqp : 0 ≤ qp p t ∧ qp p t ≤ t ^ 2 := by
          refine ⟨pow_nonneg (rp_nonneg hp t) 4, ?_⟩
          have : (rp p t) ^ 4 = ((rp p t) ^ 2) ^ 2 := by ring
          rw [qp, this]
          exact pow_le_pow_left₀ (sq_nonneg _) hr2 2
        rw [abs_of_nonneg hqp.1, abs_of_pos (lt_of_le_of_ne ht0 (Ne.symm ht))]
        have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        rw [inv_mul_le_iff₀ htpos]
        nlinarith [hqp.2]
      · rw [qp_of_nonpos hp (le_of_not_ge ht0), abs_zero, mul_zero]
        exact abs_nonneg t
    have habs : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ habs
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbd t ht
  convert h1.sub h2 using 1
  norm_num

/-- Second finite difference of `q_p`: `q_p(s + h) - 2 q_p(s) + q_p(s - h) ≤ 2 h²` for `h ≥ 0`. -/
theorem qp_second_diff_le {p : ℝ} (hp : 0 ≤ p) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    qp p (s + h) - 2 * qp p s + qp p (s - h) ≤ 2 * h ^ 2 := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    linarith
  let f : ℝ → ℝ := fun x => x ^ 2 - qp p x
  let f' : ℝ → ℝ := fun x =>
    if 0 < x then 2 * x - 4 * (rp p x) ^ 3 / (2 * rp p x + p) else 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : f =ᶠ[nhds x] fun y => y ^ 2 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [f, qp_of_nonpos hp (le_of_lt hy)]
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hf' : f' x = 2 * x := if_neg (not_lt.mpr (le_of_lt hx))
      rw [hf']
      exact hsq.congr_of_eventuallyEq hev
    · have hf' : f' 0 = 0 := by simp [f']
      rw [hf']
      exact hasDerivAt_sq_sub_qp_zero hp
    · have hf' : f' x = 2 * x - 4 * (rp p x) ^ 3 / (2 * rp p x + p) := if_pos hx
      rw [hf']
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact hsq.sub (hasDerivAt_qp_pos hp hx)
  have hf'_mono : Monotone f' := by
    intro s₁ s₂ hle
    by_cases h1 : 0 < s₁
    · have h2 : 0 < s₂ := lt_of_lt_of_le h1 hle
      simp only [f', if_pos h1, if_pos h2]
      exact deriv_qp_pos_le hp h1 hle
    · by_cases h2 : 0 < s₂
      · simp only [f', if_neg h1, if_pos h2]
        have hs₁0 : s₁ ≤ 0 := le_of_not_gt h1
        have hpos_rhs : 0 ≤ 2 * s₂ - 4 * (rp p s₂) ^ 3 / (2 * rp p s₂ + p) := by
          have hr_nonneg := rp_nonneg hp s₂
          have hden_pos : 0 < 2 * rp p s₂ + p := by
            rw [two_rp_add_p_eq_sqrt (le_of_lt h2)]
            exact Real.sqrt_pos.mpr (by positivity)
          have hsq := rp_sq_add_mul hp (le_of_lt h2)
          rw [sub_nonneg, div_le_iff₀ hden_pos]
          nlinarith [sq_nonneg (rp p s₂)]
        linarith
      · simp only [f', if_neg h1, if_neg h2]
        linarith
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' (show s - h < s by linarith)
    hf_cont.continuousOn (fun x _ => hderiv x)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' (show s < s + h by linarith)
    hf_cont.continuousOn (fun x _ => hderiv x)
  have hc12 : c₁ ≤ c₂ := le_of_lt (lt_trans hc₁.2 hc₂.1)
  have hmono_c : f' c₁ ≤ f' c₂ := hf'_mono hc12
  have hsub1 : s - (s - h) = h := by ring
  have hsub2 : s + h - s = h := by ring
  rw [hsub1] at hslope₁
  rw [hsub2] at hslope₂
  have hdiff_f : (f s - f (s - h)) / h ≤ (f (s + h) - f s) / h := by
    rw [← hslope₁, ← hslope₂]; exact hmono_c
  have hmul := (div_le_div_iff_of_pos_right hh_pos).mp hdiff_f
  dsimp only [f] at hmul
  linarith

/-! ### Part 2: Sublevel Radius of a Minimized Convex Ray Epigraph -/

/-- Sublevel radius `ρ(t) = sup ({0} ∪ {r ≥ 0 | ∃ w, (r, w) ∈ G ∧ a + r² + w ≤ t})`. -/
noncomputable def rayRadius (a : ℝ) (G : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ w : ℝ, (r, w) ∈ G ∧ a + r ^ 2 + w ≤ t})

private lemma ray_w_nonneg {G : Set (ℝ × ℝ)}
    (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2)
    {r w : ℝ} (hrw : (r, w) ∈ G) : 0 ≤ w := by
  have hr : 0 ≤ r := hG_r0 (r, w) hrw
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have := hG_min (0, w) hrw
    simpa using this
  · by_contra hw
    push Not at hw
    let v : ℝ := min (r / 2) (-w / (2 * r))
    have hv_pos : 0 < v := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hv_lt : v < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hθ0 : 0 ≤ v / r := div_nonneg (le_of_lt hv_pos) (le_of_lt hr_pos)
    have hθ1 : 0 ≤ 1 - v / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr (le_of_lt hv_lt))
    have hmem : (1 - v / r) • ((0 : ℝ), (0 : ℝ)) + (v / r) • (r, w) ∈ G :=
      hG_conv hG_0 hrw hθ1 hθ0 (by ring)
    have hpt : (1 - v / r) • ((0 : ℝ), (0 : ℝ)) + (v / r) • (r, w) = (v, (v / r) * w) := by
      ext
      · simp [div_mul_cancel₀ _ (ne_of_gt hr_pos)]
      · simp
    rw [hpt] at hmem
    have hmin := hG_min (v, (v / r) * w) hmem
    have hle : v ≤ -w / (2 * r) := min_le_right _ _
    have hv_mul : v * (2 * r) ≤ -w := (le_div_iff₀ (by positivity)).mp hle
    have h1 : -(v ^ 2) ≤ (v / r) * w := hmin
    have h2 : -v * r ≤ w := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hr_pos)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hr_pos)] at this
      nlinarith
    nlinarith

lemma rayRadius_bddAbove {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2) (t : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ w : ℝ, (r, w) ∈ G ∧ a + r ^ 2 + w ≤ t}) := by
  refine ⟨Real.sqrt (max 0 (t - a)), ?_⟩
  rintro r (rfl | ⟨w, hrw, hle⟩)
  · exact Real.sqrt_nonneg _
  · have hw := ray_w_nonneg hG_conv hG_0 hG_r0 hG_min hrw
    have hr : 0 ≤ r := hG_r0 (r, w) hrw
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt (le_trans (by linarith) (le_max_right 0 (t - a)))

lemma rayRadius_nonneg {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2) (t : ℝ) :
    0 ≤ rayRadius a G t :=
  le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t) (Or.inl rfl)

lemma rayRadius_mono {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2) :
    Monotone (rayRadius a G) := by
  intro t₁ t₂ hle
  refine csSup_le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t₂)
    ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨w, hrw, h1⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hrw, le_trans h1 hle⟩

private lemma exists_small_theta_quad_lt {a r₁ r₂ w₁ w₂ t : ℝ} (hlt : a + r₁ ^ 2 + w₁ < t) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      a + ((1 - θ) * r₁ + θ * r₂) ^ 2 + ((1 - θ) * w₁ + θ * w₂) < t := by
  let δ : ℝ := t - (a + r₁ ^ 2 + w₁)
  have hδ : 0 < δ := sub_pos.mpr hlt
  let M : ℝ := 1 + 2 * |r₁| * |r₂ - r₁| + (r₂ - r₁) ^ 2 + |w₂ - w₁|
  have hM : 0 < M := by positivity
  let θ : ℝ := min (1 / 2) (δ / (2 * M))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_le : θ ≤ δ / (2 * M) := min_le_right _ _
  have hθM : θ * M ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hθ_le
    linarith
  have hθsq : θ ^ 2 ≤ θ := by nlinarith
  have hexp :
      a + ((1 - θ) * r₁ + θ * r₂) ^ 2 + ((1 - θ) * w₁ + θ * w₂) - (a + r₁ ^ 2 + w₁) =
      θ * (2 * r₁ * (r₂ - r₁) + (w₂ - w₁)) + θ ^ 2 * (r₂ - r₁) ^ 2 := by ring
  have h1 : 2 * r₁ * (r₂ - r₁) ≤ 2 * |r₁| * |r₂ - r₁| := by
    calc 2 * r₁ * (r₂ - r₁) ≤ |2 * r₁ * (r₂ - r₁)| := le_abs_self _
    _ = 2 * |r₁| * |r₂ - r₁| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : w₂ - w₁ ≤ |w₂ - w₁| := le_abs_self _
  have h3 : θ ^ 2 * (r₂ - r₁) ^ 2 ≤ θ * (r₂ - r₁) ^ 2 :=
    mul_le_mul_of_nonneg_right hθsq (sq_nonneg _)
  refine ⟨θ, hθ0, hθ1, ?_⟩
  have hbound : θ * (2 * r₁ * (r₂ - r₁) + (w₂ - w₁)) + θ ^ 2 * (r₂ - r₁) ^ 2 ≤ θ * M := by
    dsimp only [M]
    nlinarith
  linarith

private lemma rayRadius_attained {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_closed : IsClosed G) (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2)
    {t : ℝ} (hpos : 0 < rayRadius a G t) :
    ∃ w : ℝ, (rayRadius a G t, w) ∈ G ∧ a + (rayRadius a G t) ^ 2 + w ≤ t := by
  let S : Set ℝ := {0} ∪ {r : ℝ | ∃ w : ℝ, (r, w) ∈ G ∧ a + r ^ 2 + w ≤ t}
  have hbdd := rayRadius_bddAbove (a := a) hG_conv hG_0 hG_r0 hG_min t
  have hex : ∀ n : ℕ, ∃ r ∈ S, rayRadius a G t - 1 / ((n : ℝ) + 1) < r := fun n =>
    exists_lt_of_lt_csSup ⟨0, Or.inl rfl⟩ (show rayRadius a G t - 1 / ((n : ℝ) + 1) < sSup S by
      change rayRadius a G t - 1 / ((n : ℝ) + 1) < rayRadius a G t
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose rseq hrseq_mem hrseq_gt using hex
  have hrseq_le : ∀ n, rseq n ≤ rayRadius a G t := fun n => le_csSup hbdd (hrseq_mem n)
  have hN : ∃ N : ℕ, ∀ n ≥ N, 0 < rseq n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / rayRadius a G t)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show N < n + 1 by omega)
    have hlt : 1 / ((n : ℝ) + 1) < rayRadius a G t := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / rayRadius a G t < (n : ℝ) + 1 := lt_trans hN hn1
      rwa [div_lt_iff₀ hpos, mul_comm] at h1
    linarith [hrseq_gt n]
  obtain ⟨N, hN⟩ := hN
  have hex_w : ∀ k : ℕ, ∃ w : ℝ, (rseq (N + k), w) ∈ G ∧ a + (rseq (N + k)) ^ 2 + w ≤ t := by
    intro k
    have hpos_k : 0 < rseq (N + k) := hN (N + k) (Nat.le_add_right N k)
    rcases hrseq_mem (N + k) with h0 | hw
    · have : rseq (N + k) = 0 := h0
      linarith
    · exact hw
  choose wseq hwseq_mem hwseq_le using hex_w
  have hw_bdd : ∀ k : ℕ, wseq k ∈ Icc 0 (max 0 (t - a)) := fun k =>
    ⟨ray_w_nonneg hG_conv hG_0 hG_r0 hG_min (hwseq_mem k),
      le_trans (by nlinarith [hwseq_le k]) (le_max_right 0 (t - a))⟩
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hw_bdd
  have hr_lim : Filter.Tendsto (fun k => rseq (N + φ k)) Filter.atTop (nhds (rayRadius a G t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => rayRadius a G t - 1 / (((N + φ k : ℕ) : ℝ) + 1))
      (h := fun _ => rayRadius a G t) ?_ tendsto_const_nhds
      (fun k => le_of_lt (hrseq_gt (N + φ k))) (fun k => hrseq_le (N + φ k))
    have h1 : Filter.Tendsto (fun k => 1 / (((N + φ k : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hinf : Filter.Tendsto (fun k : ℕ => ((N + φ k : ℕ) : ℝ) + 1) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_add_const_right _ 1 ?_
        have hnat : Filter.Tendsto (fun k : ℕ => N + φ k) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => by
            obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop b
            exact ⟨K, fun k hk => le_trans (hK k hk) (Nat.le_add_left _ _)⟩
        exact tendsto_natCast_atTop_atTop.comp hnat
      exact tendsto_const_nhds.div_atTop hinf
    simpa using tendsto_const_nhds.sub h1
  have hpair_lim : Filter.Tendsto (fun k => (rseq (N + φ k), wseq (φ k))) Filter.atTop
      (nhds (rayRadius a G t, w)) := hr_lim.prodMk_nhds hφ_lim
  have hmem : (rayRadius a G t, w) ∈ G := hG_closed.mem_of_tendsto hpair_lim
    (Filter.Eventually.of_forall fun k => hwseq_mem (φ k))
  have hle : a + (rayRadius a G t) ^ 2 + w ≤ t := by
    have hcont : Filter.Tendsto (fun k => a + (rseq (N + φ k)) ^ 2 + wseq (φ k)) Filter.atTop
        (nhds (a + (rayRadius a G t) ^ 2 + w)) :=
      (tendsto_const_nhds.add (hr_lim.pow 2)).add hφ_lim
    exact le_of_tendsto hcont (Filter.Eventually.of_forall fun k => hwseq_le (φ k))
  exact ⟨w, hmem, hle⟩

/-- `m = 2` ray bound: `ρ(t₂)² - ρ(t₁)² ≤ t₂ - t₁` for `t₁ ≤ t₂`. -/
theorem rayRadius_sq_lipschitz {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_closed : IsClosed G) (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (rayRadius a G t₂) ^ 2 - (rayRadius a G t₁) ^ 2 ≤ t₂ - t₁ := by
  set r₁ := rayRadius a G t₁
  set r₂ := rayRadius a G t₂
  have hr₁0 : 0 ≤ r₁ := rayRadius_nonneg hG_conv hG_0 hG_r0 hG_min t₁
  have hr₂0 : 0 ≤ r₂ := rayRadius_nonneg hG_conv hG_0 hG_r0 hG_min t₂
  have hr12 : r₁ ≤ r₂ := rayRadius_mono hG_conv hG_0 hG_r0 hG_min ht
  rcases eq_or_lt_of_le hr12 with heq | hlt
  · rw [heq, sub_self]; linarith
  · have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁0 hlt
    obtain ⟨w₂, hw₂_mem, hw₂_le⟩ := rayRadius_attained hG_closed hG_conv hG_0 hG_r0 hG_min hr₂_pos
    have hw₂_nn : 0 ≤ w₂ := ray_w_nonneg hG_conv hG_0 hG_r0 hG_min hw₂_mem
    have hgt : ∀ r', r₁ < r' → r' < r₂ → t₁ < a + r' ^ 2 + (r' / r₂) * w₂ := by
      intro r' hr'1 hr'2
      have hθ0 : 0 ≤ r' / r₂ := div_nonneg (le_of_lt (lt_of_le_of_lt hr₁0 hr'1)) (le_of_lt hr₂_pos)
      have hθ1 : 0 ≤ 1 - r' / r₂ := sub_nonneg.mpr ((div_le_one hr₂_pos).mpr (le_of_lt hr'2))
      have hmem : (r', (r' / r₂) * w₂) ∈ G := by
        have h := hG_conv hG_0 hw₂_mem hθ1 hθ0 (by ring)
        convert h using 1
        ext
        · change r' = (1 - r' / r₂) * 0 + (r' / r₂) * r₂
          rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hr₂_pos)]
        · simp
      by_contra hle
      push Not at hle
      have : r' ≤ r₁ := le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t₁)
        (Or.inr ⟨(r' / r₂) * w₂, hmem, hle⟩)
      linarith
    by_contra hbad
    push Not at hbad
    let δ : ℝ := (r₂ ^ 2 - r₁ ^ 2) - (t₂ - t₁)
    have hδ : 0 < δ := sub_pos.mpr hbad
    let ε : ℝ := min ((r₂ - r₁) / 2) (δ / (4 * r₂ + 1))
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hδ (by positivity))
    have hε1 : ε < r₂ - r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let r' : ℝ := r₁ + ε
    have hr'1 : r₁ < r' := by linarith
    have hr'2 : r' < r₂ := by linarith
    have h1 := hgt r' hr'1 hr'2
    have h2 : (r' / r₂) * w₂ ≤ w₂ :=
      mul_le_of_le_one_left hw₂_nn ((div_le_one hr₂_pos).mpr (le_of_lt hr'2))
    have hε_le : ε ≤ δ / (4 * r₂ + 1) := min_le_right _ _
    have hεM : ε * (4 * r₂ + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hε_le
    have hsq_diff : r' ^ 2 - r₁ ^ 2 = ε * (2 * r₁ + ε) := by dsimp only [r']; ring
    have hsmall : r' ^ 2 - r₁ ^ 2 < δ := by nlinarith
    linarith

/-- `m = 4` ray bound (`graph_capacity.tex:46–56`):
`ρ(t + h)⁴ - 2 ρ(t)⁴ + ρ(t - h)⁴ ≤ 2 h²` for every `t : ℝ` and `h > 0`. -/
theorem rayRadius_fourth_pow_second_diff_le {a : ℝ} {G : Set (ℝ × ℝ)}
    (hG_closed : IsClosed G) (hG_conv : Convex ℝ G) (hG_0 : (0, 0) ∈ G)
    (hG_r0 : ∀ p ∈ G, 0 ≤ p.1) (hG_min : ∀ p ∈ G, -(p.1 ^ 2) ≤ p.2)
    (t : ℝ) {h : ℝ} (hh : 0 < h) :
    (rayRadius a G (t + h)) ^ 4 - 2 * (rayRadius a G t) ^ 4 + (rayRadius a G (t - h)) ^ 4 ≤
      2 * h ^ 2 := by
  set r₀ := rayRadius a G (t - h)
  set r₁ := rayRadius a G t
  set r₂ := rayRadius a G (t + h)
  have hr₀_nn : 0 ≤ r₀ := rayRadius_nonneg hG_conv hG_0 hG_r0 hG_min (t - h)
  have hr₁_nn : 0 ≤ r₁ := rayRadius_nonneg hG_conv hG_0 hG_r0 hG_min t
  have hr₂_nn : 0 ≤ r₂ := rayRadius_nonneg hG_conv hG_0 hG_r0 hG_min (t + h)
  have hr01 : r₀ ≤ r₁ := rayRadius_mono hG_conv hG_0 hG_r0 hG_min (by linarith)
  have hr12 : r₁ ≤ r₂ := rayRadius_mono hG_conv hG_0 hG_r0 hG_min (by linarith)
  -- Case 1: r₁ = r₂
  rcases eq_or_lt_of_le hr12 with hr12_eq | hr12_lt
  · have hpow : r₀ ^ 4 ≤ r₁ ^ 4 := pow_le_pow_left₀ hr₀_nn hr01 4
    rw [← hr12_eq]
    nlinarith [sq_nonneg h]
  -- Now r₁ < r₂, so r₂ > 0 and r₂ is attained at some (r₂, w₂) ∈ G
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁_nn hr12_lt
  obtain ⟨w₂, hw₂_mem, hw₂_le⟩ := rayRadius_attained hG_closed hG_conv hG_0 hG_r0 hG_min hr₂_pos
  have hw₂_nn : 0 ≤ w₂ := ray_w_nonneg hG_conv hG_0 hG_r0 hG_min hw₂_mem
  -- Case 2: r₁ = 0
  rcases eq_or_lt_of_le hr₁_nn with hr₁_eq | hr₁_pos
  · have hr₀_eq : r₀ = 0 := le_antisymm (by linarith) hr₀_nn
    rw [← hr₁_eq, hr₀_eq]
    have ht_le_a : t ≤ a := by
      by_contra hta
      push Not at hta
      obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt
        (a := a) (r₁ := 0) (r₂ := r₂) (w₁ := 0) (w₂ := w₂) (t := t) (by linarith)
      have hmem : ((1 - θ) * 0 + θ * r₂, (1 - θ) * 0 + θ * w₂) ∈ G :=
        hG_conv hG_0 hw₂_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
      have hr_le : (1 - θ) * 0 + θ * r₂ ≤ r₁ :=
        le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t)
          (Or.inr ⟨(1 - θ) * 0 + θ * w₂, hmem, le_of_lt hθlt⟩)
      nlinarith
    have hr₂_sq : r₂ ^ 2 ≤ h := by linarith
    have hr₂_4 : r₂ ^ 4 ≤ h ^ 2 := by
      have : r₂ ^ 4 = (r₂ ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg r₂) hr₂_sq 2
    nlinarith [sq_nonneg h]
  -- Case 3: 0 < r₁ < r₂. Attain w₁ at r₁
  obtain ⟨w₁, hw₁_mem, hw₁_le⟩ := rayRadius_attained hG_closed hG_conv hG_0 hG_r0 hG_min hr₁_pos
  have hw₁_nn : 0 ≤ w₁ := ray_w_nonneg hG_conv hG_0 hG_r0 hG_min hw₁_mem
  have hw₁_eq : a + r₁ ^ 2 + w₁ = t := by
    apply le_antisymm hw₁_le
    by_contra hlt
    push Not at hlt
    obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt (r₂ := r₂) (w₂ := w₂) hlt
    have hmem : ((1 - θ) * r₁ + θ * r₂, (1 - θ) * w₁ + θ * w₂) ∈ G :=
      hG_conv hw₁_mem hw₂_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
    have hr_le : (1 - θ) * r₁ + θ * r₂ ≤ r₁ :=
      le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t)
        (Or.inr ⟨(1 - θ) * w₁ + θ * w₂, hmem, le_of_lt hθlt⟩)
    nlinarith
  have hr01_lt : r₀ < r₁ := by
    rcases eq_or_lt_of_le hr01 with hEq | hLt
    · exfalso
      obtain ⟨w₀, hw₀_mem, hw₀_le⟩ :=
        rayRadius_attained hG_closed hG_conv hG_0 hG_r0 hG_min (hEq.symm ▸ hr₁_pos)
      change (r₀, w₀) ∈ G at hw₀_mem
      change a + r₀ ^ 2 + w₀ ≤ t - h at hw₀_le
      rw [hEq] at hw₀_mem hw₀_le
      obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt
        (r₂ := r₂) (w₂ := w₂) (show a + r₁ ^ 2 + w₀ < t by linarith)
      have hmem : ((1 - θ) * r₁ + θ * r₂, (1 - θ) * w₀ + θ * w₂) ∈ G :=
        hG_conv hw₀_mem hw₂_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
      have hr_le : (1 - θ) * r₁ + θ * r₂ ≤ r₁ :=
        le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t)
          (Or.inr ⟨(1 - θ) * w₀ + θ * w₂, hmem, le_of_lt hθlt⟩)
      nlinarith
    · exact hLt
  have hw₀_ex : ∃ w₀ : ℝ, (r₀, w₀) ∈ G ∧ t - h ≤ a + r₀ ^ 2 + w₀ ∧
      (r₀ = 0 → w₀ = 0) ∧ (0 < r₀ → a + r₀ ^ 2 + w₀ = t - h) := by
    rcases eq_or_lt_of_le hr₀_nn with hr₀_eq | hr₀_pos
    · refine ⟨0, hr₀_eq ▸ hG_0, ?_, fun _ => rfl, fun h0 => by linarith⟩
      rw [← hr₀_eq]
      by_contra hlt
      push Not at hlt
      obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt (r₂ := r₁) (w₂ := w₁) hlt
      have hmem : ((1 - θ) * 0 + θ * r₁, (1 - θ) * 0 + θ * w₁) ∈ G :=
        hG_conv hG_0 hw₁_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
      have hr_le : (1 - θ) * 0 + θ * r₁ ≤ r₀ :=
        le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min (t - h))
          (Or.inr ⟨(1 - θ) * 0 + θ * w₁, hmem, le_of_lt hθlt⟩)
      nlinarith
    · obtain ⟨w₀, hw₀_mem, hw₀_le⟩ :=
        rayRadius_attained hG_closed hG_conv hG_0 hG_r0 hG_min hr₀_pos
      have hw₀_eq : a + r₀ ^ 2 + w₀ = t - h := by
        apply le_antisymm hw₀_le
        by_contra hlt
        push Not at hlt
        obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt (r₂ := r₁) (w₂ := w₁) hlt
        have hmem : ((1 - θ) * r₀ + θ * r₁, (1 - θ) * w₀ + θ * w₁) ∈ G :=
          hG_conv hw₀_mem hw₁_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
        have hr_le : (1 - θ) * r₀ + θ * r₁ ≤ r₀ :=
          le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min (t - h))
            (Or.inr ⟨(1 - θ) * w₀ + θ * w₁, hmem, le_of_lt hθlt⟩)
        nlinarith
      exact ⟨w₀, hw₀_mem, le_of_eq hw₀_eq.symm, fun h0 => by linarith, fun _ => hw₀_eq⟩
  obtain ⟨w₀, hw₀_mem, hw₀_ge, hw₀_zero, hw₀_eq_pos⟩ := hw₀_ex
  have hw₁_min : ∀ w : ℝ, (r₁, w) ∈ G → w₁ ≤ w := by
    intro w hw_mem
    by_contra hlt
    push Not at hlt
    obtain ⟨θ, hθ0, hθ1, hθlt⟩ := exists_small_theta_quad_lt
      (r₂ := r₂) (w₂ := w₂) (show a + r₁ ^ 2 + w < t by linarith)
    have hmem : ((1 - θ) * r₁ + θ * r₂, (1 - θ) * w + θ * w₂) ∈ G :=
      hG_conv hw_mem hw₂_mem (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
    have hr_le : (1 - θ) * r₁ + θ * r₂ ≤ r₁ :=
      le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min t)
        (Or.inr ⟨(1 - θ) * w + θ * w₂, hmem, le_of_lt hθlt⟩)
    nlinarith
  let p : ℝ := (w₁ - w₀) / (r₁ - r₀)
  have hw₀_le_w₁ : w₀ ≤ w₁ := by
    rcases eq_or_lt_of_le hr₀_nn with hr₀_eq | hr₀_pos
    · rw [hw₀_zero hr₀_eq.symm]
      exact hw₁_nn
    · have hθ0 : 0 ≤ r₀ / r₁ := div_nonneg (le_of_lt hr₀_pos) (le_of_lt hr₁_pos)
      have hθ1 : 0 ≤ 1 - r₀ / r₁ := sub_nonneg.mpr ((div_le_one hr₁_pos).mpr (le_of_lt hr01_lt))
      have hmem : (r₀, (r₀ / r₁) * w₁) ∈ G := by
        have hc := hG_conv hG_0 hw₁_mem hθ1 hθ0 (by ring)
        convert hc using 1
        ext
        · change r₀ = (1 - r₀ / r₁) * 0 + (r₀ / r₁) * r₁
          rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hr₁_pos)]
        · simp
      have hle_w₀ : w₀ ≤ (r₀ / r₁) * w₁ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨θ, hθ0', hθ1', hθlt⟩ := exists_small_theta_quad_lt
          (r₂ := r₁) (w₂ := w₁) (show a + r₀ ^ 2 + (r₀ / r₁) * w₁ < t - h by linarith [hw₀_eq_pos hr₀_pos])
        have hmem' : ((1 - θ) * r₀ + θ * r₁, (1 - θ) * ((r₀ / r₁) * w₁) + θ * w₁) ∈ G :=
          hG_conv hmem hw₁_mem (le_of_lt (sub_pos.mpr hθ1')) (le_of_lt hθ0') (by ring)
        have hr_le : (1 - θ) * r₀ + θ * r₁ ≤ r₀ :=
          le_csSup (rayRadius_bddAbove hG_conv hG_0 hG_r0 hG_min (t - h))
            (Or.inr ⟨_, hmem', le_of_lt hθlt⟩)
        nlinarith
      exact le_trans hle_w₀ (mul_le_of_le_one_left hw₁_nn ((div_le_one hr₁_pos).mpr (le_of_lt hr01_lt)))
  have hp_nn : 0 ≤ p := div_nonneg (sub_nonneg.mpr hw₀_le_w₁) (sub_pos.mpr hr01_lt).le
  have hp_le_pR : p ≤ (w₂ - w₁) / (r₂ - r₁) := by
    let θ : ℝ := (r₁ - r₀) / (r₂ - r₀)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hmem : (r₁, (1 - θ) * w₀ + θ * w₂) ∈ G := by
      have hc := hG_conv hw₀_mem hw₂_mem hθ1 hθ0 (by ring)
      convert hc using 1
      ext
      · change r₁ = (1 - θ) * r₀ + θ * r₂
        dsimp only [θ]
        have hne : r₂ - r₀ ≠ 0 := by linarith
        field_simp; ring
      · rfl
    have hw1_le_comb := hw₁_min ((1 - θ) * w₀ + θ * w₂) hmem
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hne : r₂ - r₀ ≠ 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hw1_le_comb (show 0 ≤ r₂ - r₀ by linarith)
    dsimp only [θ] at hmul
    have hsimp : ((1 - (r₁ - r₀) / (r₂ - r₀)) * w₀ + (r₁ - r₀) / (r₂ - r₀) * w₂) * (r₂ - r₀) =
        (r₂ - r₁) * w₀ + (r₁ - r₀) * w₂ := by field_simp; ring
    rw [hsimp] at hmul
    nlinarith
  let s₁ : ℝ := r₁ ^ 2 + p * r₁
  have hq1 : qp p s₁ = r₁ ^ 4 := qp_of_eq hp_nn hr₁_nn
  have hq2 : r₂ ^ 4 ≤ qp p (s₁ + h) := by
    have hs2 : r₂ ^ 2 + p * r₂ ≤ s₁ + h := by
      have hp_mul : p * (r₂ - r₁) ≤ w₂ - w₁ := (le_div_iff₀ (by linarith)).mp hp_le_pR
      dsimp only [s₁]
      nlinarith
    calc
      r₂ ^ 4 = qp p (r₂ ^ 2 + p * r₂) := (qp_of_eq hp_nn hr₂_nn).symm
      _ ≤ qp p (s₁ + h) := qp_mono hp_nn hs2
  have hq0 : r₀ ^ 4 ≤ qp p (s₁ - h) := by
    rcases eq_or_lt_of_le hr₀_nn with hr₀_eq | hr₀_pos
    · rw [← hr₀_eq]
      simp only [zero_pow (by norm_num : 4 ≠ 0)]
      exact pow_nonneg (rp_nonneg hp_nn _) 4
    · have hs0 : r₀ ^ 2 + p * r₀ = s₁ - h := by
        have hp_mul : p * (r₁ - r₀) = w₁ - w₀ := div_mul_cancel₀ _ (by linarith)
        have heq0 := hw₀_eq_pos hr₀_pos
        dsimp only [s₁]
        nlinarith
      rw [← hs0, qp_of_eq hp_nn hr₀_nn]
  have hdiff := qp_second_diff_le hp_nn s₁ (le_of_lt hh)
  linarith

end MSS251.RayFourthPow

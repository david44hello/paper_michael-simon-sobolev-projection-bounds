/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.ConvexPartitions
public import MSS251.Upstream.PrekopaLeindler
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# MSS251.Proofs.GaussianSlice

Unconditional proof of **Theorem 3.6 (`ip:thm:gaussian-slice`, `proj_lift.tex:384–416`)**:
for any closed convex set `C ⊂ ℝ^d`, any `n`-dimensional subspace `P ⊂ ℝ^d`, and any `σ > 0`,
there exists a subspace `W ⊆ Pᗮ` of any dimension `ℓ ≤ d - n - 1` (in particular `ℓ = d - n - 4`
when `d - n ≥ 5`, giving `dim Wᗮ = n + 4`, and `ℓ = d - n - 2` when `d - n ≥ 3`, giving
`dim Wᗮ = n + 2`) such that
`γ_{d - ℓ, σ}(C ∩ Wᗮ) ≥ γ_{d, σ}(C)`.

The proof uses orthogonal Gaussian splitting, Prékopa–Leindler log-concavity of Gaussian slice
measures, reverse Fatou upper semicontinuity, and `Convex.integral_mem` on the hypograph of
`log f` with respect to the mean-zero conditional centroid measure.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal NNReal Pointwise
open MeasureTheory Set ProbabilityTheory

namespace MSS251.GaussianSlice

/-! ### Part 1: Prékopa–Leindler in Convex-Combination Form on `Euc k` -/

private lemma lintegral_comp_smul_pi {d : ℕ} {c : ℝ} (hc : 0 < c)
    (F : (Fin d → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin d → ℝ, F (c⁻¹ • x) = ENNReal.ofReal (c ^ d) * ∫⁻ y : Fin d → ℝ, F y := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hc)
  have hmap : (volume : Measure (Fin d → ℝ)).map (fun x => c⁻¹ • x) =
      ENNReal.ofReal (c ^ d) • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c⁻¹) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Fin d → ℝ => c⁻¹ • x) ⁻¹' s = c • s := by
      ext x
      simp only [mem_preimage, mem_smul_set]
      constructor
      · intro hx
        exact ⟨c⁻¹ • x, hx, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    rw [hpre, Measure.addHaar_smul volume c s, Module.finrank_fin_fun ℝ,
      abs_of_pos (pow_pos hc d)]
  calc
    ∫⁻ x : Fin d → ℝ, F (c⁻¹ • x)
      = ∫⁻ y : Fin d → ℝ, F y ∂((volume : Measure (Fin d → ℝ)).map (fun x => c⁻¹ • x)) :=
        (lintegral_map hF (measurable_const_smul c⁻¹)).symm
    _ = ∫⁻ y : Fin d → ℝ, F y ∂(ENNReal.ofReal (c ^ d) • (volume : Measure (Fin d → ℝ))) := by
        rw [hmap]
    _ = ENNReal.ofReal (c ^ d) * ∫⁻ y : Fin d → ℝ, F y := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- Prékopa–Leindler on `Euc k` in convex-combination form for all `k : ℕ`. -/
theorem prekopa_leindler_euc_convex {k : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : Euc k → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y : Euc k, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) • x + θ • y)) :
    (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ ≤ ∫⁻ z, h z := by
  cases k with
  | zero =>
    have huniv : (volume : Measure (Euc 0)) Set.univ = 1 := by
      have he := PiLp.volume_preserving_toLp (Fin 0)
      rw [← he.measure_preimage (MeasurableSet.univ.nullMeasurableSet)]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
        Measure.pi_pi]
      simp
    have hl : ∀ φ : Euc 0 → ℝ≥0∞, ∫⁻ x, φ x = φ 0 := fun φ => by
      have hcongr : φ = fun _ => φ 0 := by ext x; congr 1; exact Subsingleton.elim x 0
      rw [hcongr, lintegral_const, huniv, mul_one]
    rw [hl f, hl g, hl h]
    simpa using hfgh 0 0
  | succ d =>
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    let e : (Fin (d + 1) → ℝ) ≃ᵐ Euc (d + 1) := MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (d + 1))
    let F : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun x => f (e ((1 - θ)⁻¹ • x))
    let G : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun y => g (e (θ⁻¹ • y))
    let H : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun z => h (e z)
    have hF_meas : Measurable F := hf.comp (e.measurable.comp (measurable_const_smul _))
    have hG_meas : Measurable G := hg.comp (e.measurable.comp (measurable_const_smul _))
    have hH_meas : Measurable H := hh.comp e.measurable
    have hPL : PLConditions (d + 1) θ F G H := by
      refine ⟨hθ0, hθ1, hF_meas, hG_meas, hH_meas, fun x y => ?_⟩
      have hlin : (1 - θ) • e ((1 - θ)⁻¹ • x) + θ • e (θ⁻¹ • y) = e (x + y) := by
        ext i
        change (1 - θ) * ((1 - θ)⁻¹ * x i) + θ * (θ⁻¹ * y i) = x i + y i
        rw [mul_inv_cancel_left₀ (ne_of_gt h1θ), mul_inv_cancel_left₀ (ne_of_gt hθ0)]
      change f (e ((1 - θ)⁻¹ • x)) ^ (1 - θ) * g (e (θ⁻¹ • y)) ^ θ ≤ h (e (x + y))
      rw [← hlin]
      exact hfgh _ _
    have hres := prekopa_leindler hPL
    have hIF : ∫⁻ x, F x = ENNReal.ofReal ((1 - θ) ^ (d + 1)) * ∫⁻ x, f x := by
      have h1 := lintegral_comp_smul_pi h1θ (fun y => f (e y)) (hf.comp e.measurable)
      have h2 : ∫⁻ y, f (e y) = ∫⁻ x, f x := he.lintegral_comp hf
      exact h1.trans (by rw [h2])
    have hIG : ∫⁻ y, G y = ENNReal.ofReal (θ ^ (d + 1)) * ∫⁻ y, g y := by
      have h1 := lintegral_comp_smul_pi hθ0 (fun y => g (e y)) (hg.comp e.measurable)
      have h2 : ∫⁻ y, g (e y) = ∫⁻ y, g y := he.lintegral_comp hg
      exact h1.trans (by rw [h2])
    have hIH : ∫⁻ z, H z = ∫⁻ z, h z := he.lintegral_comp hh
    rw [hIF, hIG, hIH] at hres
    rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt h1θ),
      ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hθ0)] at hres
    have hc1 : ENNReal.ofReal ((1 - θ) ^ (d + 1)) ^ (1 - θ) =
        ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ))) := by
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos h1θ _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1θ)]
      simp
    have hc2 : ENNReal.ofReal (θ ^ (d + 1)) ^ θ =
        ENNReal.ofReal (θ ^ (((d : ℝ) + 1) * θ)) := by
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos hθ0 _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hθ0)]
      simp
    rw [hc1, hc2] at hres
    have hpos_prod : 0 < (1 - θ) ^ (((d : ℝ) + 1) * (1 - θ)) * θ ^ (((d : ℝ) + 1) * θ) :=
      mul_pos (Real.rpow_pos_of_pos h1θ _) (Real.rpow_pos_of_pos hθ0 _)
    have hcancel :
        ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ)) * θ ^ (((d : ℝ) + 1) * θ))⁻¹ *
        (ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ))) *
          ENNReal.ofReal (θ ^ (((d : ℝ) + 1) * θ))) = 1 := by
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.rpow_pos_of_pos h1θ _)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos_prod)),
        inv_mul_cancel₀ (ne_of_gt hpos_prod), ENNReal.ofReal_one]
    have hrearr :
        ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ)) * θ ^ (((d : ℝ) + 1) * θ))⁻¹ *
          (ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ))) * (∫⁻ x, f x) ^ (1 - θ)) *
          (ENNReal.ofReal (θ ^ (((d : ℝ) + 1) * θ)) * (∫⁻ y, g y) ^ θ) =
        (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ := by
      calc
        _ = (ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ)) * θ ^ (((d : ℝ) + 1) * θ))⁻¹ *
              (ENNReal.ofReal ((1 - θ) ^ (((d : ℝ) + 1) * (1 - θ))) *
                ENNReal.ofReal (θ ^ (((d : ℝ) + 1) * θ)))) *
            ((∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ) := by ring
        _ = 1 * ((∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ) := by rw [hcancel]
        _ = _ := one_mul _
    rw [hrearr] at hres
    exact hres

/-! ### Part 2: Explicit Density, Probability, Integrability, and Orthogonal Splitting of `centeredGaussian` -/

/-- Lebesgue density of `centeredGaussian d σ` on `Euc d`. -/
noncomputable def gaussianDensity (d : ℕ) (σ : ℝ) (z : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)))

lemma measurable_gaussianDensity (d : ℕ) (σ : ℝ) : Measurable (gaussianDensity d σ) := by
  unfold gaussianDensity
  fun_prop

instance instIsProbabilityMeasureCenteredGaussian (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (centeredGaussian d σ) := by
  constructor
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmeas : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  change ((Measure.pi fun _ : Fin d => gaussianReal 0 v).map (WithLp.equiv 2 (Fin d → ℝ)).symm) Set.univ = 1
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    show (Set.univ : Set (Fin d → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
    Measure.pi_pi]
  simp

private lemma setLIntegral_univ_pi_prod {d : ℕ} {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (s : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ x in Set.univ.pi s, (∏ i : Fin d, g (x i)) = ∏ i : Fin d, ∫⁻ t in s i, g t := by
  induction d with
  | zero =>
    have huniv : Set.univ.pi s = Set.univ := by ext x; simp
    rw [huniv]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
        Measure.pi_pi]
      simp
    simp [hvol]
  | succ d ih =>
    have he := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hpre : e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin d => s i.succ)) = Set.univ.pi s := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ_pi, Fin.forall_fin_succ]
      rfl
    have hprod_eq : ∀ x : Fin (d + 1) → ℝ,
        (∏ i : Fin (d + 1), g (x i)) = g (e x).1 * ∏ i : Fin d, g ((e x).2 i) := fun x => by
      rw [Fin.prod_univ_succ]
      rfl
    have h1 : ∫⁻ x in Set.univ.pi s, (∏ i : Fin (d + 1), g (x i)) =
        ∫⁻ p in s 0 ×ˢ Set.univ.pi (fun i : Fin d => s i.succ),
          g p.1 * ∏ i : Fin d, g (p.2 i) ∂(volume.prod volume) := by
      rw [← hpre]
      simp_rw [hprod_eq]
      exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun p => g p.1 * ∏ i : Fin d, g (p.2 i)) _
    have hmeas_rest : Measurable (fun y : Fin d → ℝ => ∏ i : Fin d, g (y i)) :=
      Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
    rw [h1, ← Measure.prod_restrict]
    have hprod_mul := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (s 0))
      (ν := (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun i => s i.succ))
      hg.aemeasurable hmeas_rest.aemeasurable
    rw [hprod_mul, ih (fun i => s i.succ) (fun i => hs i.succ), Fin.prod_univ_succ]

private lemma measure_pi_withDensity_eq {d : ℕ} {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)] :
    Measure.pi (fun _ : Fin d => volume.withDensity g) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ∏ i : Fin d, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : Fin d => volume.withDensity g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), setLIntegral_univ_pi_prod hg s hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]

lemma centeredGaussian_eq_withDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    centeredGaussian d σ = volume.withDensity (gaussianDensity d σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hpi : Measure.pi (fun _ : Fin d => gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ∏ i : Fin d, gaussianPDF 0 v (x i)) := by
    haveI : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 v)) := by
      rw [← gaussianReal_of_var_ne_zero 0 hv]
      infer_instance
    simp_rw [gaussianReal_of_var_ne_zero 0 hv]
    exact measure_pi_withDensity_eq (measurable_gaussianPDF 0 v)
  let e : (Fin d → ℝ) ≃ᵐ Euc d := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hprod_dens : ∀ z : Euc d,
      (∏ i : Fin d, gaussianPDF 0 v (e.symm z i)) = gaussianDensity d σ z := by
    intro z
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 v (e.symm z i))]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hv_val : (v : ℝ) = σ ^ 2 := rfl
    rw [hv_val]
    have h2pi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    have hpow : ((√(2 * Real.pi * σ ^ 2))⁻¹) ^ d = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h2pi), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt h2pi)]
      congr 1
      ring
    have hexp : ∑ i : Fin d, -(e.symm z i) ^ 2 / (2 * σ ^ 2) = -‖z‖ ^ 2 / (2 * σ ^ 2) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hpow, hexp]
  unfold centeredGaussian
  change (Measure.pi fun _ : Fin d => gaussianReal 0 v).map e = _
  rw [hpi]
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have hcomp := he.setLIntegral_comp_preimage_emb e.measurableEmbedding (gaussianDensity d σ) s
  rw [← hcomp]
  refine setLIntegral_congr_fun (e.measurable hs) fun x _ => ?_
  have := hprod_dens (e x)
  simpa using this

lemma gaussianDensity_mul_split {k ℓ d : ℕ} (hkℓ : k + ℓ = d) {σ : ℝ} (hσ : 0 < σ)
    {u : Euc k} {v : Euc ℓ} {z : Euc d} (hnorm : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2) :
    gaussianDensity k σ u * gaussianDensity ℓ σ v = gaussianDensity d σ z := by
  unfold gaussianDensity
  have h2pi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) * (2 * Real.pi * σ ^ 2) ^ (-(ℓ : ℝ) / 2) =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    have hcast : (k : ℝ) + (ℓ : ℝ) = (d : ℝ) := by exact_mod_cast hkℓ
    linarith
  have h2 : Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, hnorm]
    congr 1
    ring
  calc
    (2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) *
        ((2 * Real.pi * σ ^ 2) ^ (-(ℓ : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) * (2 * Real.pi * σ ^ 2) ^ (-(ℓ : ℝ) / 2)) *
        (Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))) := by ring
    _ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
      rw [h1, h2]

lemma measurePreserving_centeredGaussian_split {k ℓ d : ℕ} (hkℓ : k + ℓ = d)
    {σ : ℝ} (hσ : 0 < σ) (W : Submodule ℝ (Euc d))
    (e₁ : Euc k ≃ₗᵢ[ℝ] Wᗮ) (e₂ : Euc ℓ ≃ₗᵢ[ℝ] W) :
    MeasurePreserving (fun p : Euc k × Euc ℓ => (e₁ p.1 : Euc d) + (e₂ p.2 : Euc d))
      ((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) (centeredGaussian d σ) := by
  let splitMap : Euc k × Euc ℓ → Euc d := fun p => (e₁ p.1 : Euc d) + (e₂ p.2 : Euc d)
  let Ψ : WithLp 2 (Euc k × Euc ℓ) ≃ₗᵢ[ℝ] Euc d := by
    let L : WithLp 2 (Euc k × Euc ℓ) →ₗ[ℝ] Euc d :=
      { toFun := fun q => (e₁ q.fst : Euc d) + (e₂ q.snd : Euc d)
        map_add' := fun x y => by
          change (e₁ (x.fst + y.fst) : Euc d) + (e₂ (x.snd + y.snd) : Euc d) = _
          simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun r x => by
          change (e₁ (r • x.fst) : Euc d) + (e₂ (r • x.snd) : Euc d) =
            r • ((e₁ x.fst : Euc d) + (e₂ x.snd : Euc d))
          rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add] }
    have hnorm : ∀ q : WithLp 2 (Euc k × Euc ℓ), ‖L q‖ = ‖q‖ := by
      intro q
      have horth : inner ℝ (e₁ q.fst : Euc d) (e₂ q.snd : Euc d) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W _).mp (e₁ q.fst).2 _ (e₂ q.snd).2
      have horth' : inner ℝ (e₂ q.snd : Euc d) (e₁ q.fst : Euc d) = 0 := by
        rw [real_inner_comm, horth]
      have hsq : ‖L q‖ ^ 2 = ‖q‖ ^ 2 := by
        change ‖(e₁ q.fst : Euc d) + (e₂ q.snd : Euc d)‖ ^ 2 = ‖q‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          horth, horth', add_zero, zero_add,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have hn1 : ‖(e₁ q.fst : Euc d)‖ = ‖q.fst‖ := e₁.norm_map _
        have hn2 : ‖(e₂ q.snd : Euc d)‖ = ‖q.snd‖ := e₂.norm_map _
        rw [hn1, hn2, WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (L q), norm_nonneg q]
    have hinj : Function.Injective L := by
      intro z₁ z₂ heq
      have h0 : ‖L (z₁ - z₂)‖ = 0 := by rw [map_sub, heq, sub_self, norm_zero]
      rw [hnorm] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hfin : Module.finrank ℝ (WithLp 2 (Euc k × Euc ℓ)) = Module.finrank ℝ (Euc d) := by
      have h1 : Module.finrank ℝ (WithLp 2 (Euc k × Euc ℓ)) =
          Module.finrank ℝ (Euc k × Euc ℓ) := (WithLp.linearEquiv 2 ℝ (Euc k × Euc ℓ)).finrank_eq
      rw [h1, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, hkℓ]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
    exact { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, norm_map' := hnorm }
  have hfactor : splitMap = Ψ ∘ (WithLp.toLp 2 : Euc k × Euc ℓ → WithLp 2 (Euc k × Euc ℓ)) := rfl
  have hvol : MeasurePreserving splitMap (volume.prod volume) (volume : Measure (Euc d)) := by
    rw [hfactor]
    exact Ψ.measurePreserving.comp (WithLp.volume_preserving_toLp (Euc k) (Euc ℓ))
  have hsplit_meas : Measurable splitMap :=
    ((continuous_subtype_val.comp e₁.continuous).comp continuous_fst).add
      ((continuous_subtype_val.comp e₂.continuous).comp continuous_snd) |>.measurable
  have hnorm_split : ∀ p : Euc k × Euc ℓ, ‖splitMap p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    intro ⟨u, v⟩
    have horth : inner ℝ (e₁ u : Euc d) (e₂ v : Euc d) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (e₁ u).2 _ (e₂ v).2
    have horth' : inner ℝ (e₂ v : Euc d) (e₁ u : Euc d) = 0 := by rw [real_inner_comm, horth]
    change ‖(e₁ u : Euc d) + (e₂ v : Euc d)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hn1 : ‖(e₁ u : Euc d)‖ = ‖u‖ := e₁.norm_map u
    have hn2 : ‖(e₂ v : Euc d)‖ = ‖v‖ := e₂.norm_map v
    rw [hn1, hn2]
  refine ⟨hsplit_meas, ?_⟩
  rw [centeredGaussian_eq_withDensity hσ, centeredGaussian_eq_withDensity hσ,
    centeredGaussian_eq_withDensity hσ]
  ext s hs
  rw [Measure.map_apply hsplit_meas hs, withDensity_apply _ hs]
  have hprod_wd :
      (volume.withDensity (gaussianDensity k σ)).prod (volume.withDensity (gaussianDensity ℓ σ)) =
      (volume.prod volume).withDensity (fun p : Euc k × Euc ℓ =>
        gaussianDensity k σ p.1 * gaussianDensity ℓ σ p.2) :=
    prod_withDensity₀ (measurable_gaussianDensity k σ).aemeasurable
      (measurable_gaussianDensity ℓ σ).aemeasurable
  rw [hprod_wd, withDensity_apply _ (hsplit_meas hs)]
  have hd_eq : ∀ p : Euc k × Euc ℓ,
      gaussianDensity k σ p.1 * gaussianDensity ℓ σ p.2 = gaussianDensity d σ (splitMap p) :=
    fun p => gaussianDensity_mul_split hkℓ hσ (hnorm_split p)
  simp_rw [hd_eq]
  have hemb : MeasurableEmbedding splitMap := by
    rw [hfactor]
    exact Ψ.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Euc k × Euc ℓ)).measurableEmbedding
  exact hvol.setLIntegral_comp_preimage_emb hemb (gaussianDensity d σ) s

lemma integrable_id_centeredGaussian (d : ℕ) (σ : ℝ) :
    Integrable (id : Euc d → Euc d) (centeredGaussian d σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hpi : Integrable (fun x : Fin d → ℝ => (WithLp.equiv 2 (Fin d → ℝ)).symm x)
      (Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
    have hcoord : ∀ i : Fin d,
        Integrable (fun x : Fin d → ℝ => x i)
          (Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
      intro i
      have hmp : MeasurePreserving (fun x : Fin d → ℝ => x i)
          (Measure.pi fun _ : Fin d => gaussianReal 0 v)
          (gaussianReal 0 v) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) i
      have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      exact hmp.integrable_comp_of_integrable hid
    have hsum : Integrable (fun x : Fin d → ℝ => ∑ i : Fin d, ‖x i‖)
        (Measure.pi fun _ : Fin d => gaussianReal 0 v) :=
      integrable_finsetSum _ fun i _ => (hcoord i).norm
    refine hsum.mono' (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ ^ 2 ≤ (∑ i : Fin d, ‖x i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ (∑ j : Fin d, ‖x j‖) * ‖x i‖ := fun i =>
        by
          have hle : ‖x i‖ ≤ ∑ j : Fin d, ‖x j‖ :=
            Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
          nlinarith [norm_nonneg (x i)]
      calc
        ∑ i : Fin d, ‖((WithLp.equiv 2 (Fin d → ℝ)).symm x) i‖ ^ 2
          = ∑ i : Fin d, ‖x i‖ ^ 2 := rfl
        _ ≤ ∑ i : Fin d, (∑ j : Fin d, ‖x j‖) * ‖x i‖ := Finset.sum_le_sum fun i _ => h1 i
        _ = (∑ j : Fin d, ‖x j‖) ^ 2 := by rw [← Finset.mul_sum, sq]
    have hnn : 0 ≤ ∑ i : Fin d, ‖x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (x i)
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm x)]
  have hmeas : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  unfold centeredGaussian
  exact (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr hpi

/-! ### Part 3: Helper Lemmas for the Centroid-Slice Jensen Proof -/

private lemma mul_log_ge_sub_one {u : ℝ} (hu : 0 ≤ u) : u - 1 ≤ u * Real.log u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have h := Real.add_one_le_exp (-Real.log u)
    rw [Real.exp_neg, Real.exp_log hpos] at h
    have h1 : u * (-Real.log u + 1) ≤ u * u⁻¹ := mul_le_mul_of_nonneg_left h hu
    rw [mul_inv_cancel₀ (ne_of_gt hpos)] at h1
    linarith

private lemma neg_inv_exp_le_mul_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -Real.exp (-1) ≤ x * Real.log x ∧ x * Real.log x ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp; positivity
    · have h := mul_log_ge_sub_one (u := x * Real.exp 1) (by positivity)
      rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h
      have h1 : x * Real.exp 1 * Real.log x ≥ -1 := by linarith
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hexp))
      rw [Real.exp_neg]
      have h3 : x * Real.exp 1 * Real.log x * (Real.exp 1)⁻¹ = x * Real.log x := by
        field_simp
      linarith
  · rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)

private lemma exists_subspace_orth_vec {d : ℕ} (V : Submodule ℝ (Euc d)) (μ : Euc d)
    {ℓ : ℕ} (hℓ : ℓ + 1 ≤ Module.finrank ℝ V) :
    ∃ W : Submodule ℝ (Euc d), W ≤ V ∧ Module.finrank ℝ W = ℓ ∧
      ∀ w ∈ W, inner ℝ μ w = 0 := by
  let φ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => inner ℝ μ (v : Euc d)
      map_add' := fun x y => by simp [inner_add_right]
      map_smul' := fun r x => by simp [real_inner_smul_right] }
  let K : Submodule ℝ V := LinearMap.ker φ
  have hker : Module.finrank ℝ V ≤ Module.finrank ℝ K + 1 := by
    have h : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ K = Module.finrank ℝ V :=
      LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      calc
        Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    omega
  have hK_ge : ℓ ≤ Module.finrank ℝ K := by omega
  let bK := stdOrthonormalBasis ℝ K
  let vecs : Fin ℓ → K := fun i => bK (Fin.castLE hK_ge i)
  have hli : LinearIndependent ℝ vecs :=
    bK.toBasis.linearIndependent.comp (Fin.castLE hK_ge) (Fin.castLE_injective hK_ge)
  let W' : Submodule ℝ K := Submodule.span ℝ (Set.range vecs)
  have hW'_dim : Module.finrank ℝ W' = ℓ := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let W : Submodule ℝ (Euc d) := (W'.map K.subtype).map V.subtype
  have hW_dim : Module.finrank ℝ W = ℓ := by
    have hr1 : LinearMap.range (K.subtype.comp W'.subtype) = W'.map K.subtype := by
      ext x; simp [LinearMap.mem_range, Submodule.mem_map]
    have h1 : Module.finrank ℝ (W'.map K.subtype) = Module.finrank ℝ W' := by
      rw [← hr1]
      exact (LinearEquiv.ofInjective (K.subtype.comp W'.subtype)
        (K.injective_subtype.comp W'.injective_subtype)).finrank_eq.symm
    have hr2 : LinearMap.range (V.subtype.comp (W'.map K.subtype).subtype) = W := by
      ext x; simp [W, LinearMap.mem_range, Submodule.mem_map]
    have h2 : Module.finrank ℝ W = Module.finrank ℝ (W'.map K.subtype) := by
      rw [← hr2]
      exact (LinearEquiv.ofInjective (V.subtype.comp (W'.map K.subtype).subtype)
        (V.injective_subtype.comp (W'.map K.subtype).injective_subtype)).finrank_eq.symm
    rw [h2, h1, hW'_dim]
  refine ⟨W, ?_, hW_dim, fun w hw => ?_⟩
  · rintro w ⟨v, _, rfl⟩
    exact v.2
  · rcases hw with ⟨v, ⟨k, _, rfl⟩, rfl⟩
    exact k.2

/-! ### Part 4: General Gaussian Central-Slice Inequality and Theorem 3.6 -/

/-- General Gaussian central-slice inequality (`proj_lift.tex:384–416`, `graph_capacity.tex:186–195`):
for every closed convex `C ⊂ ℝ^d`, `n`-plane `P`, `ℓ` with `ℓ + 1 ≤ d - n`, and `σ > 0`,
there exists an `ℓ`-plane `W ≤ Pᗮ` such that for every `k` with `k + ℓ = d` and every linear
isometry `e : Euc k ≃ₗᵢ[ℝ] Wᗮ`, `γ_{d, σ}(C) ≤ γ_{k, σ}(e⁻¹(C))`. -/
theorem gaussian_central_slice_general
    {d n ℓ : ℕ} (hℓ : ℓ + 1 ≤ d - n)
    {C : Set (Euc d)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ W : Submodule ℝ (Euc d), W ≤ Pᗮ ∧ Module.finrank ℝ W = ℓ ∧
      ∀ (k : ℕ) (hk : k + ℓ = d) (e : Euc k ≃ₗᵢ[ℝ] Wᗮ),
        centeredGaussian d σ C ≤ centeredGaussian k σ {x : Euc k | (e x : Euc d) ∈ C} := by
  have hPperp_dim : Module.finrank ℝ Pᗮ = d - n := by
    have h := Submodule.finrank_add_finrank_orthogonal P
    rw [finrank_euclideanSpace_fin, hP] at h
    omega
  have hℓ_le : ℓ + 1 ≤ Module.finrank ℝ Pᗮ := hPperp_dim ▸ hℓ
  by_cases hp0 : centeredGaussian d σ C = 0
  · obtain ⟨W, hWP, hWdim, _⟩ := exists_subspace_orth_vec Pᗮ 0 hℓ_le
    exact ⟨W, hWP, hWdim, fun k _ e => by rw [hp0]; exact bot_le⟩
  · have hp_lt_top : centeredGaussian d σ C < ⊤ := measure_lt_top _ _
    let p : ℝ := (centeredGaussian d σ C).toReal
    have hp_pos : 0 < p := ENNReal.toReal_pos hp0 (ne_of_lt hp_lt_top)
    have hC_meas : MeasurableSet C := hC_closed.measurableSet
    let μ : Euc d := p⁻¹ • ∫ z in C, z ∂(centeredGaussian d σ)
    obtain ⟨W, hWP, hWdim, hW_orth⟩ := exists_subspace_orth_vec Pᗮ μ hℓ_le
    refine ⟨W, hWP, hWdim, fun k hk e₁ => ?_⟩
    let e₂ : Euc ℓ ≃ₗᵢ[ℝ] W := ((stdOrthonormalBasis ℝ W).reindex (finCongr hWdim)).repr.symm
    let Φ : Euc k × Euc ℓ → Euc d := fun q => (e₁ q.1 : Euc d) + (e₂ q.2 : Euc d)
    have hmp : MeasurePreserving Φ ((centeredGaussian k σ).prod (centeredGaussian ℓ σ))
        (centeredGaussian d σ) :=
      measurePreserving_centeredGaussian_split hk hσ W e₁ e₂
    let fE : Euc ℓ → ℝ≥0∞ := fun v => centeredGaussian k σ {u : Euc k | Φ (u, v) ∈ C}
    let f : Euc ℓ → ℝ := fun v => (fE v).toReal
    have hfE_le1 : ∀ v, fE v ≤ 1 := fun v => by
      calc fE v ≤ centeredGaussian k σ Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
    have hfE_ne_top : ∀ v, fE v ≠ ⊤ := fun v => ne_of_lt (lt_of_le_of_lt (hfE_le1 v) ENNReal.one_lt_top)
    have hf_nonneg : ∀ v, 0 ≤ f v := fun _ => ENNReal.toReal_nonneg
    have hf_le1 : ∀ v, f v ≤ 1 := fun v => by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hfE_le1 v)
    have hΦ_cont : Continuous Φ :=
      ((continuous_subtype_val.comp e₁.continuous).comp continuous_fst).add
        ((continuous_subtype_val.comp e₂.continuous).comp continuous_snd)
    have hpreC_closed : IsClosed (Φ ⁻¹' C) := hC_closed.preimage hΦ_cont
    have hpreC_meas : MeasurableSet (Φ ⁻¹' C) := hpreC_closed.measurableSet
    have hfE_eq_lint : ∀ v, fE v = ∫⁻ u, (Φ ⁻¹' C).indicator 1 (u, v) ∂(centeredGaussian k σ) := by
      intro v
      dsimp only [fE]
      have hsec_m : MeasurableSet {u : Euc k | Φ (u, v) ∈ C} :=
        hpreC_meas.preimage (measurable_id.prodMk measurable_const)
      rw [← lintegral_indicator_one hsec_m]
      refine lintegral_congr fun u => ?_
      by_cases hu : Φ (u, v) ∈ C <;> simp [hu]
    have hfE_meas : Measurable fE := by
      have h1 : Measurable (fun v => ∫⁻ u, (Φ ⁻¹' C).indicator 1 (u, v) ∂(centeredGaussian k σ)) :=
        (measurable_const.indicator hpreC_meas).lintegral_prod_left'
      simpa [← hfE_eq_lint] using h1
    have hf_meas : Measurable f := hfE_meas.ennreal_toReal
    -- Step 1: Fubini integral of f is p
    have hlint_fE : ∫⁻ v, fE v ∂(centeredGaussian ℓ σ) = centeredGaussian d σ C := by
      have h1 : centeredGaussian d σ C =
          ((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) (Φ ⁻¹' C) :=
        (hmp.measure_preimage hC_meas.nullMeasurableSet).symm
      rw [h1, Measure.prod_apply_symm hpreC_meas]
      rfl
    have hf_int : Integrable f (centeredGaussian ℓ σ) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hf_nonneg v)]; exact hf_le1 v)
    have hint_f : ∫ v, f v ∂(centeredGaussian ℓ σ) = p := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
        hf_meas.aestronglyMeasurable]
      have hcongr : (fun v => ENNReal.ofReal (f v)) = fE := by
        ext v; exact ENNReal.ofReal_toReal (hfE_ne_top v)
      rw [hcongr, hlint_fE]
    -- Step 2: Mean zero of weighted coordinate ∫ v, f v • v = 0
    have hmean_zero : ∫ v, f v • v ∂(centeredGaussian ℓ σ) = 0 := by
      apply ext_inner_right ℝ
      intro w
      rw [inner_zero_left]
      have hid_int : Integrable (fun z : Euc d => inner ℝ (e₂ w : Euc d) z)
          (centeredGaussian d σ) :=
        (integrable_id_centeredGaussian d σ).inner_const (e₂ w : Euc d) |>.congr
          (Filter.Eventually.of_forall fun z => real_inner_comm (e₂ w : Euc d) z)
      have hpull : ∫ z in C, inner ℝ (e₂ w : Euc d) z ∂(centeredGaussian d σ) =
          ∫ q in Φ ⁻¹' C, inner ℝ (e₂ w : Euc d) (Φ q)
            ∂((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) := by
        rw [← integral_indicator hC_meas, ← integral_indicator hpreC_meas]
        have hcomp : ∫ z, C.indicator (fun z => inner ℝ (e₂ w : Euc d) z) z ∂(centeredGaussian d σ) =
            ∫ q, C.indicator (fun z => inner ℝ (e₂ w : Euc d) z) (Φ q)
              ∂((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) := by
          rw [← hmp.map_eq,
            integral_map hmp.measurable.aemeasurable
              ((hid_int.indicator hC_meas).aestronglyMeasurable.mono_measure (le_of_eq hmp.map_eq))]
        rw [hcomp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        by_cases hq : Φ q ∈ C <;> simp [hq]
      have hinner_Φ : ∀ q : Euc k × Euc ℓ, inner ℝ (e₂ w : Euc d) (Φ q) = inner ℝ w q.2 := by
        intro ⟨u, v⟩
        change inner ℝ (e₂ w : Euc d) ((e₁ u : Euc d) + (e₂ v : Euc d)) = inner ℝ w v
        rw [inner_add_right, (Submodule.mem_orthogonal W _).mp (e₁ u).2 _ (e₂ w).2, zero_add]
        exact e₂.inner_map_map w v
      have hLHS_zero : ∫ z in C, inner ℝ (e₂ w : Euc d) z ∂(centeredGaussian d σ) = 0 := by
        have hcomm : ∫ z in C, inner ℝ (e₂ w : Euc d) z ∂(centeredGaussian d σ) =
            inner ℝ (e₂ w : Euc d) (∫ z in C, z ∂(centeredGaussian d σ)) := by
          have h1 := integral_inner (𝕜 := ℝ)
            ((integrable_id_centeredGaussian d σ).integrableOn (s := C)) (e₂ w : Euc d)
          simpa only [real_inner_comm, id_eq] using h1
        rw [hcomm]
        have hμ0 : inner ℝ μ (e₂ w : Euc d) = 0 := hW_orth (e₂ w : Euc d) (e₂ w).2
        rw [real_inner_comm] at hμ0
        dsimp only [μ] at hμ0
        rw [real_inner_smul_right] at hμ0
        exact (mul_eq_zero.mp hμ0).resolve_left (inv_ne_zero (ne_of_gt hp_pos))
      have hint_prod : Integrable (fun q : Euc k × Euc ℓ =>
          (Φ ⁻¹' C).indicator (fun q => inner ℝ w q.2) q)
          ((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) := by
        have h1 : Integrable (C.indicator (fun z => inner ℝ (e₂ w : Euc d) z))
            (centeredGaussian d σ) := hid_int.indicator hC_meas
        have h2 := hmp.integrable_comp_of_integrable h1
        refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
        by_cases hq : Φ q ∈ C <;> simp [hq, hinner_Φ]
      have hfub := MeasureTheory.integral_prod_symm _ hint_prod
      have hslice : ∀ v : Euc ℓ,
          ∫ u : Euc k, (Φ ⁻¹' C).indicator (fun q => inner ℝ w q.2) (u, v)
            ∂(centeredGaussian k σ) = f v * inner ℝ w v := by
        intro v
        have hEq : (fun u : Euc k => (Φ ⁻¹' C).indicator (fun q => inner ℝ w q.2) (u, v)) =
            {u : Euc k | Φ (u, v) ∈ C}.indicator (fun _ => inner ℝ w v) := by
          ext u; by_cases hu : Φ (u, v) ∈ C <;> simp [hu]
        have hsec_m : MeasurableSet {u : Euc k | Φ (u, v) ∈ C} :=
          hpreC_meas.preimage (measurable_id.prodMk measurable_const)
        rw [hEq, integral_indicator_const (inner ℝ w v) hsec_m]
        simp [Measure.real, f, fE, smul_eq_mul]
      have h0 : ∫ v : Euc ℓ, f v * inner ℝ w v ∂(centeredGaussian ℓ σ) = 0 := by
        calc
          ∫ v : Euc ℓ, f v * inner ℝ w v ∂(centeredGaussian ℓ σ)
            = ∫ v : Euc ℓ, ∫ u : Euc k,
                (Φ ⁻¹' C).indicator (fun q => inner ℝ w q.2) (u, v) ∂(centeredGaussian k σ)
                ∂(centeredGaussian ℓ σ) := by simp_rw [hslice]
          _ = ∫ q, (Φ ⁻¹' C).indicator (fun q => inner ℝ w q.2) q
                ∂((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) := hfub.symm
          _ = ∫ q in Φ ⁻¹' C, inner ℝ (e₂ w : Euc d) (Φ q)
                ∂((centeredGaussian k σ).prod (centeredGaussian ℓ σ)) := by
              rw [integral_indicator hpreC_meas]
              exact setIntegral_congr_fun hpreC_meas fun q _ => (hinner_Φ q).symm
          _ = ∫ z in C, inner ℝ (e₂ w : Euc d) z ∂(centeredGaussian d σ) := hpull.symm
          _ = 0 := hLHS_zero
      have hfv_int : Integrable (fun v : Euc ℓ => f v • v) (centeredGaussian ℓ σ) := by
        refine (integrable_id_centeredGaussian ℓ σ).norm.mono'
          (hf_meas.aestronglyMeasurable.smul aestronglyMeasurable_id)
          (Filter.Eventually.of_forall fun v => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hf_nonneg v)]
        exact mul_le_of_le_one_left (norm_nonneg v) (hf_le1 v)
      have hcomm2 := integral_inner (𝕜 := ℝ) hfv_int w
      rw [real_inner_comm, ← hcomm2]
      simpa only [real_inner_smul_right] using h0
    -- Step 3: Log-concavity of f via Prékopa–Leindler
    have hf_logconc : ∀ v₁ v₂ : Euc ℓ, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f v₁ ^ (1 - θ) * f v₂ ^ θ ≤ f ((1 - θ) • v₁ + θ • v₂) := by
      intro v₁ v₂ θ hθ0 hθ1
      let F : Euc k → ℝ≥0∞ := fun u =>
        {u : Euc k | Φ (u, v₁) ∈ C}.indicator (gaussianDensity k σ) u
      let G : Euc k → ℝ≥0∞ := fun u =>
        {u : Euc k | Φ (u, v₂) ∈ C}.indicator (gaussianDensity k σ) u
      let H : Euc k → ℝ≥0∞ := fun u =>
        {u : Euc k | Φ (u, (1 - θ) • v₁ + θ • v₂) ∈ C}.indicator (gaussianDensity k σ) u
      have hmeas_sec : ∀ v : Euc ℓ, MeasurableSet {u : Euc k | Φ (u, v) ∈ C} := fun v =>
        hpreC_meas.preimage (measurable_id.prodMk measurable_const)
      have hF_m : Measurable F := (measurable_gaussianDensity k σ).indicator (hmeas_sec v₁)
      have hG_m : Measurable G := (measurable_gaussianDensity k σ).indicator (hmeas_sec v₂)
      have hH_m : Measurable H :=
        (measurable_gaussianDensity k σ).indicator (hmeas_sec ((1 - θ) • v₁ + θ • v₂))
      have hpt : ∀ u₁ u₂ : Euc k, F u₁ ^ (1 - θ) * G u₂ ^ θ ≤ H ((1 - θ) • u₁ + θ • u₂) := by
        intro u₁ u₂
        by_cases hu₁ : Φ (u₁, v₁) ∈ C
        · by_cases hu₂ : Φ (u₂, v₂) ∈ C
          · have hu_comb : Φ ((1 - θ) • u₁ + θ • u₂, (1 - θ) • v₁ + θ • v₂) ∈ C := by
              have hlin : Φ ((1 - θ) • u₁ + θ • u₂, (1 - θ) • v₁ + θ • v₂) =
                  (1 - θ) • Φ (u₁, v₁) + θ • Φ (u₂, v₂) := by
                dsimp only [Φ]
                rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
                  Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
                  Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
                module
              rw [hlin]
              exact hC_conv hu₁ hu₂ (le_of_lt (sub_pos.mpr hθ1)) (le_of_lt hθ0) (by ring)
            have hFu₁ : F u₁ = gaussianDensity k σ u₁ :=
              indicator_of_mem (show u₁ ∈ {u : Euc k | Φ (u, v₁) ∈ C} from hu₁) _
            have hGu₂ : G u₂ = gaussianDensity k σ u₂ :=
              indicator_of_mem (show u₂ ∈ {u : Euc k | Φ (u, v₂) ∈ C} from hu₂) _
            have hHu : H ((1 - θ) • u₁ + θ • u₂) =
                gaussianDensity k σ ((1 - θ) • u₁ + θ • u₂) :=
              indicator_of_mem (show (1 - θ) • u₁ + θ • u₂ ∈
                {u : Euc k | Φ (u, (1 - θ) • v₁ + θ • v₂) ∈ C} from hu_comb) _
            rw [hFu₁, hGu₂, hHu]
            unfold gaussianDensity
            have h2pi : 0 < (2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) := by positivity
            rw [ENNReal.ofReal_rpow_of_pos (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.mul_rpow (le_of_lt h2pi) (le_of_lt (Real.exp_pos _)),
              Real.mul_rpow (le_of_lt h2pi) (le_of_lt (Real.exp_pos _)),
              ← Real.exp_mul, ← Real.exp_mul]
            have hc_eq : ((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ (1 - θ) *
                ((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ θ =
                (2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) := by
              rw [← Real.rpow_add h2pi]
              simp
            have hnorm_conv : ‖(1 - θ) • u₁ + θ • u₂‖ ^ 2 ≤
                (1 - θ) * ‖u₁‖ ^ 2 + θ * ‖u₂‖ ^ 2 := by
              have htri : ‖(1 - θ) • u₁ + θ • u₂‖ ≤ (1 - θ) * ‖u₁‖ + θ * ‖u₂‖ := by
                calc
                  ‖(1 - θ) • u₁ + θ • u₂‖ ≤ ‖(1 - θ) • u₁‖ + ‖θ • u₂‖ := norm_add_le _ _
                  _ = (1 - θ) * ‖u₁‖ + θ * ‖u₂‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                      Real.norm_of_nonneg (by linarith)]
              have hsq1 : ‖(1 - θ) • u₁ + θ • u₂‖ ^ 2 ≤ ((1 - θ) * ‖u₁‖ + θ * ‖u₂‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
              have hsq2 : ((1 - θ) * ‖u₁‖ + θ * ‖u₂‖) ^ 2 ≤
                  (1 - θ) * ‖u₁‖ ^ 2 + θ * ‖u₂‖ ^ 2 := by
                have hdiff : (1 - θ) * ‖u₁‖ ^ 2 + θ * ‖u₂‖ ^ 2 -
                    ((1 - θ) * ‖u₁‖ + θ * ‖u₂‖) ^ 2 =
                    (1 - θ) * θ * (‖u₁‖ - ‖u₂‖) ^ 2 := by ring
                have hnn : 0 ≤ (1 - θ) * θ * (‖u₁‖ - ‖u₂‖) ^ 2 := by
                  have h1 : 0 ≤ 1 - θ := by linarith
                  positivity
                linarith
              exact le_trans hsq1 hsq2
            have hexp_le :
                Real.exp (-‖u₁‖ ^ 2 / (2 * σ ^ 2) * (1 - θ)) *
                Real.exp (-‖u₂‖ ^ 2 / (2 * σ ^ 2) * θ) ≤
                Real.exp (-‖(1 - θ) • u₁ + θ • u₂‖ ^ 2 / (2 * σ ^ 2)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hdenom : 0 < 2 * σ ^ 2 := by positivity
              have hlhs : -‖u₁‖ ^ 2 / (2 * σ ^ 2) * (1 - θ) + -‖u₂‖ ^ 2 / (2 * σ ^ 2) * θ =
                  -(((1 - θ) * ‖u₁‖ ^ 2 + θ * ‖u₂‖ ^ 2)) / (2 * σ ^ 2) := by ring
              rw [hlhs, div_le_div_iff_of_pos_right hdenom]
              linarith
            calc
              ((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ (1 - θ) *
                  Real.exp (-‖u₁‖ ^ 2 / (2 * σ ^ 2) * (1 - θ)) *
                (((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ θ *
                  Real.exp (-‖u₂‖ ^ 2 / (2 * σ ^ 2) * θ))
                = (((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ (1 - θ) *
                    ((2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2)) ^ θ) *
                  (Real.exp (-‖u₁‖ ^ 2 / (2 * σ ^ 2) * (1 - θ)) *
                    Real.exp (-‖u₂‖ ^ 2 / (2 * σ ^ 2) * θ)) := by ring
              _ ≤ (2 * Real.pi * σ ^ 2) ^ (-(k : ℝ) / 2) *
                  Real.exp (-‖(1 - θ) • u₁ + θ • u₂‖ ^ 2 / (2 * σ ^ 2)) := by
                rw [hc_eq]
                exact mul_le_mul_of_nonneg_left hexp_le (le_of_lt h2pi)
          · have hGu₂ : G u₂ = 0 :=
              indicator_of_notMem (show u₂ ∉ {u : Euc k | Φ (u, v₂) ∈ C} from hu₂) _
            rw [hGu₂, ENNReal.zero_rpow_of_pos hθ0, mul_zero]
            exact bot_le
        · have hFu₁ : F u₁ = 0 :=
            indicator_of_notMem (show u₁ ∉ {u : Euc k | Φ (u, v₁) ∈ C} from hu₁) _
          rw [hFu₁, ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ1), zero_mul]
          exact bot_le
      have hpl := prekopa_leindler_euc_convex hθ0 hθ1 hF_m hG_m hH_m hpt
      have hEq : ∀ v : Euc ℓ,
          ∫⁻ u, {u : Euc k | Φ (u, v) ∈ C}.indicator (gaussianDensity k σ) u = fE v := fun v => by
        dsimp only [fE]
        rw [centeredGaussian_eq_withDensity hσ, withDensity_apply _ (hmeas_sec v),
          lintegral_indicator (hmeas_sec v)]
      rw [hEq v₁, hEq v₂, hEq ((1 - θ) • v₁ + θ • v₂)] at hpl
      have htoReal := ENNReal.toReal_mono (hfE_ne_top _) hpl
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
      exact htoReal
    -- Step 4: Upper semicontinuity of f via Fatou on complement indicator
    have hE_closed : IsClosed {q : Euc ℓ × ℝ | Real.exp q.2 ≤ f q.1} := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq q hseq_mem hseq_lim
      have hseq_v : Filter.Tendsto (fun n => (seq n).1) Filter.atTop (nhds q.1) :=
        continuous_fst.continuousAt.tendsto.comp hseq_lim
      have hseq_t : Filter.Tendsto (fun n => (seq n).2) Filter.atTop (nhds q.2) :=
        continuous_snd.continuousAt.tendsto.comp hseq_lim
      have hlim_exp : Filter.Tendsto (fun n => Real.exp (seq n).2) Filter.atTop (nhds (Real.exp q.2)) :=
        Real.continuous_exp.continuousAt.tendsto.comp hseq_t
      have hfatou : ENNReal.ofReal (Real.exp q.2) ≤ fE q.1 := by
        have hcomp_le : ∀ u : Euc k,
            ({u : Euc k | Φ (u, q.1) ∈ C}ᶜ).indicator (1 : Euc k → ℝ≥0∞) u ≤
            Filter.liminf (fun n => ({u : Euc k | Φ (u, (seq n).1) ∈ C}ᶜ).indicator
              (1 : Euc k → ℝ≥0∞) u) Filter.atTop := by
          intro u
          by_cases hu : Φ (u, q.1) ∈ C
          · simp [hu]
          · have hopen : IsOpen (Φ ⁻¹' C)ᶜ := hpreC_closed.isOpen_compl
            have hmem : (u, q.1) ∈ (Φ ⁻¹' C)ᶜ := hu
            have htend : Filter.Tendsto (fun n => (u, (seq n).1)) Filter.atTop (nhds (u, q.1)) :=
              tendsto_const_nhds.prodMk_nhds hseq_v
            have hev : ∀ᶠ (n : ℕ) in Filter.atTop, (u, (seq n).1) ∈ (Φ ⁻¹' C)ᶜ :=
              hopen.mem_nhds hmem |> htend.eventually
            have hev1 : ∀ᶠ (n : ℕ) in Filter.atTop,
                ({u : Euc k | Φ (u, (seq n).1) ∈ C}ᶜ).indicator (1 : Euc k → ℝ≥0∞) u = 1 :=
              hev.mono fun n hn => indicator_of_mem hn 1
            rw [indicator_of_mem (show u ∈ {u : Euc k | Φ (u, q.1) ∈ C}ᶜ from hu),
              Pi.one_apply, Filter.liminf_congr hev1, Filter.liminf_const]
        have hfat := MeasureTheory.lintegral_liminf_le
          (μ := centeredGaussian k σ) (u := Filter.atTop)
          (f := fun (n : ℕ) (u : Euc k) =>
            ({u : Euc k | Φ (u, (seq n).1) ∈ C}ᶜ).indicator (1 : Euc k → ℝ≥0∞) u)
          (fun n => measurable_const.indicator
            (hpreC_meas.preimage (measurable_id.prodMk measurable_const)).compl)
        have hcompl_eq : ∀ v : Euc ℓ,
            ∫⁻ u, ({u : Euc k | Φ (u, v) ∈ C}ᶜ).indicator (1 : Euc k → ℝ≥0∞) u
              ∂(centeredGaussian k σ) = 1 - fE v := fun v => by
          have hsec_m : MeasurableSet {u : Euc k | Φ (u, v) ∈ C} :=
            hpreC_meas.preimage (measurable_id.prodMk measurable_const)
          rw [lintegral_indicator_one hsec_m.compl, measure_compl hsec_m (measure_ne_top _ _),
            measure_univ]
        have h1 : 1 - fE q.1 ≤ Filter.liminf (fun n => 1 - fE (seq n).1) Filter.atTop := by
          calc
            1 - fE q.1 = ∫⁻ u, ({u : Euc k | Φ (u, q.1) ∈ C}ᶜ).indicator (1 : Euc k → ℝ≥0∞) u
                ∂(centeredGaussian k σ) := (hcompl_eq q.1).symm
            _ ≤ ∫⁻ u, Filter.liminf (fun n => ({u : Euc k | Φ (u, (seq n).1) ∈ C}ᶜ).indicator
                (1 : Euc k → ℝ≥0∞) u) Filter.atTop ∂(centeredGaussian k σ) :=
              lintegral_mono hcomp_le
            _ ≤ Filter.liminf (fun n => ∫⁻ u, ({u : Euc k | Φ (u, (seq n).1) ∈ C}ᶜ).indicator
                (1 : Euc k → ℝ≥0∞) u ∂(centeredGaussian k σ)) Filter.atTop := hfat
            _ = Filter.liminf (fun n => 1 - fE (seq n).1) Filter.atTop := by
              simp_rw [hcompl_eq]
        have hle_seq : ∀ n, ENNReal.ofReal (Real.exp (seq n).2) ≤ fE (seq n).1 := fun n => by
          have := ENNReal.ofReal_le_ofReal (hseq_mem n)
          rwa [ENNReal.ofReal_toReal (hfE_ne_top _)] at this
        have hlim_sub_exp : Filter.Tendsto (fun n => 1 - ENNReal.ofReal (Real.exp (seq n).2))
            Filter.atTop (nhds (1 - ENNReal.ofReal (Real.exp q.2))) :=
          ENNReal.Tendsto.sub tendsto_const_nhds
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_exp)
            (Or.inl ENNReal.one_ne_top)
        have h1_le : 1 - fE q.1 ≤ 1 - ENNReal.ofReal (Real.exp q.2) := by
          calc
            1 - fE q.1 ≤ Filter.liminf (fun n => 1 - fE (seq n).1) Filter.atTop := h1
            _ ≤ Filter.liminf (fun n => 1 - ENNReal.ofReal (Real.exp (seq n).2)) Filter.atTop :=
              Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
                tsub_le_tsub_left (hle_seq n) 1)
            _ = 1 - ENNReal.ofReal (Real.exp q.2) := hlim_sub_exp.liminf_eq
        have hexp_le1 : ENNReal.ofReal (Real.exp q.2) ≤ 1 := by
          have hle1_seq : ∀ n, Real.exp (seq n).2 ≤ 1 := fun n => le_trans (hseq_mem n) (hf_le1 _)
          have : Real.exp q.2 ≤ 1 := le_of_tendsto' hlim_exp hle1_seq
          simpa using ENNReal.ofReal_le_ofReal this
        have hsub : ∀ a b : ℝ≥0∞, a ≤ 1 → b ≤ 1 → 1 - b ≤ 1 - a → a ≤ b := fun a b ha hb h => by
          have h' : b + (1 - b) ≤ b + (1 - a) := add_le_add_right h b
          rw [add_tsub_cancel_of_le hb] at h'
          have h1' : 1 + a ≤ b + (1 - a) + a := add_le_add_left h' a
          rw [add_assoc, tsub_add_cancel_of_le ha] at h1'
          exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
            (by rwa [add_comm 1 a] at h1')
        exact hsub _ _ hexp_le1 (hfE_le1 q.1) h1_le
      have hreal_fatou : Real.exp q.2 ≤ f q.1 := by
        have := ENNReal.toReal_mono (hfE_ne_top q.1) hfatou
        rwa [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at this
      exact hreal_fatou
    -- Step 5: Convexity of hypograph E
    have hE_conv : Convex ℝ {q : Euc ℓ × ℝ | Real.exp q.2 ≤ f q.1} := by
      rintro ⟨v₁, t₁⟩ h1 ⟨v₂, t₂⟩ h2 a b ha hb hab
      change Real.exp (a * t₁ + b * t₂) ≤ f (a • v₁ + b • v₂)
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using h2
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using h1
        · have hb_lt1 : b < 1 := by linarith
          have ha_eq : a = 1 - b := by linarith
          subst ha_eq
          calc
            Real.exp ((1 - b) * t₁ + b * t₂)
              = Real.exp t₁ ^ (1 - b) * Real.exp t₂ ^ b := by
                rw [Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, mul_comm t₁, mul_comm t₂]
            _ ≤ f v₁ ^ (1 - b) * f v₂ ^ b :=
                mul_le_mul (Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) h1 (le_of_lt ha_pos))
                  (Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) h2 (le_of_lt hb_pos))
                  (by positivity) (by positivity)
            _ ≤ f ((1 - b) • v₁ + b • v₂) := hf_logconc v₁ v₂ b hb_pos hb_lt1
    -- Step 6: Conditional probability measure ν and Convex.integral_mem
    let wDensNN : Euc ℓ → ℝ≥0 := fun v => ⟨f v / p, div_nonneg (hf_nonneg v) (le_of_lt hp_pos)⟩
    let wDens : Euc ℓ → ℝ≥0∞ := fun v => (wDensNN v : ℝ≥0∞)
    let ν : Measure (Euc ℓ) := (centeredGaussian ℓ σ).withDensity wDens
    have hwDensNN_meas : Measurable wDensNN := (hf_meas.div_const p).subtype_mk
    have hwDens_meas : Measurable wDens := hwDensNN_meas.coe_nnreal_ennreal
    have hwDens_eq : ∀ v, wDens v = ENNReal.ofReal (f v / p) := fun v => by
      dsimp only [wDens, wDensNN]
      exact (ENNReal.ofReal_eq_coe_nnreal (div_nonneg (hf_nonneg v) (le_of_lt hp_pos))).symm
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hEq : (fun v => wDens v) = fun v => ENNReal.ofReal p⁻¹ * fE v := by
        ext v
        rw [hwDens_eq v, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hp_pos)),
          ENNReal.ofReal_toReal (hfE_ne_top v)]
      rw [hEq, lintegral_const_mul _ hfE_meas, hlint_fE,
        ← ENNReal.ofReal_toReal (ne_of_lt hp_lt_top),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hp_pos)),
        inv_mul_cancel₀ (ne_of_gt hp_pos), ENNReal.ofReal_one]
    have hν_v_int : Integrable (fun v : Euc ℓ => v) ν := by
      rw [integrable_withDensity_iff_integrable_smul₀ hwDensNN_meas.aemeasurable]
      have hcongr : (fun v : Euc ℓ => wDensNN v • v) = fun v => (p⁻¹ * f v) • v := by
        funext v
        rw [NNReal.smul_def]
        change (f v / p) • v = (p⁻¹ * f v) • v
        rw [div_eq_inv_mul]
      rw [hcongr]
      refine ((integrable_id_centeredGaussian ℓ σ).norm.const_mul p⁻¹).mono'
        ((hf_meas.const_mul p⁻¹).aestronglyMeasurable.smul aestronglyMeasurable_id)
        (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) (hf_nonneg v))]
      calc
        p⁻¹ * f v * ‖v‖ ≤ p⁻¹ * 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf_le1 v)
            (inv_nonneg.mpr (le_of_lt hp_pos))) (norm_nonneg v)
        _ = p⁻¹ * ‖v‖ := by ring
    have hν_log_int : Integrable (fun v : Euc ℓ => Real.log (f v)) ν := by
      rw [integrable_withDensity_iff_integrable_smul₀ hwDensNN_meas.aemeasurable]
      have hcongr : (fun v : Euc ℓ => wDensNN v • Real.log (f v)) =
          fun v => p⁻¹ * (f v * Real.log (f v)) := by
        ext v
        change (f v / p) * Real.log (f v) = p⁻¹ * (f v * Real.log (f v))
        ring
      rw [hcongr]
      refine (integrable_const (p⁻¹ * Real.exp (-1))).mono'
        ((hf_meas.mul hf_meas.log).const_mul p⁻¹).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      have hbd := neg_inv_exp_le_mul_log (hf_nonneg v) (hf_le1 v)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)),
        abs_of_nonpos hbd.2]
      exact mul_le_mul_of_nonneg_left (by linarith [hbd.1]) (inv_nonneg.mpr (le_of_lt hp_pos))
    have hν_ae_pos : ∀ᵐ v ∂ν, 0 < f v := by
      rw [ae_iff]
      have hsub : {v : Euc ℓ | ¬ 0 < f v} ⊆ {v : Euc ℓ | f v = 0} := fun v hv =>
        le_antisymm (not_lt.mp hv) (hf_nonneg v)
      refine measure_mono_null hsub ?_
      have hmeas0 : MeasurableSet {v : Euc ℓ | f v = 0} := hf_meas (measurableSet_singleton 0)
      dsimp only [ν]
      rw [withDensity_apply _ hmeas0]
      refine setLIntegral_eq_zero hmeas0 fun v hv => ?_
      rw [hwDens_eq v, mem_setOf_eq.mp hv]
      simp
    have hν_ae_mem : ∀ᵐ v ∂ν, (v, Real.log (f v)) ∈ {q : Euc ℓ × ℝ | Real.exp q.2 ≤ f q.1} := by
      filter_upwards [hν_ae_pos] with v hv
      change Real.exp (Real.log (f v)) ≤ f v
      rw [Real.exp_log hv]
    have hpair_int : Integrable (fun v : Euc ℓ => (v, Real.log (f v))) ν :=
      hν_v_int.prodMk hν_log_int
    have hmem := hE_conv.integral_mem hE_closed hν_ae_mem hpair_int
    have hfst : (∫ v, (v, Real.log (f v)) ∂ν).1 = 0 := by
      have h1 : (∫ v, (v, Real.log (f v)) ∂ν).1 = ∫ v, v ∂ν :=
        ((ContinuousLinearMap.fst ℝ (Euc ℓ) ℝ).integral_comp_comm hpair_int).symm
      rw [h1]
      rw [integral_withDensity_eq_integral_toReal_smul hwDens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
      have hcongr : (fun v : Euc ℓ => (wDens v).toReal • v) = fun v => p⁻¹ • (f v • v) := by
        funext v
        rw [hwDens_eq v, ENNReal.toReal_ofReal (div_nonneg (hf_nonneg v) (le_of_lt hp_pos)),
          smul_smul, div_eq_inv_mul]
      rw [hcongr, integral_smul, hmean_zero, smul_zero]
    have hsnd : (∫ v, (v, Real.log (f v)) ∂ν).2 = ∫ v, Real.log (f v) ∂ν :=
      ((ContinuousLinearMap.snd ℝ (Euc ℓ) ℝ).integral_comp_comm hpair_int).symm
    change Real.exp (∫ v, (v, Real.log (f v)) ∂ν).2 ≤ f (∫ v, (v, Real.log (f v)) ∂ν).1 at hmem
    rw [hfst, hsnd] at hmem
    -- Step 7: Lower bound ∫ log f dν ≥ log p via u log u ≥ u - 1
    have hlog_ge : Real.log p ≤ ∫ v, Real.log (f v) ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hwDens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
      have hpt_ge : ∀ v : Euc ℓ,
          f v / p - 1 + (f v / p) * Real.log p ≤ (wDens v).toReal • Real.log (f v) := by
        intro v
        rw [hwDens_eq v, smul_eq_mul,
          ENNReal.toReal_ofReal (div_nonneg (hf_nonneg v) (le_of_lt hp_pos))]
        rcases eq_or_lt_of_le (hf_nonneg v) with hv0 | hv_pos
        · simp [← hv0]
        · have h := mul_log_ge_sub_one (u := f v / p) (div_nonneg (le_of_lt hv_pos) (le_of_lt hp_pos))
          rw [Real.log_div (ne_of_gt hv_pos) (ne_of_gt hp_pos)] at h
          linarith
      have hLHS_int : Integrable (fun v : Euc ℓ => f v / p - 1 + (f v / p) * Real.log p)
          (centeredGaussian ℓ σ) :=
        ((hf_int.div_const p).sub (integrable_const 1)).add ((hf_int.div_const p).mul_const _)
      have hRHS_int : Integrable (fun v : Euc ℓ => (wDens v).toReal • Real.log (f v))
          (centeredGaussian ℓ σ) := by
        have h := (integrable_withDensity_iff_integrable_smul₀ hwDensNN_meas.aemeasurable).mp hν_log_int
        exact h.congr (Filter.Eventually.of_forall fun v => by
          dsimp only
          rw [NNReal.smul_def, hwDens_eq v,
            ENNReal.toReal_ofReal (div_nonneg (hf_nonneg v) (le_of_lt hp_pos))]
          rfl)
      have hint_le := integral_mono hLHS_int hRHS_int hpt_ge
      have hLHS_val : ∫ v : Euc ℓ, (f v / p - 1 + (f v / p) * Real.log p)
          ∂(centeredGaussian ℓ σ) = Real.log p := by
        have h1 : ∫ v : Euc ℓ, ((f v / p - 1) + (f v / p) * Real.log p) ∂(centeredGaussian ℓ σ) =
            (∫ v : Euc ℓ, (f v / p - 1) ∂(centeredGaussian ℓ σ)) +
            (∫ v : Euc ℓ, (f v / p) * Real.log p ∂(centeredGaussian ℓ σ)) :=
          integral_add ((hf_int.div_const p).sub (integrable_const 1))
            ((hf_int.div_const p).mul_const (Real.log p))
        have h2 : ∫ v : Euc ℓ, (f v / p - 1) ∂(centeredGaussian ℓ σ) =
            (∫ v : Euc ℓ, f v / p ∂(centeredGaussian ℓ σ)) -
            (∫ _ : Euc ℓ, (1 : ℝ) ∂(centeredGaussian ℓ σ)) :=
          integral_sub (hf_int.div_const p) (integrable_const 1)
        rw [h1, h2, integral_div, integral_const, integral_mul_const, integral_div,
          hint_f, div_self (ne_of_gt hp_pos)]
        simp [Measure.real]
      linarith
    have hp_le_f0 : p ≤ f 0 := by
      calc
        p = Real.exp (Real.log p) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp (∫ v, Real.log (f v) ∂ν) := Real.exp_le_exp.mpr hlog_ge
        _ ≤ f 0 := hmem
    have hset_eq : {x : Euc k | (e₁ x : Euc d) ∈ C} = {u : Euc k | Φ (u, 0) ∈ C} := by
      ext u; simp [Φ]
    rw [hset_eq]
    change centeredGaussian d σ C ≤ fE 0
    rw [← ENNReal.ofReal_toReal (ne_of_lt hp_lt_top), ← ENNReal.ofReal_toReal (hfE_ne_top 0)]
    exact ENNReal.ofReal_le_ofReal hp_le_f0

/-- **Theorem 3.6 (`ip:thm:gaussian-slice`, `proj_lift.tex:384–416`)**:
Let `C ⊂ ℝ^d` be a closed convex set, let `P ⊂ ℝ^d` be an `n`-dimensional linear subspace with
`m = d - n ≥ 5`, and set `ℓ = m - 4`. Then for every `σ > 0` there exists an `ℓ`-plane
`W ⊆ Pᗮ` such that `γ_{n + 4, σ}(C ∩ Wᗮ) ≥ γ_{d, σ}(C)`. -/
theorem thm_3_6_gaussian_slice
    {d n : ℕ} (_hn : 1 ≤ n) (hm : n + 5 ≤ d)
    {C : Set (Euc d)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {P : Submodule ℝ (Euc d)} (hP : Module.finrank ℝ P = n)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ W : Submodule ℝ (Euc d), W ≤ Pᗮ ∧ Module.finrank ℝ W = d - n - 4 ∧
      ∀ (e : Euc (n + 4) ≃ₗᵢ[ℝ] Wᗮ),
        centeredGaussian d σ C ≤ centeredGaussian (n + 4) σ {x : Euc (n + 4) | (e x : Euc d) ∈ C} := by
  obtain ⟨W, hWP, hWdim, hW⟩ :=
    gaussian_central_slice_general (d := d) (n := n) (ℓ := d - n - 4) (by omega)
      hC_closed hC_conv hP hσ
  exact ⟨W, hWP, hWdim, fun e => hW (n + 4) (by omega) e⟩

end MSS251.GaussianSlice

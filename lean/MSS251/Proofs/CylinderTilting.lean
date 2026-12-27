-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Proofs.GaussianSlice
public import MSS251.Proofs.InverseProfiles
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# MSS251.Proofs.CylinderTilting

Unconditional proof of the **Cylinder Tilting** comparison (`graph_capacity.tex:69–108`):
for `1 ≤ n ≤ d`, an `n`-plane `E ⊆ ℝ^d`, a closed convex polyhedron `A ⊆ E`, and any `n`-plane
`P ⊆ ℝ^d`, the cylinder `C = {z ∈ B^d : Π_E z ∈ A}` satisfies
`μHE[n](A ∩ B_E) ≤ A_P(C)`.

Structure:
- Part 0: Polyhedra, polar Bochner integration, and zero spherical measure of polyhedron frontiers.
- Part 1: Prékopa–Leindler spherical second-moment bound (`graph_capacity.tex:72–87`).
- Part 2: One-angle cylinder tilting monotonicity on `[0, π/2]` (`graph_capacity.tex:89–108`).
- Part 3: Principal angles via spectral decomposition of `Π_E|_P` and full `n`-angle tilting.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.GaussianSlice MSS251.InverseProfiles

namespace MSS251.CylinderTilting

/-! ### Part 0: Polyhedra, Polar Bochner Integral, and Zero Spherical Measure of Hyperplane Slices -/

/-- A closed convex polyhedron in `Euc n`: a finite intersection of closed half-spaces. -/
def IsPolyhedron {n : ℕ} (A : Set (Euc n)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Euc n) (c : Fin m → ℝ),
    A = {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j}

lemma IsPolyhedron.isClosed {n : ℕ} {A : Set (Euc n)} (hA : IsPolyhedron A) : IsClosed A := by
  rcases hA with ⟨m, a, c, rfl⟩
  have heq : {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j} =
      ⋂ j : Fin m, {x : Euc n | inner ℝ (a j) x ≤ c j} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma IsPolyhedron.convex {n : ℕ} {A : Set (Euc n)} (hA : IsPolyhedron A) : Convex ℝ A := by
  rcases hA with ⟨m, a, c, rfl⟩
  intro x hx y hy s t hs ht hst j
  simp only [mem_setOf_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    s * inner ℝ (a j) x + t * inner ℝ (a j) y
      ≤ s * c j + t * c j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) hs) (mul_le_mul_of_nonneg_left (hy j) ht)
    _ = (s + t) * c j := (add_mul s t (c j)).symm
    _ = c j := by rw [hst, one_mul]

private lemma integral_volumeIoiPow_eq {k : ℕ} (g : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), g r.1 ∂Measure.volumeIoiPow k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * g x := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const k).real_toNNReal),
    MeasureTheory.integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ k) • g a)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx_pos : 0 < x := hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx_pos.le k), smul_eq_mul]

/-- Polar-coordinate Bochner integration on `Euc n` (`n ≥ 1`). -/
lemma polar_integral_eq {n : ℕ} (hn : 1 ≤ n) {f : Euc n → ℝ} (hf : Integrable f volume) :
    ∫ x : Euc n, f x =
      ∫ ω : Metric.sphere (0 : Euc n) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • (ω : Euc n)))
        ∂((volume : Measure (Euc n)).toSphere) := by
  haveI : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  let H := homeomorphUnitSphereProd (Euc n)
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (Euc n)))
  have hsub0 : ∫ x : Euc n, f x =
      ∫ x : ({(0 : Euc n)}ᶜ : Set (Euc n)), f (x : Euc n)
        ∂((volume : Measure (Euc n)).comap Subtype.val) := by
    rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton 0).compl f]
    have hcompl : ({(0 : Euc n)}ᶜ : Set (Euc n)) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ, compl_compl]
      exact measure_singleton 0
    rw [setIntegral_congr_set hcompl, setIntegral_univ]
  rw [hsub0]
  have hf_sub : Integrable (fun x : ({(0 : Euc n)}ᶜ : Set (Euc n)) => f (x : Euc n))
      ((volume : Measure (Euc n)).comap Subtype.val) := by
    have hmp_sub : MeasurePreserving (Subtype.val : ({(0 : Euc n)}ᶜ : Set (Euc n)) → Euc n)
        ((volume : Measure (Euc n)).comap Subtype.val) (volume.restrict {(0 : Euc n)}ᶜ) :=
      MeasureTheory.measurePreserving_subtype_coe (measurableSet_singleton 0).compl
    exact (hmp_sub.integrable_comp_emb
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl)).mpr hf.integrableOn
  let g : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ) → ℝ := fun p => f (p.2.1 • (p.1 : Euc n))
  have hg_comp : g ∘ H = (fun x : ({(0 : Euc n)}ᶜ : Set (Euc n)) => f (x : Euc n)) := by
    ext x
    change f (((H x).2 : ℝ) • ((H x).1 : Euc n)) = f (x : Euc n)
    have hcoe : ((H x).2 : ℝ) • ((H x).1 : Euc n) = (x : Euc n) := by
      have h1 := congrArg Subtype.val (H.symm_apply_apply x)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h1
      exact h1
    rw [hcoe]
  have hg_int : Integrable g
      ((volume : Measure (Euc n)).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
    rw [← hmp.integrable_comp_emb H.measurableEmbedding]
    change Integrable (g ∘ H) _
    rwa [hg_comp]
  have hcomp : ∫ x : ({(0 : Euc n)}ᶜ : Set (Euc n)), f (x : Euc n)
      ∂((volume : Measure (Euc n)).comap Subtype.val) =
      ∫ p, g p ∂((volume : Measure (Euc n)).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1))) := by
    have h1 := hmp.integral_comp H.measurableEmbedding g
    change ∫ x, (g ∘ H) x ∂_ = _ at h1
    rwa [hg_comp] at h1
  rw [hcomp, MeasureTheory.integral_prod g hg_int, finrank_euclideanSpace_fin]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_volumeIoiPow_eq (fun r => f (r • (ω : Euc n)))

/-- In dimension `n ≥ 2`, the intersection of the unit sphere with any affine hyperplane
`{ω : ⟨a, ω⟩ = c}` (`a ≠ 0`) has zero `toSphere` measure. -/
lemma toSphere_inner_eq_zero {n : ℕ} (hn : 2 ≤ n) {a : Euc n} (ha : a ≠ 0) (c : ℝ) :
    (volume : Measure (Euc n)).toSphere
      {ω : Metric.sphere (0 : Euc n) 1 | inner ℝ a (ω : Euc n) = c} = 0 := by
  haveI : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  let S₀ : Set (Metric.sphere (0 : Euc n) 1) := {ω | inner ℝ a (ω : Euc n) = c}
  let E : Set (Euc n) := {x | x ≠ 0 ∧ (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ inner ℝ a x = c * ‖x‖}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {x : Euc n | x ≠ 0} := (measurableSet_singleton 0).compl
    have h2 : MeasurableSet {x : Euc n | (1 / 2 : ℝ) ≤ ‖x‖} :=
      isClosed_le continuous_const continuous_norm |>.measurableSet
    have h3 : MeasurableSet {x : Euc n | ‖x‖ ≤ (1 : ℝ)} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    have h4 : MeasurableSet {x : Euc n | inner ℝ a x = c * ‖x‖} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
        |>.measurableSet
    exact h1.inter (h2.inter (h3.inter h4))
  -- Step 1: Prove `volume E = 0` via orthogonal split `ℝ · u ⊕ (ℝ · u)ᗮ`.
  have hvolE : volume E = 0 := by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : Euc n := ‖a‖⁻¹ • a
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, abs_of_pos ha_pos, inv_mul_cancel₀ (ne_of_gt ha_pos)]
    let γ : ℝ := c / ‖a‖
    let L : Submodule ℝ (Euc n) := Submodule.span ℝ ({u} : Set (Euc n))
    have hL_dim : Module.finrank ℝ L = 1 := by
      have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
      exact finrank_span_singleton hu_ne
    have hLp_dim : Module.finrank ℝ Lᗮ = n - 1 := by
      have h := Submodule.finrank_add_finrank_orthogonal L
      rw [finrank_euclideanSpace_fin, hL_dim] at h; omega
    let eL : Euc 1 ≃ₗᵢ[ℝ] L :=
      { toLinearEquiv :=
          { toFun := fun t => ⟨t 0 • u, Submodule.smul_mem L (t 0) (Submodule.subset_span rfl)⟩
            invFun := fun v => WithLp.toLp 2 fun _ : Fin 1 => inner ℝ u (v : Euc n)
            map_add' := fun t₁ t₂ => by apply Subtype.ext; simp [add_smul]
            map_smul' := fun r t => by apply Subtype.ext; simp [mul_smul]
            left_inv := fun t => by
              ext i; fin_cases i
              change inner ℝ u (t 0 • u) = t 0
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
            right_inv := fun v => by
              apply Subtype.ext
              rcases Submodule.mem_span_singleton.mp v.2 with ⟨r, hr⟩
              change inner ℝ u (v : Euc n) • u = (v : Euc n)
              rw [← hr, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
                mul_one] }
        norm_map' := fun t => by
          change ‖t 0 • u‖ = ‖t‖
          rw [norm_smul, hu_norm, mul_one]
          have hsq : ‖t‖ ^ 2 = (t 0) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_one]
          have h1 : ‖t 0‖ = |t 0| := rfl
          rw [h1]
          nlinarith [sq_abs (t 0), norm_nonneg t, abs_nonneg (t 0)] }
    let eLp : Euc (n - 1) ≃ₗᵢ[ℝ] Lᗮ :=
      ((stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr hLp_dim)).repr.symm
    let Φ : Euc 1 × Euc (n - 1) → Euc n := fun q => (eL q.1 : Euc n) + (eLp q.2 : Euc n)
    have hmp := measurePreserving_volume_split (d := n) (by omega : 1 + (n - 1) = n) L eL eLp
    rw [← hmp.measure_preimage hE_meas.nullMeasurableSet]
    have hΦ_inner : ∀ (t : Euc 1) (y : Euc (n - 1)), inner ℝ u (Φ (t, y)) = t 0 := by
      intro t y
      change inner ℝ u (t 0 • u + (eLp y : Euc n)) = t 0
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
        mul_one, (Submodule.mem_orthogonal L _).mp (eLp y).2 u (Submodule.subset_span rfl),
        add_zero]
    have hΦ_norm_sq : ∀ (t : Euc 1) (y : Euc (n - 1)), ‖Φ (t, y)‖ ^ 2 = (t 0) ^ 2 + ‖y‖ ^ 2 := by
      intro t y
      have horth : inner ℝ (eL t : Euc n) (eLp y : Euc n) = 0 :=
        (Submodule.mem_orthogonal L _).mp (eLp y).2 _ (eL t).2
      have horth' : inner ℝ (eLp y : Euc n) (eL t : Euc n) = 0 := by rw [real_inner_comm, horth]
      change ‖(eL t : Euc n) + (eLp y : Euc n)‖ ^ 2 = (t 0) ^ 2 + ‖y‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      change ‖t 0 • u‖ ^ 2 + ‖eLp y‖ ^ 2 = (t 0) ^ 2 + ‖y‖ ^ 2
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs, eLp.norm_map]
    have hmem_eq : ∀ (t : Euc 1) (y : Euc (n - 1)), (t, y) ∈ Φ ⁻¹' E →
        (t 0) ^ 2 = γ ^ 2 * ((t 0) ^ 2 + ‖y‖ ^ 2) ∧ 0 < (t 0) ^ 2 + ‖y‖ ^ 2 := by
      intro t y hty
      rcases hty with ⟨hne, hlo, _, heq⟩
      have hu_eq : inner ℝ u (Φ (t, y)) = γ * ‖Φ (t, y)‖ := by
        dsimp only [u, γ]
        rw [real_inner_smul_left, heq]
        field_simp [ne_of_gt ha_pos]
      rw [hΦ_inner t y] at hu_eq
      have hsq : (t 0) ^ 2 = γ ^ 2 * ‖Φ (t, y)‖ ^ 2 := by
        calc
          (t 0) ^ 2 = (γ * ‖Φ (t, y)‖) ^ 2 := by rw [hu_eq]
          _ = γ ^ 2 * ‖Φ (t, y)‖ ^ 2 := by ring
      rw [hΦ_norm_sq t y] at hsq
      refine ⟨hsq, ?_⟩
      have : (0 : ℝ) < ‖Φ (t, y)‖ := by linarith
      rw [← hΦ_norm_sq t y]
      exact pow_pos this 2
    by_cases hγ1 : 1 < |γ|
    · have hempty : Φ ⁻¹' E = ∅ := by
        ext ⟨t, y⟩
        simp only [mem_empty_iff_false, iff_false]
        intro hty
        obtain ⟨hsq, hpos⟩ := hmem_eq t y hty
        have hγ2 : 1 < γ ^ 2 := by nlinarith [sq_abs γ]
        have h1 : (t 0) ^ 2 ≥ γ ^ 2 * (t 0) ^ 2 := by nlinarith [sq_nonneg ‖y‖]
        have ht0 : t 0 = 0 := by nlinarith [sq_nonneg (t 0)]
        rw [ht0, zero_pow two_ne_zero, zero_add] at hsq hpos
        nlinarith [sq_nonneg ‖y‖]
      rw [hempty, measure_empty]
    · push Not at hγ1
      by_cases hγeq : |γ| = 1
      · have hsub : Φ ⁻¹' E ⊆ Set.univ ×ˢ ({(0 : Euc (n - 1))} : Set (Euc (n - 1))) := by
          rintro ⟨t, y⟩ hty
          obtain ⟨hsq, _⟩ := hmem_eq t y hty
          have hγ2 : γ ^ 2 = 1 := by nlinarith [sq_abs γ]
          rw [hγ2, one_mul] at hsq
          have hy0 : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
          exact ⟨trivial, norm_eq_zero.mp hy0⟩
        refine measure_mono_null hsub ?_
        haveI : Nontrivial (Euc (n - 1)) := by
          have : 0 < Module.finrank ℝ (Euc (n - 1)) := by rw [finrank_euclideanSpace_fin]; omega
          exact Module.nontrivial_of_finrank_pos this
        rw [Measure.prod_prod, measure_singleton, mul_zero]
      · have hγlt : |γ| < 1 := lt_of_le_of_ne hγ1 hγeq
        have h1m : 0 < 1 - γ ^ 2 := by nlinarith [sq_abs γ, abs_nonneg γ]
        have hΦ_meas : MeasurableSet (Φ ⁻¹' E) := by
          have hcont : Continuous Φ :=
            (continuous_subtype_val.comp eL.continuous |>.comp continuous_fst).add
              (continuous_subtype_val.comp eLp.continuous |>.comp continuous_snd)
          exact hE_meas.preimage hcont.measurable
        rw [Measure.prod_apply_symm hΦ_meas]
        have hslice0 : ∀ y : Euc (n - 1), volume ((fun t => (t, y)) ⁻¹' (Φ ⁻¹' E)) = 0 := by
          intro y
          let r : ℝ := Real.sqrt (γ ^ 2 / (1 - γ ^ 2)) * ‖y‖
          let w₁ : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 => r
          let w₂ : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 => -r
          have hsub : (fun t => (t, y)) ⁻¹' (Φ ⁻¹' E) ⊆ ({w₁, w₂} : Set (Euc 1)) := by
            intro t ht
            obtain ⟨hsq, _⟩ := hmem_eq t y ht
            have ht_sq : (t 0) ^ 2 = r ^ 2 := by
              dsimp only [r]
              rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg γ) (le_of_lt h1m))]
              field_simp [ne_of_gt h1m]
              linarith
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht_sq with hpos | hneg
            · left; ext i; fin_cases i; exact hpos
            · right; ext i; fin_cases i; exact hneg
          exact measure_mono_null hsub (Set.toFinite ({w₁, w₂} : Set (Euc 1)) |>.measure_zero volume)
        have hcongr : ∫⁻ y : Euc (n - 1), volume ((fun t => (t, y)) ⁻¹' (Φ ⁻¹' E)) =
            ∫⁻ _ : Euc (n - 1), (0 : ℝ≥0∞) := lintegral_congr hslice0
        rw [hcongr, lintegral_zero]
  -- Step 2: Express `volume E` in polar coordinates to get `toSphere S₀ = 0`.
  let H := homeomorphUnitSphereProd (Euc n)
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (Euc n)))
  let E_sub : Set ({(0 : Euc n)}ᶜ : Set (Euc n)) := Subtype.val ⁻¹' E
  let J : Set (Ioi (0 : ℝ)) := {r | (1 / 2 : ℝ) ≤ r.1 ∧ r.1 ≤ 1}
  have hJ_meas : MeasurableSet J :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet.inter
      (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hS₀_meas : MeasurableSet S₀ :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hpre : H ⁻¹' (S₀ ×ˢ J) = E_sub := by
    ext ⟨x, hx0⟩
    simp only [mem_preimage, mem_prod, S₀, J, E_sub, E, mem_setOf_eq]
    have hnorm : ((H ⟨x, hx0⟩).2 : ℝ) = ‖x‖ := by simp [H, homeomorphUnitSphereProd, homeomorphSphereProd]
    have hdir : ((H ⟨x, hx0⟩).1 : Euc n) = ‖x‖⁻¹ • x := by
      simp [H, homeomorphUnitSphereProd, homeomorphSphereProd, smul_eq_mul]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hnorm, hdir, real_inner_smul_right]
    constructor
    · rintro ⟨heq, hlo, hhi⟩
      refine ⟨hx0, hlo, hhi, ?_⟩
      have hmul : ‖x‖ * (‖x‖⁻¹ * inner ℝ a x) = ‖x‖ * c := congrArg (‖x‖ * ·) heq
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxpos), one_mul, mul_comm] at hmul
      exact hmul
    · rintro ⟨_, hlo, hhi, heq⟩
      refine ⟨?_, hlo, hhi⟩
      rw [heq]
      field_simp [ne_of_gt hxpos]
  have hvol_sub : ((volume : Measure (Euc n)).comap Subtype.val) E_sub = 0 := by
    have hmp_sub : MeasurePreserving (Subtype.val : ({(0 : Euc n)}ᶜ : Set (Euc n)) → Euc n)
        ((volume : Measure (Euc n)).comap Subtype.val) (volume.restrict {(0 : Euc n)}ᶜ) :=
      MeasureTheory.measurePreserving_subtype_coe (measurableSet_singleton 0).compl
    have h1 := hmp_sub.measure_preimage hE_meas.nullMeasurableSet
    rw [h1, Measure.restrict_apply hE_meas]
    exact measure_mono_null inter_subset_left hvolE
  have hprod0 :
      (volume : Measure (Euc n)).toSphere S₀ *
        Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1) J = 0 := by
    rw [← Measure.prod_prod, ← hmp.measure_preimage (hS₀_meas.prod hJ_meas).nullMeasurableSet, hpre]
    exact hvol_sub
  have hJ_pos : Measure.volumeIoiPow (Module.finrank ℝ (Euc n) - 1) J ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    intro h0
    have h1 : Measure.volumeIoiPow (n - 1) (Iio (⟨1, by norm_num⟩ : Ioi (0 : ℝ))) =
        ENNReal.ofReal ((1 : ℝ) ^ n / n) := by
      have h := Measure.volumeIoiPow_apply_Iio (n - 1) (⟨1, by norm_num⟩ : Ioi (0 : ℝ))
      have hn1 : n - 1 + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
      simpa [hn1, hcast] using h
    have h2 : Measure.volumeIoiPow (n - 1) (Iio (⟨3 / 4, by norm_num⟩ : Ioi (0 : ℝ))) =
        ENNReal.ofReal ((3 / 4 : ℝ) ^ n / n) := by
      have h := Measure.volumeIoiPow_apply_Iio (n - 1) (⟨3 / 4, by norm_num⟩ : Ioi (0 : ℝ))
      have hn1 : n - 1 + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
      simpa [hn1, hcast] using h
    have hcov : Iio (⟨1, by norm_num⟩ : Ioi (0 : ℝ)) ⊆
        Iio (⟨3 / 4, by norm_num⟩ : Ioi (0 : ℝ)) ∪ J := by
      intro r hr
      rcases lt_or_ge (r : ℝ) (3 / 4 : ℝ) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨by linarith, le_of_lt hr⟩
    have hle := le_trans (measure_mono (μ := Measure.volumeIoiPow (n - 1)) hcov)
      (measure_union_le (μ := Measure.volumeIoiPow (n - 1)) _ _)
    rw [h1, h2, h0, add_zero] at hle
    have hlt : (3 / 4 : ℝ) ^ n / n < (1 : ℝ) ^ n / n := by
      have hpow : (3 / 4 : ℝ) ^ n < (1 : ℝ) ^ n := by
        rw [one_pow]
        exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      exact div_lt_div_of_pos_right hpow (by positivity)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    linarith
  exact (mul_eq_zero.mp hprod0).resolve_right hJ_pos

/-- For any nonempty polyhedron `A ⊆ Euc n` (`n ≥ 2`) and any radius `R > 0`, the set of unit
directions `ω` where `R • ω ∈ frontier A` has zero `toSphere` measure. -/
lemma toSphere_frontier_polyhedron_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Euc n)} (hA : IsPolyhedron A) (hne : A.Nonempty) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Euc n)).toSphere
      {ω : Metric.sphere (0 : Euc n) 1 | R • (ω : Euc n) ∈ frontier A} = 0 := by
  have hA_closed : IsClosed A := hA.isClosed
  rcases hA with ⟨m, a, c, rfl⟩
  rcases hne with ⟨x₀, hx₀⟩
  let S : Finset (Fin m) := Finset.univ.filter fun j => a j ≠ 0
  have hsub : {ω : Metric.sphere (0 : Euc n) 1 |
        R • (ω : Euc n) ∈ frontier {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j}} ⊆
      ⋃ j ∈ S, {ω : Metric.sphere (0 : Euc n) 1 | inner ℝ (a j) (ω : Euc n) = c j / R} := by
    intro ω hω
    have hmemA : R • (ω : Euc n) ∈ {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j} := by
      have := hω.1
      rwa [hA_closed.closure_eq] at this
    have hnotint : R • (ω : Euc n) ∉ interior {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j} :=
      hω.2
    by_contra hnot
    simp only [mem_iUnion, mem_setOf_eq, not_exists] at hnot
    have hstrict : ∀ j ∈ S, inner ℝ (a j) (R • (ω : Euc n)) < c j := by
      intro j hj
      have hle := hmemA j
      have hne_eq : inner ℝ (a j) (R • (ω : Euc n)) ≠ c j := by
        intro heq
        apply hnot j hj
        rw [real_inner_smul_right] at heq
        exact eq_div_of_mul_eq (ne_of_gt hR) (by linarith)
      exact lt_of_le_of_ne hle hne_eq
    let U : Set (Euc n) := ⋂ j ∈ S, {x : Euc n | inner ℝ (a j) x < c j}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun j _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hU_sub : U ⊆ {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j} := by
      intro x hx j
      by_cases haj : a j = 0
      · have h0 := hx₀ j
        simp only [mem_setOf_eq, haj, inner_zero_left] at h0 ⊢
        exact h0
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩
        have hxj : inner ℝ (a j) x < c j := (Set.mem_iInter₂.mp hx) j hjS
        exact le_of_lt hxj
    have hmem_int : R • (ω : Euc n) ∈ interior {x : Euc n | ∀ j : Fin m, inner ℝ (a j) x ≤ c j} :=
      mem_interior.mpr ⟨U, hU_sub, hU_open, by simpa [U] using hstrict⟩
    exact hnotint hmem_int
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff S.countable_toSet).mpr fun j hj => ?_
  exact toSphere_inner_eq_zero hn (Finset.mem_filter.mp hj).2 (c j / R)

/-! ### Part 1: Prékopa–Leindler Spherical Second-Moment Bound (`graph_capacity.tex:72–87`) -/

private lemma max_add_sub_two_max (a b : ℝ) :
    max (a + b) 0 + max (a - b) 0 - 2 * max a 0 = max (|b| - |a|) 0 := by
  rcases le_total b 0 with hb | hb
  · rw [abs_of_nonpos hb]
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha, max_eq_right ha]
      rcases le_total (a - b) 0 with hab | hab
      · rw [max_eq_right hab, max_eq_right (by linarith : a + b ≤ 0),
          max_eq_right (by linarith : -b - -a ≤ 0)]
        ring
      · rw [max_eq_left hab, max_eq_right (by linarith : a + b ≤ 0),
          max_eq_left (by linarith : 0 ≤ -b - -a)]
        ring
    · rw [abs_of_nonneg ha, max_eq_left ha]
      rcases le_total (a + b) 0 with hab | hab
      · rw [max_eq_right hab, max_eq_left (by linarith : 0 ≤ a - b),
          max_eq_left (by linarith : 0 ≤ -b - a)]
        ring
      · rw [max_eq_left hab, max_eq_left (by linarith : 0 ≤ a - b),
          max_eq_right (by linarith : -b - a ≤ 0)]
        ring
  · rw [abs_of_nonneg hb]
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha, max_eq_right ha]
      rcases le_total (a + b) 0 with hab | hab
      · rw [max_eq_right hab, max_eq_right (by linarith : a - b ≤ 0),
          max_eq_right (by linarith : b - -a ≤ 0)]
        ring
      · rw [max_eq_left hab, max_eq_right (by linarith : a - b ≤ 0),
          max_eq_left (by linarith : 0 ≤ b - -a)]
        ring
    · rw [abs_of_nonneg ha, max_eq_left ha]
      rcases le_total (a - b) 0 with hab | hab
      · rw [max_eq_right hab, max_eq_left (by linarith : 0 ≤ a + b),
          max_eq_left (by linarith : 0 ≤ b - a)]
        ring
      · rw [max_eq_left hab, max_eq_left (by linarith : 0 ≤ a + b),
          max_eq_right (by linarith : b - a ≤ 0)]
        ring

private lemma triangle_integral {a R S₀ : ℝ} (hR : 0 < R) (hS : |a| / R ≤ S₀) :
    ∫ s in Icc (-S₀) S₀, max (2 * |a| - 2 * R * |s|) 0 = 2 * a ^ 2 / R := by
  have hS0 : 0 ≤ S₀ := le_trans (div_nonneg (abs_nonneg a) (le_of_lt hR)) hS
  have hIcc : ∫ s in Icc (-S₀) S₀, max (2 * |a| - 2 * R * |s|) 0 =
      ∫ s in (-S₀)..S₀, max (2 * |a| - 2 * R * |s|) 0 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm]
  rw [hIcc]
  have heven : ∫ s in (-S₀)..S₀, max (2 * |a| - 2 * R * |s|) 0 =
      2 * ∫ s in (0 : ℝ)..S₀, max (2 * |a| - 2 * R * |s|) 0 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := -S₀) (b := 0) (c := S₀) (f := fun s => max (2 * |a| - 2 * R * |s|) 0)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    rw [hsplit]
    have hneg : ∫ s in (-S₀)..(0 : ℝ), max (2 * |a| - 2 * R * |s|) 0 =
        ∫ s in (0 : ℝ)..S₀, max (2 * |a| - 2 * R * |s|) 0 := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := S₀)
        (f := fun s => max (2 * |a| - 2 * R * |s|) 0)
      simp only [abs_neg, neg_zero] at hcomp
      exact hcomp.symm
    rw [hneg]; ring
  rw [heven]
  let b := |a| / R
  have hb0 : 0 ≤ b := div_nonneg (abs_nonneg a) (le_of_lt hR)
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := b) (c := S₀) (f := fun s => max (2 * |a| - 2 * R * |s|) 0)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  rw [hsplit2]
  have htail : ∫ s in b..S₀, max (2 * |a| - 2 * R * |s|) 0 = 0 := by
    have hcongr : EqOn (fun s => max (2 * |a| - 2 * R * |s|) 0) (fun _ => 0) (uIcc b S₀) := by
      intro s hs
      rw [uIcc_of_le hS] at hs
      have hs0 : 0 ≤ s := le_trans hb0 hs.1
      dsimp only
      rw [abs_of_nonneg hs0]
      have hle : 2 * |a| - 2 * R * s ≤ 0 := by
        have h1 : |a| = R * b := by dsimp only [b]; field_simp [ne_of_gt hR]
        nlinarith [hs.1]
      exact max_eq_right hle
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [htail, add_zero]
  have hhead : ∫ s in (0 : ℝ)..b, max (2 * |a| - 2 * R * |s|) 0 =
      ∫ s in (0 : ℝ)..b, (2 * |a| - 2 * R * s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hb0] at hs
    rw [abs_of_nonneg hs.1]
    have hge : 0 ≤ 2 * |a| - 2 * R * s := by
      have h1 : |a| = R * b := by dsimp only [b]; field_simp [ne_of_gt hR]
      nlinarith [hs.2]
    exact max_eq_left hge
  rw [hhead]
  have hftc : ∫ s in (0 : ℝ)..b, (2 * |a| - 2 * R * s) = 2 * |a| * b - R * b ^ 2 := by
    let F : ℝ → ℝ := fun s => 2 * |a| * s - R * s ^ 2
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) b, HasDerivAt F (2 * |a| - 2 * R * s) s := fun s _ => by
      have h1 : HasDerivAt (fun y : ℝ => 2 * |a| * y) (2 * |a|) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * |a|)
      have h2 : HasDerivAt (fun y : ℝ => R * y ^ 2) (2 * R * s) s := by
        have := (hasDerivAt_pow 2 s).const_mul R
        convert this using 1; ring
      exact h1.sub h2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [F, mul_zero, zero_pow two_ne_zero, sub_zero] at h
    exact h
  rw [hftc]
  dsimp only [b]
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  field_simp [ne_of_gt hR]
  nlinarith [ha2]

set_option maxHeartbeats 800000 in
/-- **Prékopa–Leindler Spherical Second-Moment Inequality (`graph_capacity.tex:72–87`)**:
For `n ≥ 2`, a polyhedron `C' ⊆ Euc n`, radius `R > 0`, `U = C' ∩ B_R` with `|U| > 0`,
volume centroid `m_U`, and any unit vector `v`:
`R^{n-2} ∫_{S_D} ((R ω - m_U) · v)^2 dμ_S(ω) ≤ |U|`,
where `S_D = {ω ∈ S^{n-1} : R ω ∈ interior C'}`. -/
theorem prekopa_sphere_second_moment {n : ℕ} (hn : 2 ≤ n)
    {C' : Set (Euc n)} (hC' : IsPolyhedron C') {R : ℝ} (hR : 0 < R)
    (hU_pos : 0 < (volume (C' ∩ Metric.closedBall (0 : Euc n) R)).toReal)
    {v : Euc n} (hv : ‖v‖ = 1) :
    let U := C' ∩ Metric.closedBall (0 : Euc n) R
    let mU : Euc n := ((volume U).toReal)⁻¹ • ∫ x in U, x
    let SD : Set (Metric.sphere (0 : Euc n) 1) := {ω | R • (ω : Euc n) ∈ interior C'}
    R ^ (n - 2) * ∫ ω in SD, (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2
        ∂((volume : Measure (Euc n)).toSphere) ≤ (volume U).toReal := by
  intro U mU SD
  have hC'_closed : IsClosed C' := hC'.isClosed
  have hC'_conv : Convex ℝ C' := hC'.convex
  have hU_meas : MeasurableSet U := hC'_closed.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hU_fin : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (isCompact_closedBall (0 : Euc n) R).measure_lt_top
  have hU_ne_empty : C'.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [U, hempty] at hU_pos
  -- Volume centroid identity: `∫ x in U, inner ℝ (x - mU) v = 0`.
  have hmU_zero : ∫ x in U, inner ℝ (x - mU) v = 0 := by
    have hx_int : IntegrableOn (fun x : Euc n => x) U volume :=
      continuous_id.continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : Euc n) R).inter_left hC'_closed)
    have h1 : ∫ x in U, inner ℝ x v = inner ℝ (∫ x in U, x) v := by
      let L : Euc n →L[ℝ] ℝ := innerSL ℝ v
      have hL : (fun x : Euc n => inner ℝ x v) = fun x => L x := by
        ext x; simp [L, real_inner_comm]
      rw [hL, L.integral_comp_comm hx_int]
      simp [L, real_inner_comm]
    have h2 : ∫ x in U, inner ℝ (x - mU) v =
        (∫ x in U, inner ℝ x v) - (∫ _ in U, inner ℝ mU v) := by
      have hsub : (fun x : Euc n => inner ℝ (x - mU) v) =
          fun x => inner ℝ x v - inner ℝ mU v := by ext x; rw [inner_sub_left]
      rw [hsub, integral_sub]
      · exact (continuous_id.inner continuous_const).continuousOn.integrableOn_compact
          ((isCompact_closedBall (0 : Euc n) R).inter_left hC'_closed)
      · exact integrableOn_const (hs := ne_of_lt hU_fin)
    rw [h2, h1, setIntegral_const, smul_eq_mul, Measure.real]
    dsimp only [mU]
    rw [real_inner_smul_left]
    have hne0 : (volume U).toReal ≠ 0 := ne_of_gt hU_pos
    field_simp [hne0]
    ring
  -- Define `φ λ x = max (R^2 - ‖x‖^2 + 2 λ ⟨x - mU, v⟩ - λ^2) 0` and `g λ = ∫ x in C', φ λ x`.
  let φ : ℝ → Euc n → ℝ := fun lam x =>
    max (R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2) 0
  let g : ℝ → ℝ := fun lam => ∫ x in C', φ lam x
  -- Compact support bound for `φ lam` when `|lam| ≤ 1`.
  let Rbig : ℝ := R + 2 + ‖mU‖ + 1
  have hφ_supp : ∀ lam : ℝ, |lam| ≤ 1 → ∀ x : Euc n, Rbig < ‖x‖ → φ lam x = 0 := by
    intro lam hlam x hx
    dsimp only [φ]
    refine max_eq_right ?_
    have hcs : inner ℝ (x - mU) v ≤ ‖x‖ + ‖mU‖ := by
      calc
        inner ℝ (x - mU) v ≤ ‖x - mU‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖x - mU‖ := by rw [hv, mul_one]
        _ ≤ ‖x‖ + ‖mU‖ := norm_sub_le x mU
    have hcs' : |inner ℝ (x - mU) v| ≤ ‖x‖ + ‖mU‖ := by
      calc
        |inner ℝ (x - mU) v| ≤ ‖x - mU‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖x - mU‖ := by rw [hv, mul_one]
        _ ≤ ‖x‖ + ‖mU‖ := norm_sub_le x mU
    have h2 : 2 * lam * inner ℝ (x - mU) v ≤ 2 * (‖x‖ + ‖mU‖) := by
      have h1 : |2 * lam * inner ℝ (x - mU) v| ≤ 2 * (‖x‖ + ‖mU‖) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc
          2 * |lam| * |inner ℝ (x - mU) v| ≤ 2 * 1 * (‖x‖ + ‖mU‖) := by
            gcongr
          _ = 2 * (‖x‖ + ‖mU‖) := by ring
      exact le_trans (le_abs_self _) h1
    have hnorm_pos : 0 ≤ ‖x‖ := norm_nonneg x
    have hmU_nn : 0 ≤ ‖mU‖ := norm_nonneg mU
    nlinarith [sq_nonneg lam, sq_nonneg (‖x‖ - 1)]
  have hφ_int : ∀ lam : ℝ, |lam| ≤ 1 → IntegrableOn (φ lam) C' volume := by
    intro lam hlam
    have hsupp : Function.support (φ lam) ⊆ Metric.closedBall (0 : Euc n) Rbig := by
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hx (hφ_supp lam hlam x hgt)
    have hcont : Continuous (φ lam) := by unfold φ; fun_prop
    exact (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc n) Rbig) hsupp)).integrableOn
  -- Step 1a: Midpoint log-concavity `g lam * g (-lam) ≤ g 0 ^ 2` via `prekopa_leindler_euc_convex`.
  have hlogconc : ∀ lam : ℝ, |lam| ≤ 1 → g lam * g (-lam) ≤ g 0 ^ 2 := by
    intro lam hlam
    let F : Euc n → ℝ≥0∞ := C'.indicator (fun x => ENNReal.ofReal (φ lam x))
    let G : Euc n → ℝ≥0∞ := C'.indicator (fun x => ENNReal.ofReal (φ (-lam) x))
    let H : Euc n → ℝ≥0∞ := C'.indicator (fun x => ENNReal.ofReal (φ 0 x))
    have hF_m : Measurable F := (ENNReal.measurable_ofReal.comp (by unfold φ; fun_prop)).indicator hC'_closed.measurableSet
    have hG_m : Measurable G := (ENNReal.measurable_ofReal.comp (by unfold φ; fun_prop)).indicator hC'_closed.measurableSet
    have hH_m : Measurable H := (ENNReal.measurable_ofReal.comp (by unfold φ; fun_prop)).indicator hC'_closed.measurableSet
    have hpt : ∀ x y : Euc n, F x ^ (1 - (1 / 2 : ℝ)) * G y ^ (1 / 2 : ℝ) ≤
        H ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := by
      intro x y
      by_cases hx : x ∈ C'
      · by_cases hy : y ∈ C'
        · have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y ∈ C' :=
            hC'_conv hx hy (by norm_num) (by norm_num) (by norm_num)
          simp only [F, G, H, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmid]
          have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          rw [h12]
          by_cases hfx : φ lam x = 0
          · rw [hfx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
            exact zero_le
          · by_cases hgy : φ (-lam) y = 0
            · rw [hgy, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
              exact zero_le
            · have hfx_pos : 0 < φ lam x := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hfx)
              have hgy_pos : 0 < φ (-lam) y := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hgy)
              have ha_eq : φ lam x = R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2 :=
                max_eq_left (by
                  by_contra hlt; push Not at hlt
                  exact ne_of_gt hfx_pos (max_eq_right (le_of_lt hlt)))
              have hb_eq : φ (-lam) y = R ^ 2 - ‖y‖ ^ 2 + 2 * (-lam) * inner ℝ (y - mU) v - (-lam) ^ 2 :=
                max_eq_left (by
                  by_contra hlt; push Not at hlt
                  exact ne_of_gt hgy_pos (max_eq_right (le_of_lt hlt)))
              have hr1 : ENNReal.ofReal (φ lam x) ^ (1 / 2 : ℝ) = ENNReal.ofReal (φ lam x ^ (1 / 2 : ℝ)) :=
                ENNReal.ofReal_rpow_of_pos hfx_pos
              have hr2 : ENNReal.ofReal (φ (-lam) y) ^ (1 / 2 : ℝ) = ENNReal.ofReal (φ (-lam) y ^ (1 / 2 : ℝ)) :=
                ENNReal.ofReal_rpow_of_pos hgy_pos
              rw [hr1, hr2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hfx_pos) _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hamgm : (φ lam x) ^ (1 / 2 : ℝ) * (φ (-lam) y) ^ (1 / 2 : ℝ) ≤
                  (φ lam x + φ (-lam) y) / 2 := by
                rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
                have hsq : (Real.sqrt (φ lam x) - Real.sqrt (φ (-lam) y)) ^ 2 ≥ 0 := sq_nonneg _
                nlinarith [Real.sq_sqrt (le_of_lt hfx_pos), Real.sq_sqrt (le_of_lt hgy_pos)]
              refine le_trans hamgm (le_trans ?_ (le_max_left _ 0))
              rw [ha_eq, hb_eq]
              have hmid_norm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 =
                  (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 := by
                have h1 := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y)
                have hsub : (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x - y) :=
                  (smul_sub _ _ _).symm
                rw [hsub] at h1
                have hnx : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
                  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
                have hny : ‖(1 / 2 : ℝ) • y‖ = ‖y‖ / 2 := by
                  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
                rw [hnx, hny] at h1
                nlinarith
              have hdiff_sq : 0 ≤ ‖(1 / 2 : ℝ) • (x - y) - lam • v‖ ^ 2 := sq_nonneg _
              have hexp : ‖(1 / 2 : ℝ) • (x - y) - lam • v‖ ^ 2 =
                  ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 - lam * inner ℝ (x - y) v + lam ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
                  real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                  real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
                  real_inner_smul_right, real_inner_comm v (x - y)]
                have hlv : ‖lam • v‖ ^ 2 = lam ^ 2 := by
                  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
                rw [hlv]; ring
              have hinner_diff : inner ℝ (x - mU) v - inner ℝ (y - mU) v = inner ℝ (x - y) v := by
                rw [inner_sub_left, inner_sub_left, inner_sub_left]; ring
              have hlam_inner : lam * inner ℝ (x - mU) v - lam * inner ℝ (y - mU) v = lam * inner ℝ (x - y) v := by
                calc
                  lam * inner ℝ (x - mU) v - lam * inner ℝ (y - mU) v
                    = lam * (inner ℝ (x - mU) v - inner ℝ (y - mU) v) := by ring
                  _ = lam * inner ℝ (x - y) v := by rw [hinner_diff]
              have hneg_sq : (-lam) ^ 2 = lam ^ 2 := by ring
              change (R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2 +
                  (R ^ 2 - ‖y‖ ^ 2 + 2 * -lam * inner ℝ (y - mU) v - (-lam) ^ 2)) / 2 ≤
                R ^ 2 - ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 +
                  2 * 0 * inner ℝ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - mU) v - 0 ^ 2
              simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
              linarith [hmid_norm, hdiff_sq, hexp, hlam_inner, hneg_sq]
        · simp only [G, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]
          exact bot_le
      · simp only [F, indicator_of_notMem hx]
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h12, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul]
        exact bot_le
    have hpl := prekopa_leindler_euc_convex (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hF_m hG_m hH_m hpt
    have hl_eq : ∀ t : ℝ, |t| ≤ 1 →
        ∫⁻ x, C'.indicator (fun x => ENNReal.ofReal (φ t x)) x = ENNReal.ofReal (g t) := by
      intro t ht
      rw [lintegral_indicator hC'_closed.measurableSet]
      exact (ofReal_integral_eq_lintegral_ofReal (hφ_int t ht)
        (Filter.Eventually.of_forall fun x => le_max_right _ _)).symm
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => integral_nonneg fun x => le_max_right _ _
    rw [hl_eq lam hlam, hl_eq (-lam) (by simpa using hlam), hl_eq 0 (by norm_num)] at hpl
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hpl
    have hr1 : ENNReal.ofReal (g lam) ^ (1 / 2 : ℝ) = ENNReal.ofReal (g lam ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (hg_nn lam) (by norm_num)
    have hr2 : ENNReal.ofReal (g (-lam)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (g (-lam) ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (hg_nn (-lam)) (by norm_num)
    rw [hr1, hr2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hg_nn lam) _)] at hpl
    have hreal : (g lam) ^ (1 / 2 : ℝ) * (g (-lam)) ^ (1 / 2 : ℝ) ≤ g 0 :=
      (ENNReal.ofReal_le_ofReal_iff (hg_nn 0)).mp hpl
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (hg_nn lam)] at hreal
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hreal
    rw [Real.mul_self_sqrt (mul_nonneg (hg_nn lam) (hg_nn (-lam)))] at hsq
    nlinarith
  -- Step 1b: `0 < g 0`.
  haveI : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  have hsphere_zero : volume (Metric.sphere (0 : Euc n) R) = 0 :=
    Measure.addHaar_sphere volume 0 R
  have hg0_eq : g 0 = ∫ x in U, (R ^ 2 - ‖x‖ ^ 2) := by
    dsimp only [g]
    have hdiff : ∀ x ∈ C', x ∉ U → φ 0 x = 0 := by
      intro x hxC hxU
      have hnotB : x ∉ Metric.closedBall (0 : Euc n) R := fun hB => hxU ⟨hxC, hB⟩
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnotB
      simp only [φ, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
      exact max_eq_right (by nlinarith)
    have hrestrict : ∫ x in C', φ 0 x = ∫ x in U, φ 0 x := by
      rw [← integral_indicator hC'_closed.measurableSet, ← integral_indicator hU_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU.1, indicator_of_mem hxU]
      · by_cases hxC : x ∈ C'
        · rw [indicator_of_mem hxC, indicator_of_notMem hxU, hdiff x hxC hxU]
        · rw [indicator_of_notMem hxC, indicator_of_notMem hxU]
    rw [hrestrict]
    refine setIntegral_congr_fun hU_meas fun x hx => ?_
    have hxB : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    simp only [φ, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
    exact max_eq_left (by nlinarith [norm_nonneg x])
  have hg0_pos : 0 < g 0 := by
    rw [hg0_eq]
    have hnn : 0 ≤ᵐ[volume.restrict U] (fun x : Euc n => R ^ 2 - ‖x‖ ^ 2) := by
      refine (ae_restrict_iff' hU_meas).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hxB : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) hxB 2)
    have hintU : IntegrableOn (fun x : Euc n => R ^ 2 - ‖x‖ ^ 2) U volume :=
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : Euc n) R).inter_left hC'_closed)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hintU]
    have hsub : U \ Metric.sphere (0 : Euc n) R ⊆ Function.support (fun x : Euc n => R ^ 2 - ‖x‖ ^ 2) ∩ U := by
      intro x ⟨hxU, hxS⟩
      have hxle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxU.2
      have hxne : ‖x‖ ≠ R := by simpa [Metric.mem_sphere, dist_zero_right] using hxS
      have hxlt : ‖x‖ < R := lt_of_le_of_ne hxle hxne
      exact ⟨by simp only [Function.mem_support, ne_eq]; intro h0; nlinarith [norm_nonneg x, hxlt], hxU⟩
    have hvol_diff : volume (U \ Metric.sphere (0 : Euc n) R) = volume U :=
      measure_diff_null hsphere_zero
    have hvolU_pos : 0 < volume U :=
      ENNReal.toReal_pos_iff.mp hU_pos |>.1
    exact lt_of_lt_of_le (hvol_diff ▸ hvolU_pos) (measure_mono hsub)
  -- Step 1c: First derivative at `0`: `(g lam - g 0) / lam → 0` as `lam → 0` (`lam ≠ 0`).
  have hg_deriv0 : Filter.Tendsto (fun lam : ℝ => (g lam - g 0) / lam)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    let F : ℝ → Euc n → ℝ := fun lam x => (φ lam x - φ 0 x) / lam
    have hrew : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        (g lam - g 0) / lam = ∫ x in C', F lam x := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with lam hlam
      have hlam1 : |lam| ≤ 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using le_of_lt hlam
      dsimp only [g, F]
      rw [← integral_sub (hφ_int lam hlam1) (hφ_int 0 (by norm_num)), ← integral_div]
    rw [Filter.tendsto_congr' hrew]
    let bound : Euc n → ℝ :=
      (Metric.closedBall (0 : Euc n) Rbig).indicator (fun _ => 2 * (Rbig + ‖mU‖) + 1)
    have hbound_int : IntegrableOn bound C' volume := by
      have hint : Integrable bound volume :=
        (integrableOn_const (hs := ne_of_lt (isCompact_closedBall (0 : Euc n) Rbig).measure_lt_top)).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      exact hint.integrableOn
    have hmeas : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        AEStronglyMeasurable (F lam) (volume.restrict C') :=
      Filter.Eventually.of_forall fun lam =>
        ((by unfold F φ; fun_prop : Continuous (F lam)).aestronglyMeasurable)
    have hdom : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ∀ᵐ x ∂(volume.restrict C'), ‖F lam x‖ ≤ bound x := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with lam hlam0 hlam1
      have hne0 : lam ≠ 0 := hlam0
      have hle1 : |lam| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using le_of_lt hlam1
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [bound]
      by_cases hxB : x ∈ Metric.closedBall (0 : Euc n) Rbig
      · rw [indicator_of_mem hxB]
        have hxRbig : ‖x‖ ≤ Rbig := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
        have hdiff : |φ lam x - φ 0 x| ≤ |2 * lam * inner ℝ (x - mU) v - lam ^ 2| := by
          dsimp only [φ]
          have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b => by
            rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
            · simp [max_eq_right ha, max_eq_right hb]
            · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
                abs_of_nonpos (by linarith)]; linarith
            · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
                abs_of_nonneg (by linarith)]; linarith
            · rw [max_eq_left ha, max_eq_left hb]
          refine le_trans (hmax _ _) ?_
          apply le_of_eq; congr 1; ring
        have hcs : |inner ℝ (x - mU) v| ≤ Rbig + ‖mU‖ := by
          calc
            |inner ℝ (x - mU) v| ≤ ‖x - mU‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ = ‖x - mU‖ := by rw [hv, mul_one]
            _ ≤ ‖x‖ + ‖mU‖ := norm_sub_le x mU
            _ ≤ Rbig + ‖mU‖ := by linarith
        change |(φ lam x - φ 0 x) / lam| ≤ 2 * (Rbig + ‖mU‖) + 1
        rw [abs_div]
        have hnum : |2 * lam * inner ℝ (x - mU) v - lam ^ 2| =
            |lam| * |2 * inner ℝ (x - mU) v - lam| := by
          rw [← abs_mul]; congr 1; ring
        calc
          |φ lam x - φ 0 x| / |lam| ≤ |2 * lam * inner ℝ (x - mU) v - lam ^ 2| / |lam| :=
            div_le_div_of_nonneg_right hdiff (abs_nonneg lam)
          _ = |2 * inner ℝ (x - mU) v - lam| := by
            rw [hnum, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hne0)]
          _ ≤ |2 * inner ℝ (x - mU) v| + |lam| := abs_sub _ _
          _ = 2 * |inner ℝ (x - mU) v| + |lam| := by rw [abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * (Rbig + ‖mU‖) + 1 := by linarith
      · rw [indicator_of_notMem hxB]
        have hgt : Rbig < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxB
        simp [F, hφ_supp lam hle1 x hgt, hφ_supp 0 (by norm_num) x hgt]
    let limF : Euc n → ℝ := U.indicator (fun x => 2 * inner ℝ (x - mU) v)
    have hlim : ∀ᵐ x ∂(volume.restrict C'),
        Filter.Tendsto (fun lam => F lam x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (limF x)) := by
      have hae : ∀ᵐ x ∂(volume.restrict C'), x ∉ Metric.sphere (0 : Euc n) R := by
        rw [ae_iff]; push Not
        exact measure_mono_null (fun x hx => hx)
          (le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq hsphere_zero)) zero_le)
      filter_upwards [ae_restrict_mem hC'_closed.measurableSet, hae] with x hxC hxS
      have hneR : ‖x‖ ≠ R := by simpa [Metric.mem_sphere, dist_zero_right] using hxS
      rcases lt_or_gt_of_ne hneR with hlt | hgt
      · have hxU : x ∈ U := ⟨hxC, by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hlt⟩
        rw [show limF x = 2 * inner ℝ (x - mU) v by simp [limF, hxU]]
        have hpos : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        have hcont : ContinuousAt (fun lam : ℝ => R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2) 0 := by
          fun_prop
        have hev_pos : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
            0 < R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2 :=
          eventually_nhdsWithin_of_eventually_nhds (hcont.eventually (Ioi_mem_nhds (by simp [hpos])))
        have heq : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, F lam x = 2 * inner ℝ (x - mU) v - lam := by
          filter_upwards [self_mem_nhdsWithin, hev_pos] with lam hne0 hpos'
          have hlam_ne : lam ≠ 0 := by simpa using hne0
          dsimp only [F, φ]
          rw [max_eq_left (le_of_lt hpos'),
            max_eq_left (by simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]; exact le_of_lt hpos)]
          simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]
          field_simp [hlam_ne]
          ring
        rw [Filter.tendsto_congr' heq]
        have hc : ContinuousAt (fun lam : ℝ => 2 * inner ℝ (x - mU) v - lam) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · have hxU : x ∉ U := fun h => by
          have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using h.2
          linarith
        rw [show limF x = 0 by simp [limF, hxU]]
        have hneg : R ^ 2 - ‖x‖ ^ 2 < 0 := by nlinarith [norm_nonneg x]
        have hcont : ContinuousAt (fun lam : ℝ => R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2) 0 := by
          fun_prop
        have hev_neg : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
            R ^ 2 - ‖x‖ ^ 2 + 2 * lam * inner ℝ (x - mU) v - lam ^ 2 < 0 :=
          eventually_nhdsWithin_of_eventually_nhds (hcont.eventually (Iio_mem_nhds (by simpa using hneg)))
        have heq : ∀ᶠ lam in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, F lam x = 0 := by
          filter_upwards [hev_neg] with lam hneg'
          dsimp only [F, φ]
          rw [max_eq_right (le_of_lt hneg'),
            max_eq_right (by simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero]; exact le_of_lt hneg)]
          simp
        exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
      hbound_int hlim
    have hlim_int : ∫ x in C', limF x = 0 := by
      dsimp only [limF]
      rw [setIntegral_indicator hU_meas, inter_eq_right.mpr inter_subset_left,
        integral_const_mul, hmU_zero, mul_zero]
    rwa [hlim_int] at htend
  -- Step 1d: Second-difference limit `(g lam + g (-lam) - 2 g 0) / lam^2 → Q` as `lam → 0+`.
  let Q : ℝ := -2 * (volume U).toReal +
    2 * R ^ (n - 2) * ∫ ω in SD, (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2
      ∂((volume : Measure (Euc n)).toSphere)
  let T₁ : ℝ → ℝ := fun lam =>
    ∫ x in C', max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2
  let T₂ : ℝ → ℝ := fun lam =>
    ∫ x in C', 2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2
  have hT_split : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
      (g lam + g (-lam) - 2 * g 0) / lam ^ 2 = T₁ lam + T₂ lam := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with lam hlam_pos hlam_ball
    have hlam1 : |lam| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using le_of_lt hlam_ball
    have hpt_eq : ∀ x : Euc n,
        (φ lam x + φ (-lam) x - 2 * φ 0 x) / lam ^ 2 =
        max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2 +
        2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2 := by
      intro x
      have h1 := max_add_sub_two_max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) (2 * lam * inner ℝ (x - mU) v)
      have hφp : φ lam x = max ((R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) + 2 * lam * inner ℝ (x - mU) v) 0 := by
        dsimp only [φ]; congr 1; ring
      have hφm : φ (-lam) x = max ((R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) - 2 * lam * inner ℝ (x - mU) v) 0 := by
        dsimp only [φ]; congr 1; ring
      have hφ0 : φ 0 x = max (R ^ 2 - ‖x‖ ^ 2) 0 := by
        dsimp only [φ]; congr 1; ring
      rw [hφp, hφm, hφ0, ← add_div]
      congr 1; linarith
    have hint2 : IntegrableOn
        (fun x : Euc n => 2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2)
        C' volume := by
      have hcont : Continuous (fun x : Euc n =>
          2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2) := by fun_prop
      have hsupp : Function.support (fun x : Euc n =>
          2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2) ⊆
          Metric.closedBall (0 : Euc n) R := by
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        apply hx
        rw [max_eq_right (by nlinarith [sq_nonneg lam]), max_eq_right (by nlinarith)]
        simp
      exact (hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc n) R) hsupp)).integrableOn
    have hint_lhs : IntegrableOn (fun x : Euc n => (φ lam x + φ (-lam) x - 2 * φ 0 x) / lam ^ 2) C' volume :=
      (((hφ_int lam hlam1).add (hφ_int (-lam) (by simpa using hlam1))).sub
        ((hφ_int 0 (by norm_num)).const_mul 2)).div_const (lam ^ 2)
    have hint1 : IntegrableOn
        (fun x : Euc n => max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2)
        C' volume := by
      have hsub : (fun x : Euc n =>
          max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2) =
          (fun x => (φ lam x + φ (-lam) x - 2 * φ 0 x) / lam ^ 2) -
          (fun x => 2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2) := by
        ext x; simp [hpt_eq x]
      rw [hsub]
      exact hint_lhs.sub hint2
    dsimp only [g, T₁, T₂]
    have hadd_int : (∫ x in C', φ lam x) + (∫ x in C', φ (-lam) x) =
        ∫ x in C', (φ lam x + φ (-lam) x) :=
      (integral_add (hφ_int lam hlam1) (hφ_int (-lam) (by simpa using hlam1))).symm
    have hmul_int : 2 * (∫ x in C', φ 0 x) = ∫ x in C', (2 * φ 0 x) :=
      (integral_const_mul 2 _).symm
    have hsub_int : (∫ x in C', (φ lam x + φ (-lam) x)) - (∫ x in C', (2 * φ 0 x)) =
        ∫ x in C', (φ lam x + φ (-lam) x - 2 * φ 0 x) :=
      (integral_sub ((hφ_int lam hlam1).add (hφ_int (-lam) (by simpa using hlam1)))
        ((hφ_int 0 (by norm_num)).const_mul 2)).symm
    rw [hadd_int, hmul_int, hsub_int, ← integral_div, ← integral_add hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt_eq)
  -- Limit of `T₂ lam → -2 * (volume U).toReal`.
  have hT₂_lim : Filter.Tendsto T₂ (nhdsWithin 0 (Ioi 0)) (nhds (-2 * (volume U).toReal)) := by
    let bound₂ : Euc n → ℝ := (Metric.closedBall (0 : Euc n) R).indicator (fun _ => 2)
    have hbound₂_int : IntegrableOn bound₂ C' volume :=
      ((integrableOn_const (hs := ne_of_lt (isCompact_closedBall (0 : Euc n) R).measure_lt_top)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).integrableOn
    have hmeas₂ : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        AEStronglyMeasurable (fun x : Euc n =>
          2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2)
          (volume.restrict C') :=
      Filter.Eventually.of_forall fun _ => (by fun_prop : Continuous _).aestronglyMeasurable
    have hdom₂ : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ᵐ x ∂(volume.restrict C'),
          ‖2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2‖ ≤ bound₂ x := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam2 : 0 < lam ^ 2 := pow_pos hlam 2
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [bound₂]
      by_cases hxB : x ∈ Metric.closedBall (0 : Euc n) R
      · rw [indicator_of_mem hxB]
        change |2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2| ≤ 2
        have hle : |max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0| ≤ lam ^ 2 := by
          have ha : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by
            have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
            nlinarith [norm_nonneg x]
          rw [max_eq_left ha]
          rcases le_total (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 with h | h
          · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg ha]; linarith
          · rw [max_eq_left h]; simp [abs_of_pos hlam2]
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hlam2, div_le_iff₀ hlam2]
        linarith
      · rw [indicator_of_notMem hxB]
        have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxB
        rw [max_eq_right (by nlinarith [sq_nonneg lam]), max_eq_right (by nlinarith)]
        simp
    let lim₂ : Euc n → ℝ := U.indicator (fun _ => -2)
    have hlim₂ : ∀ᵐ x ∂(volume.restrict C'),
        Filter.Tendsto (fun lam : ℝ =>
          2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds (lim₂ x)) := by
      have hae : ∀ᵐ x ∂(volume.restrict C'), x ∉ Metric.sphere (0 : Euc n) R := by
        rw [ae_iff]; push Not
        exact le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq hsphere_zero)) zero_le
      filter_upwards [ae_restrict_mem hC'_closed.measurableSet, hae] with x hxC hxS
      have hneR : ‖x‖ ≠ R := by simpa [Metric.mem_sphere, dist_zero_right] using hxS
      rcases lt_or_gt_of_ne hneR with hlt | hgt
      · have hxU : x ∈ U := ⟨hxC, by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hlt⟩
        rw [show lim₂ x = -2 by simp [lim₂, hxU]]
        have hpos : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        have hev : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
            2 * (max (R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) 0 - max (R ^ 2 - ‖x‖ ^ 2) 0) / lam ^ 2 = -2 := by
          have hball : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0), lam ^ 2 < R ^ 2 - ‖x‖ ^ 2 :=
            eventually_nhdsWithin_of_eventually_nhds
              ((continuous_pow 2).continuousAt.eventually (Iio_mem_nhds (by simp [hpos])))
          filter_upwards [self_mem_nhdsWithin, hball] with lam hlam hlt'
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam
          rw [max_eq_left (le_of_lt (sub_pos.mpr hlt')), max_eq_left (le_of_lt hpos)]
          field_simp [hlam_ne]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hxU : x ∉ U := fun h => by
          have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using h.2
          linarith
        rw [show lim₂ x = 0 by simp [lim₂, hxU]]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun lam => ?_)
        have hneg0 : R ^ 2 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
        have hneg1 : R ^ 2 - ‖x‖ ^ 2 - lam ^ 2 ≤ 0 := by nlinarith [sq_nonneg lam]
        dsimp only
        rw [max_eq_right hneg1, max_eq_right hneg0]
        simp
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound₂ hmeas₂ hdom₂
      hbound₂_int hlim₂
    have hlim_int : ∫ x in C', lim₂ x = -2 * (volume U).toReal := by
      dsimp only [lim₂]
      rw [setIntegral_indicator hU_meas, inter_eq_right.mpr inter_subset_left,
        setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rwa [hlim_int] at htend
  -- Limit of `T₁ lam → 2 * R^(n-2) * ∫ ω in SD, (inner (R • ω - mU) v)^2 ∂toSphere`.
  let K₀ : ℝ := 2 * (2 * R + ‖mU‖)
  let S₀ : ℝ := (K₀ + 1) / R
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  have hS₀_pos : 0 < S₀ := div_pos (by linarith) hR
  let lam₀ : ℝ := min (min (R / 4) 1) (min (R / (4 * S₀)) (R ^ 2 / (8 * (2 * R + ‖mU‖ + 1))))
  have hlam₀_pos : 0 < lam₀ :=
    lt_min (lt_min (by positivity) zero_lt_one) (lt_min (by positivity) (by positivity))
  -- Rewrite `T₁ lam` in polar coordinates with radial substitution `r = R + lam * s`.
  let innerFn : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ → ℝ := fun lam ω s =>
    C'.indicator (fun x => max (2 * |inner ℝ (x - mU) v| - |2 * R * s + lam * s ^ 2 + lam|) 0)
      ((R + lam * s) • (ω : Euc n)) * (R + lam * s) ^ (n - 1)
  let radInt : ℝ → Metric.sphere (0 : Euc n) 1 → ℝ := fun lam ω =>
    ∫ s in Icc (-S₀) S₀, innerFn lam ω s
  have hT₁_polar : ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      T₁ lam = ∫ ω : Metric.sphere (0 : Euc n) 1, radInt lam ω ∂((volume : Measure (Euc n)).toSphere) := by
    intro lam hlam hlam_le
    have hlam_R4 : lam ≤ R / 4 := le_trans hlam_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hlam_1 : lam ≤ 1 := le_trans hlam_le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hlam_S₀ : lam * S₀ ≤ R / 4 := by
      have h := le_trans hlam_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have h1 : lam * S₀ ≤ (R / (4 * S₀)) * S₀ := mul_le_mul_of_nonneg_right h (le_of_lt hS₀_pos)
      have h2 : (R / (4 * S₀)) * S₀ = R / 4 := by field_simp [ne_of_gt hS₀_pos]
      linarith
    have hlam_quad : lam * (2 * R + ‖mU‖ + 1) ≤ R ^ 2 / 8 := by
      have h := le_trans hlam_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hden : (0 : ℝ) < 2 * R + ‖mU‖ + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hden)
      have h2 : (R ^ 2 / (8 * (2 * R + ‖mU‖ + 1))) * (2 * R + ‖mU‖ + 1) = R ^ 2 / 8 := by
        field_simp [ne_of_gt hden]
      linarith
    let f : Euc n → ℝ := C'.indicator (fun x =>
      max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2)
    have hf_supp : ∀ x : Euc n, (‖x‖ < R / 2 ∨ 2 * R < ‖x‖) → f x = 0 := by
      intro x hx
      by_cases hxC : x ∈ C'
      · simp only [f, indicator_of_mem hxC]
        have hle0 : |2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2| ≤ 0 := by
          have hcs : |inner ℝ (x - mU) v| ≤ ‖x‖ + ‖mU‖ := by
            calc
              |inner ℝ (x - mU) v| ≤ ‖x - mU‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = ‖x - mU‖ := by rw [hv, mul_one]
              _ ≤ ‖x‖ + ‖mU‖ := norm_sub_le x mU
          have hB : |2 * lam * inner ℝ (x - mU) v| ≤ 2 * lam * (‖x‖ + ‖mU‖) := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hlam]
            nlinarith
          rcases hx with hlt | hgt
          · have hA : R ^ 2 / 2 ≤ R ^ 2 - ‖x‖ ^ 2 - lam ^ 2 := by nlinarith [norm_nonneg x]
            have hAabs : R ^ 2 / 2 ≤ |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2| := le_trans hA (le_abs_self _)
            nlinarith [norm_nonneg mU]
          · have hA : (3 / 4 : ℝ) * ‖x‖ ^ 2 ≤ -(R ^ 2 - ‖x‖ ^ 2 - lam ^ 2) := by
              nlinarith [sq_nonneg lam]
            have hAabs : (3 / 4 : ℝ) * ‖x‖ ^ 2 ≤ |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2| :=
              le_trans hA (neg_le_abs _)
            have hcmp : 2 * lam * (‖x‖ + ‖mU‖) ≤ (3 / 4 : ℝ) * ‖x‖ ^ 2 := by
              have h1 : lam * ‖x‖ ≤ (R / 4) * ‖x‖ := mul_le_mul_of_nonneg_right hlam_R4 (norm_nonneg x)
              have h2 : 2 * lam * ‖mU‖ ≤ R ^ 2 / 4 := by nlinarith [norm_nonneg mU]
              nlinarith [norm_nonneg x]
            linarith
        rw [max_eq_right hle0, zero_div]
      · simp [f, hxC]
    have hf_int : Integrable f volume := by
      have hcont_inner : Continuous (fun x : Euc n =>
          max (|2 * lam * inner ℝ (x - mU) v| - |R ^ 2 - ‖x‖ ^ 2 - lam ^ 2|) 0 / lam ^ 2) := by fun_prop
      have hsupp : Function.support f ⊆ Metric.closedBall (0 : Euc n) (2 * R) := by
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        exact hx (hf_supp x (Or.inr hgt))
      have hint_ball : IntegrableOn f (Metric.closedBall (0 : Euc n) (2 * R)) volume :=
        (hcont_inner.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc n) (2 * R))).indicator
          hC'_closed.measurableSet
      rw [← integrableOn_univ]
      have h1 : Integrable ((Metric.closedBall (0 : Euc n) (2 * R)).indicator f) volume :=
        hint_ball.integrable_indicator Metric.isClosed_closedBall.measurableSet
      have heq : (Metric.closedBall (0 : Euc n) (2 * R)).indicator f = f := by
        ext x
        by_cases hx : x ∈ Metric.closedBall (0 : Euc n) (2 * R)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          symm
          exact hf_supp x (Or.inr (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx))
      rw [heq] at h1
      exact h1.integrableOn
    have hT₁_eq : T₁ lam = ∫ x : Euc n, f x := by
      dsimp only [T₁, f]; rw [integral_indicator hC'_closed.measurableSet]
    rw [hT₁_eq, polar_integral_eq (by omega) hf_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hω_norm : ‖(ω : Euc n)‖ = 1 := by simpa using ω.2
    -- Change variables `r = R + lam * s` in the 1D integral over `Ioi 0`.
    let g₁ : ℝ → ℝ := fun r => r ^ (n - 1) * f (r • (ω : Euc n))
    have hg₁_supp : ∀ r : ℝ, (r < R - lam * S₀ ∨ R + lam * S₀ < r) → 0 < r → g₁ r = 0 := by
      intro r hr hrpos
      have hrnorm : ‖r • (ω : Euc n)‖ = r := by
        rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hrpos)]
      by_cases hr_ann : r < R / 2 ∨ 2 * R < r
      · simp [g₁, hf_supp (r • (ω : Euc n)) (by rwa [hrnorm])]
      · push Not at hr_ann
        by_cases hrC : r • (ω : Euc n) ∈ C'
        · simp only [g₁, f, indicator_of_mem hrC]
          have hcs : |inner ℝ (r • (ω : Euc n) - mU) v| ≤ 2 * R + ‖mU‖ := by
            calc
              |inner ℝ (r • (ω : Euc n) - mU) v| ≤ ‖r • (ω : Euc n) - mU‖ * ‖v‖ :=
                abs_real_inner_le_norm _ _
              _ = ‖r • (ω : Euc n) - mU‖ := by rw [hv, mul_one]
              _ ≤ ‖r • (ω : Euc n)‖ + ‖mU‖ := norm_sub_le _ _
              _ = r + ‖mU‖ := by rw [hrnorm]
              _ ≤ 2 * R + ‖mU‖ := by linarith [hr_ann.2]
          have hB : |2 * lam * inner ℝ (r • (ω : Euc n) - mU) v| ≤ lam * K₀ := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hlam]
            dsimp only [K₀]; nlinarith
          have hdist : lam * S₀ < |r - R| := by
            have hlamS_pos : 0 < lam * S₀ := mul_pos hlam hS₀_pos
            rcases hr with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hA : lam * K₀ < |R ^ 2 - r ^ 2 - lam ^ 2| := by
            have hfac : |R ^ 2 - r ^ 2| = (R + r) * |r - R| := by
              have h1 : R ^ 2 - r ^ 2 = -(R + r) * (r - R) := by ring
              rw [h1, abs_mul, abs_neg, abs_of_pos (by linarith)]
            have htri : |R ^ 2 - r ^ 2| - lam ^ 2 ≤ |R ^ 2 - r ^ 2 - lam ^ 2| := by
              have h1 := abs_sub_abs_le_abs_sub (R ^ 2 - r ^ 2) (lam ^ 2)
              rw [abs_of_pos (pow_pos hlam 2)] at h1
              exact h1
            have hRS : R * S₀ = K₀ + 1 := by dsimp only [S₀]; field_simp [ne_of_gt hR]
            have hRplus : (3 / 2 : ℝ) * R ≤ R + r := by linarith [hr_ann.1]
            have hprod : lam * (K₀ + 1) < (R + r) * |r - R| := by
              calc
                lam * (K₀ + 1) = R * (lam * S₀) := by rw [← hRS]; ring
                _ < R * |r - R| := mul_lt_mul_of_pos_left hdist hR
                _ ≤ (R + r) * |r - R| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            nlinarith
          have hle0 : |2 * lam * inner ℝ (r • (ω : Euc n) - mU) v| -
              |R ^ 2 - ‖r • (ω : Euc n)‖ ^ 2 - lam ^ 2| ≤ 0 := by
            rw [hrnorm]; linarith
          rw [max_eq_right hle0, zero_div, mul_zero]
        · dsimp only [g₁, f]; rw [indicator_of_notMem hrC, mul_zero]
    have hsub_Icc : Icc (R - lam * S₀) (R + lam * S₀) ⊆ Ioi (0 : ℝ) := by
      intro r hr; change 0 < r; linarith [hr.1]
    have hred : ∫ r in Ioi (0 : ℝ), g₁ r = ∫ r in Icc (R - lam * S₀) (R + lam * S₀), g₁ r := by
      symm
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Icc (R - lam * S₀) (R + lam * S₀)
      · rw [indicator_of_mem hr, indicator_of_mem (hsub_Icc hr)]
      · rw [indicator_of_notMem hr]
        by_cases hpos : r ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hpos]
          have hor : r < R - lam * S₀ ∨ R + lam * S₀ < r := by
            by_contra h; push Not at h; exact hr h
          exact (hg₁_supp r hor hpos).symm
        · rw [indicator_of_notMem hpos]
    change ∫ r in Ioi (0 : ℝ), g₁ r = radInt lam ω
    rw [hred]
    have hcomp_eq : ∫ r in Icc (R - lam * S₀) (R + lam * S₀), g₁ r =
        lam * ∫ s in Icc (-S₀) S₀, g₁ (R + lam * s) := by
      rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
        setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
        ← intervalIntegral.integral_of_le (by nlinarith : R - lam * S₀ ≤ R + lam * S₀),
        ← intervalIntegral.integral_of_le (by linarith : -S₀ ≤ S₀)]
      have hsub := intervalIntegral.integral_comp_mul_add (f := g₁) (a := -S₀) (b := S₀)
        (c := lam) (d := R) (ne_of_gt hlam)
      have h1 : lam * (-S₀) + R = R - lam * S₀ := by ring
      have h2 : lam * S₀ + R = R + lam * S₀ := by ring
      rw [h1, h2] at hsub
      have hcongr : ∫ s in (-S₀)..S₀, g₁ (lam * s + R) = ∫ s in (-S₀)..S₀, g₁ (R + lam * s) :=
        intervalIntegral.integral_congr fun s _ => by ring_nf
      rw [hcongr] at hsub
      have hsmul : lam • (lam⁻¹ • ∫ r in (R - lam * S₀)..(R + lam * S₀), g₁ r) =
          lam • ∫ s in (-S₀)..S₀, g₁ (R + lam * s) := congrArg (lam • ·) hsub.symm
      simp only [smul_eq_mul] at hsmul
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul] at hsmul
      exact hsmul
    rw [hcomp_eq, ← integral_const_mul]
    dsimp only [radInt]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hr_pos : 0 < R + lam * s := by
      have h1 : -lam * S₀ ≤ lam * s := by nlinarith [hs.1]
      linarith
    have hr_norm : ‖(R + lam * s) • (ω : Euc n)‖ = R + lam * s := by
      rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hr_pos)]
    dsimp only [g₁, f, innerFn]
    by_cases hmem : (R + lam * s) • (ω : Euc n) ∈ C'
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, hr_norm]
      have habs1 : |2 * lam * inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| =
          lam * (2 * |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v|) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hlam]; ring
      have habs2 : |R ^ 2 - (R + lam * s) ^ 2 - lam ^ 2| = lam * |2 * R * s + lam * s ^ 2 + lam| := by
        have h1 : R ^ 2 - (R + lam * s) ^ 2 - lam ^ 2 = -(lam * (2 * R * s + lam * s ^ 2 + lam)) := by ring
        rw [h1, abs_neg, abs_mul, abs_of_pos hlam]
      rw [habs1, habs2, ← mul_sub,
        show max (lam * (2 * |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| -
          |2 * R * s + lam * s ^ 2 + lam|)) 0 =
          lam * max (2 * |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| -
            |2 * R * s + lam * s ^ 2 + lam|) 0 by
          rw [mul_max_of_nonneg _ _ (le_of_lt hlam), mul_zero]]
      have hne : lam ≠ 0 := ne_of_gt hlam
      field_simp [hne]
    · simp [hmem]
  have hT₁_lim : Filter.Tendsto T₁ (nhdsWithin 0 (Ioi 0))
      (nhds (2 * R ^ (n - 2) * ∫ ω in SD, (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2
        ∂((volume : Measure (Euc n)).toSphere))) := by
    have hev_polar : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        T₁ lam = ∫ ω : Metric.sphere (0 : Euc n) 1, radInt lam ω ∂((volume : Measure (Euc n)).toSphere) := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds hlam₀_pos)] with lam hpos hlt
      exact hT₁_polar lam hpos (le_of_lt hlt)
    rw [Filter.tendsto_congr' hev_polar]
    let M_sph : ℝ := (2 * S₀) * (K₀ * (2 * R) ^ (n - 1))
    have htoSphere_fin : (volume : Measure (Euc n)).toSphere Set.univ < ⊤ :=
      measure_lt_top _ _
    have hbound_sph : Integrable (fun _ : Metric.sphere (0 : Euc n) 1 => M_sph)
        ((volume : Measure (Euc n)).toSphere) :=
      integrable_const M_sph
    have hmeas_sph : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        AEStronglyMeasurable (radInt lam) ((volume : Measure (Euc n)).toSphere) := by
      refine Filter.Eventually.of_forall fun lam => ?_
      have hjoint : Measurable (fun p : Metric.sphere (0 : Euc n) 1 × ℝ => innerFn lam p.1 p.2) := by
        dsimp only [innerFn]
        have hmap : Continuous (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
            (R + lam * p.2) • (p.1 : Euc n)) :=
          (continuous_const.add (continuous_const.mul continuous_snd)).smul
            (continuous_subtype_val.comp continuous_fst)
        have hcont : Continuous (fun x : Euc n =>
            max (2 * |inner ℝ (x - mU) v| - 0) 0) := by fun_prop
        have h1 : Measurable (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
            C'.indicator (fun x => max (2 * |inner ℝ (x - mU) v| - |2 * R * p.2 + lam * p.2 ^ 2 + lam|) 0)
              ((R + lam * p.2) • (p.1 : Euc n))) := by
          have heq : (fun p : Metric.sphere (0 : Euc n) 1 × ℝ =>
              C'.indicator (fun x => max (2 * |inner ℝ (x - mU) v| - |2 * R * p.2 + lam * p.2 ^ 2 + lam|) 0)
                ((R + lam * p.2) • (p.1 : Euc n))) =
              ((fun p : Metric.sphere (0 : Euc n) 1 × ℝ => (R + lam * p.2) • (p.1 : Euc n)) ⁻¹' C').indicator
                (fun p => max (2 * |inner ℝ ((R + lam * p.2) • (p.1 : Euc n) - mU) v| -
                  |2 * R * p.2 + lam * p.2 ^ 2 + lam|) 0) := by
            ext p
            by_cases hp : (R + lam * p.2) • (p.1 : Euc n) ∈ C' <;> simp [hp]
          rw [heq]
          exact (by fun_prop : Continuous _).measurable.indicator
            (hC'_closed.measurableSet.preimage hmap.measurable)
        exact h1.mul (by fun_prop : Continuous _).measurable
      exact hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    have hdom_sph : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ᵐ ω ∂((volume : Measure (Euc n)).toSphere), ‖radInt lam ω‖ ≤ M_sph := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds hlam₀_pos)] with lam hpos hlt
      have hlam_S₀ : lam * S₀ ≤ R / 4 := by
        have h := le_trans (le_of_lt hlt) (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hS₀_pos)
        have h2 : (R / (4 * S₀)) * S₀ = R / 4 := by field_simp [ne_of_gt hS₀_pos]
        linarith
      refine Filter.Eventually.of_forall fun ω => ?_
      have hω_norm : ‖(ω : Euc n)‖ = 1 := by simpa using ω.2
      dsimp only [radInt]
      have hnn : ∀ s ∈ Icc (-S₀) S₀, 0 ≤ innerFn lam ω s ∧ innerFn lam ω s ≤ K₀ * (2 * R) ^ (n - 1) := by
        intro s hs
        have hls_lo : -(lam * S₀) ≤ lam * s := by
          have := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hpos); linarith
        have hls_hi : lam * s ≤ lam * S₀ := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hpos)
        have hr_lo : R / 2 ≤ R + lam * s := by linarith
        have hr_hi : R + lam * s ≤ 2 * R := by linarith
        have hr_pos : 0 < R + lam * s := by linarith
        dsimp only [innerFn]
        constructor
        · refine mul_nonneg ?_ (pow_nonneg (le_of_lt hr_pos) _)
          by_cases h : (R + lam * s) • (ω : Euc n) ∈ C'
          · rw [indicator_of_mem h]; exact le_max_right _ _
          · rw [indicator_of_notMem h]
        · refine mul_le_mul ?_ (pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi _)
            (pow_nonneg (le_of_lt hr_pos) _) (le_of_lt hK₀_pos)
          by_cases h : (R + lam * s) • (ω : Euc n) ∈ C'
          · rw [indicator_of_mem h]
            refine max_le ?_ (le_of_lt hK₀_pos)
            have hcs : |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| ≤ 2 * R + ‖mU‖ := by
              calc
                |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v|
                  ≤ ‖(R + lam * s) • (ω : Euc n) - mU‖ * ‖v‖ := abs_real_inner_le_norm _ _
                _ = ‖(R + lam * s) • (ω : Euc n) - mU‖ := by rw [hv, mul_one]
                _ ≤ ‖(R + lam * s) • (ω : Euc n)‖ + ‖mU‖ := norm_sub_le _ _
                _ = (R + lam * s) + ‖mU‖ := by
                  rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hr_pos)]
                _ ≤ 2 * R + ‖mU‖ := by linarith
            dsimp only [K₀]; linarith [abs_nonneg (2 * R * s + lam * s ^ 2 + lam)]
          · rw [indicator_of_notMem h]; exact le_of_lt hK₀_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs => (hnn s hs).1)]
      calc
        ∫ s in Icc (-S₀) S₀, innerFn lam ω s
          ≤ ∫ _ in Icc (-S₀) S₀, (K₀ * (2 * R) ^ (n - 1)) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp [Real.volume_Icc]))
              measurableSet_Icc fun s hs => (hnn s hs).2
            refine Integrable.mono' (integrableOn_const (hs := by simp [Real.volume_Icc])
              (C := K₀ * (2 * R) ^ (n - 1))) ?_ ?_
            · dsimp only [innerFn]
              have hmap : Continuous (fun s : ℝ => (R + lam * s) • (ω : Euc n)) := by fun_prop
              have heq : (fun s : ℝ => C'.indicator (fun x =>
                  max (2 * |inner ℝ (x - mU) v| - |2 * R * s + lam * s ^ 2 + lam|) 0)
                  ((R + lam * s) • (ω : Euc n))) =
                ((fun s : ℝ => (R + lam * s) • (ω : Euc n)) ⁻¹' C').indicator
                  (fun s => max (2 * |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| -
                    |2 * R * s + lam * s ^ 2 + lam|) 0) := by
                ext s; by_cases hs : (R + lam * s) • (ω : Euc n) ∈ C' <;> simp [hs]
              have h1m : Measurable (fun s : ℝ => C'.indicator (fun x =>
                  max (2 * |inner ℝ (x - mU) v| - |2 * R * s + lam * s ^ 2 + lam|) 0)
                  ((R + lam * s) • (ω : Euc n))) := by
                rw [heq]
                exact (by fun_prop : Continuous _).measurable.indicator
                  (hC'_closed.measurableSet.preimage hmap.measurable)
              exact (h1m.mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable
            · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs).1]
              exact (hnn s hs).2
        _ = M_sph := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          dsimp only [M_sph]; ring
    let limSph : Metric.sphere (0 : Euc n) 1 → ℝ :=
      SD.indicator (fun ω => 2 * R ^ (n - 2) * (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2)
    have hlim_sph : ∀ᵐ ω ∂((volume : Measure (Euc n)).toSphere),
        Filter.Tendsto (fun lam => radInt lam ω) (nhdsWithin 0 (Ioi 0)) (nhds (limSph ω)) := by
      have hfr0 := toSphere_frontier_polyhedron_eq_zero hn hC' hU_ne_empty hR
      have hae : ∀ᵐ (ω : Metric.sphere (0 : Euc n) 1) ∂((volume : Measure (Euc n)).toSphere),
          R • (ω : Euc n) ∉ frontier C' := by
        rw [ae_iff]
        have hset : {ω : Metric.sphere (0 : Euc n) 1 | ¬ R • (ω : Euc n) ∉ frontier C'} =
            {ω : Metric.sphere (0 : Euc n) 1 | R • (ω : Euc n) ∈ frontier C'} := by
          ext ω; simp
        rw [hset]
        exact hfr0
      filter_upwards [hae] with ω hnotfr
      have hω_norm : ‖(ω : Euc n)‖ = 1 := by simpa using ω.2
      by_cases hmem_int : R • (ω : Euc n) ∈ interior C'
      · have hωSD : ω ∈ SD := hmem_int
        rw [show limSph ω = 2 * R ^ (n - 2) * (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2 by
          simp [limSph, hωSD]]
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem_int)
        let δ₁ : ℝ := min lam₀ (δ / (2 * S₀))
        have hδ₁_pos : 0 < δ₁ := lt_min hlam₀_pos (by positivity)
        let F_in : ℝ → ℝ → ℝ := fun lam s =>
          max (2 * |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| -
            |2 * R * s + lam * s ^ 2 + lam|) 0 * (R + lam * s) ^ (n - 1)
        have hev_eq : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
            radInt lam ω = ∫ s in Icc (-S₀) S₀, F_in lam s := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds hδ₁_pos)] with lam hpos hlt
          refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
          have hdist : dist ((R + lam * s) • (ω : Euc n)) (R • (ω : Euc n)) < δ := by
            rw [dist_eq_norm, ← sub_smul, show R + lam * s - R = lam * s by ring,
              norm_smul, hω_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
            have h1 : lam < δ / (2 * S₀) := lt_of_lt_of_le hlt (min_le_right _ _)
            have h2 : |s| ≤ S₀ := abs_le.mpr hs
            have h3 : (δ / (2 * S₀)) * S₀ = δ / 2 := by field_simp [ne_of_gt hS₀_pos]
            calc
              lam * |s| ≤ lam * S₀ := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
              _ < (δ / (2 * S₀)) * S₀ := mul_lt_mul_of_pos_right h1 hS₀_pos
              _ = δ / 2 := h3
              _ < δ := by linarith
          have hmemC : (R + lam * s) • (ω : Euc n) ∈ C' := hδ_ball hdist
          simp [innerFn, F_in, hmemC]
        rw [Filter.tendsto_congr' hev_eq]
        have hdom_in : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
            ∀ᵐ s ∂(volume.restrict (Icc (-S₀) S₀)), ‖F_in lam s‖ ≤ K₀ * (2 * R) ^ (n - 1) := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds hlam₀_pos)] with lam hpos hlt
          have hlam_S₀ : lam * S₀ ≤ R / 4 := by
            have h := le_trans (le_of_lt hlt) (le_trans (min_le_right _ _) (min_le_left _ _))
            have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hS₀_pos)
            have h2 : (R / (4 * S₀)) * S₀ = R / 4 := by field_simp [ne_of_gt hS₀_pos]
            linarith
          refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
          have hls_lo : -(lam * S₀) ≤ lam * s := by
            have := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hpos); linarith
          have hls_hi : lam * s ≤ lam * S₀ := mul_le_mul_of_nonneg_left hs.2 (le_of_lt hpos)
          have hr_lo : R / 2 ≤ R + lam * s := by linarith
          have hr_hi : R + lam * s ≤ 2 * R := by linarith
          have hr_pos : 0 < R + lam * s := by linarith
          dsimp only [F_in]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg (le_of_lt hr_pos) _))]
          refine mul_le_mul (max_le ?_ (le_of_lt hK₀_pos))
            (pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi _) (pow_nonneg (le_of_lt hr_pos) _) (le_of_lt hK₀_pos)
          have hcs : |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v| ≤ 2 * R + ‖mU‖ := by
            calc
              |inner ℝ ((R + lam * s) • (ω : Euc n) - mU) v|
                ≤ ‖(R + lam * s) • (ω : Euc n) - mU‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = ‖(R + lam * s) • (ω : Euc n) - mU‖ := by rw [hv, mul_one]
              _ ≤ ‖(R + lam * s) • (ω : Euc n)‖ + ‖mU‖ := norm_sub_le _ _
              _ = (R + lam * s) + ‖mU‖ := by
                rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hr_pos)]
              _ ≤ 2 * R + ‖mU‖ := by linarith
          dsimp only [K₀]; linarith [abs_nonneg (2 * R * s + lam * s ^ 2 + lam)]
        have hlim_in : ∀ᵐ s ∂(volume.restrict (Icc (-S₀) S₀)),
            Filter.Tendsto (fun lam => F_in lam s) (nhdsWithin 0 (Ioi 0))
              (nhds (max (2 * |inner ℝ (R • (ω : Euc n) - mU) v| - 2 * R * |s|) 0 * R ^ (n - 1))) := by
          refine Filter.Eventually.of_forall fun s => ?_
          have hc : ContinuousAt (fun lam => F_in lam s) 0 := by dsimp only [F_in]; fun_prop
          have h0 : F_in 0 s = max (2 * |inner ℝ (R • (ω : Euc n) - mU) v| - 2 * R * |s|) 0 * R ^ (n - 1) := by
            dsimp only [F_in]
            simp only [zero_mul, add_zero]
            have habs : |2 * R * s| = 2 * R * |s| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hR]
            rw [habs]
          rw [← h0]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have htend_in := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ => K₀ * (2 * R) ^ (n - 1))
          (Filter.Eventually.of_forall fun lam => (by dsimp only [F_in]; fun_prop : Continuous _).aestronglyMeasurable)
          hdom_in (integrableOn_const (hs := by simp [Real.volume_Icc])) hlim_in
        have hS_bound : |inner ℝ (R • (ω : Euc n) - mU) v| / R ≤ S₀ := by
          have hcs : |inner ℝ (R • (ω : Euc n) - mU) v| ≤ 2 * R + ‖mU‖ := by
            calc
              |inner ℝ (R • (ω : Euc n) - mU) v| ≤ ‖R • (ω : Euc n) - mU‖ * ‖v‖ :=
                abs_real_inner_le_norm _ _
              _ = ‖R • (ω : Euc n) - mU‖ := by rw [hv, mul_one]
              _ ≤ ‖R • (ω : Euc n)‖ + ‖mU‖ := norm_sub_le _ _
              _ = R + ‖mU‖ := by rw [norm_smul, hω_norm, mul_one, Real.norm_of_nonneg (le_of_lt hR)]
              _ ≤ 2 * R + ‖mU‖ := by linarith
          dsimp only [S₀, K₀]
          exact div_le_div_of_nonneg_right (by linarith [norm_nonneg mU]) (le_of_lt hR)
        have htri := triangle_integral hR hS_bound
        have heval : ∫ s in Icc (-S₀) S₀,
            max (2 * |inner ℝ (R • (ω : Euc n) - mU) v| - 2 * R * |s|) 0 * R ^ (n - 1) =
            2 * R ^ (n - 2) * (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2 := by
          rw [integral_mul_const, htri]
          have hn2 : n - 1 = (n - 2) + 1 := by omega
          rw [hn2, pow_succ]
          field_simp [ne_of_gt hR]
          ring
        rwa [heval] at htend_in
      · have hωSD : ω ∉ SD := hmem_int
        rw [show limSph ω = 0 by simp [limSph, hωSD]]
        have hnotC : R • (ω : Euc n) ∉ C' := by
          intro hmemC
          apply hnotfr
          exact ⟨hC'_closed.closure_eq.symm ▸ hmemC, hmem_int⟩
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.mem_nhds_iff.mp (hC'_closed.isOpen_compl.mem_nhds hnotC)
        let δ₁ : ℝ := δ / (2 * S₀)
        have hδ₁_pos : 0 < δ₁ := by positivity
        have hev0 : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0), radInt lam ω = 0 := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds hδ₁_pos)] with lam hpos hlt
          dsimp only [radInt]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hdist : dist ((R + lam * s) • (ω : Euc n)) (R • (ω : Euc n)) < δ := by
            rw [dist_eq_norm, ← sub_smul, show R + lam * s - R = lam * s by ring,
              norm_smul, hω_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
            have h2 : |s| ≤ S₀ := abs_le.mpr hs
            have h3 : (δ / (2 * S₀)) * S₀ = δ / 2 := by field_simp [ne_of_gt hS₀_pos]
            calc
              lam * |s| ≤ lam * S₀ := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
              _ < (δ / (2 * S₀)) * S₀ := mul_lt_mul_of_pos_right hlt hS₀_pos
              _ = δ / 2 := h3
              _ < δ := by linarith
          have hnotmem : (R + lam * s) • (ω : Euc n) ∉ C' := hδ_ball hdist
          simp [innerFn, hnotmem]
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M_sph) hmeas_sph hdom_sph hbound_sph hlim_sph
    have hSD_meas : MeasurableSet SD := by
      change MeasurableSet ((fun ω : Metric.sphere (0 : Euc n) 1 => R • (ω : Euc n)) ⁻¹' interior C')
      exact isOpen_interior.measurableSet.preimage
        (by fun_prop : Continuous (fun ω : Metric.sphere (0 : Euc n) 1 => R • (ω : Euc n))).measurable
    have hlim_int : ∫ ω, limSph ω ∂((volume : Measure (Euc n)).toSphere) =
        2 * R ^ (n - 2) * ∫ ω in SD, (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2
          ∂((volume : Measure (Euc n)).toSphere) := by
      dsimp only [limSph]
      rw [integral_indicator hSD_meas, integral_const_mul]
    rwa [hlim_int] at htend
  -- Step 1e: Combine `g lam * g (-lam) ≤ g 0 ^ 2` with Steps 1b–1d to conclude `Q ≤ 0`.
  have hQ_lim : Filter.Tendsto (fun lam : ℝ => (g lam + g (-lam) - 2 * g 0) / lam ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds Q) := by
    rw [Filter.tendsto_congr' hT_split]
    have hadd := hT₁_lim.add hT₂_lim
    have heq : 2 * R ^ (n - 2) * ∫ ω in SD, (inner ℝ (R • (ω : Euc n) - mU) v) ^ 2
        ∂((volume : Measure (Euc n)).toSphere) + (-2 * (volume U).toReal) = Q := by
      dsimp only [Q]; ring
    rwa [heq] at hadd
  have hprod_lim : Filter.Tendsto
      (fun lam : ℝ => (g lam * g (-lam) - g 0 ^ 2) / lam ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (g 0 * Q)) := by
    have hrew : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
        (g lam * g (-lam) - g 0 ^ 2) / lam ^ 2 =
        g 0 * ((g lam + g (-lam) - 2 * g 0) / lam ^ 2) -
        ((g lam - g 0) / lam) * ((g (-lam) - g 0) / (-lam)) := by
      filter_upwards [self_mem_nhdsWithin] with lam hpos
      have hne : lam ≠ 0 := ne_of_gt hpos
      field_simp [hne]; ring
    rw [Filter.tendsto_congr' hrew]
    have h1 : Filter.Tendsto (fun lam : ℝ => (g lam - g 0) / lam) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      hg_deriv0.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    have hneg_map : Filter.Tendsto (fun lam : ℝ => -lam) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun lam : ℝ => -lam) 0 := continuous_neg.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam hpos
        exact neg_ne_zero.mpr (ne_of_gt hpos)
    have h2 : Filter.Tendsto (fun lam : ℝ => (g (-lam) - g 0) / (-lam))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := hg_deriv0.comp hneg_map
    have hcomb := (hQ_lim.const_mul (g 0)).sub (h1.mul h2)
    simpa using hcomb
  have hnonpos : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Ioi 0),
      (g lam * g (-lam) - g 0 ^ 2) / lam ^ 2 ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with lam hpos hball
    have hlam1 : |lam| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using le_of_lt hball
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlogconc lam hlam1)) (sq_nonneg lam)
  haveI : Filter.NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hgQ_le : g 0 * Q ≤ 0 := le_of_tendsto hprod_lim hnonpos
  have hQ_le : Q ≤ 0 := nonpos_of_mul_nonpos_right hgQ_le hg0_pos
  dsimp only [Q] at hQ_le
  linarith

end MSS251.CylinderTilting

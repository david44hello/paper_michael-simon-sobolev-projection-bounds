-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MSS251.Proofs.CylinderTiltingOneAngle

@[expose] public section

/-!
# MSS251.Proofs.CylinderTiltingMain

Part 3 of **Cylinder Tilting** (`graph_capacity.tex:89–108`):
- Multi-angle induction `multi_angle_tilting` from `cylinder_tilt_one_angle`
- Principal angles via spectral decomposition of `Π_P ∘ Π_E|_P`
- Full `n`-angle `cylinder_tilting` comparison `|A ∩ B_E| ≤ A_P(C)`.
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory ENNReal Pointwise
open MeasureTheory Set MSS251.InverseProfiles MSS251.CylinderTilting

namespace MSS251.CylinderTilting

/-! ### Part 3: Principal Angles and Full `n`-Angle Cylinder Tilting (`graph_capacity.tex:89–108`) -/

/-- Multi-angle tilted slice of a polyhedron `A ⊆ Euc n` with angles `θ : Fin n → ℝ` and offsets
`b : Fin n → ℝ`. -/
private def multiTiltSlice {n : ℕ} (A : Set (Euc n)) (θ b : Fin n → ℝ) : Set (Euc n) :=
  {u : Euc n | ‖u‖ ^ 2 + ∑ j : Fin n, (b j) ^ 2 ≤ 1 ∧
    (WithLp.toLp 2 fun j : Fin n => Real.cos (θ j) * u j - Real.sin (θ j) * b j) ∈ A}

private lemma multi_angle_tilting {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Euc n)} (hA : IsPolyhedron A)
    (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal ≤
      sSup {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θ i = 0 → b i = 0) ∧
        v = (volume (multiTiltSlice A θ b)).toReal} := by
  let θpref : ℕ → Fin n → ℝ := fun k i => if i.val < k then θ i else 0
  let M : ℕ → ℝ := fun k =>
    sSup {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θpref k i = 0 → b i = 0) ∧
      v = (volume (multiTiltSlice A (θpref k) b)).toReal}
  have hbdd : ∀ k, BddAbove {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θpref k i = 0 → b i = 0) ∧
      v = (volume (multiTiltSlice A (θpref k) b)).toReal} := fun k => by
    refine ⟨omega n, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    have hsub : multiTiltSlice A (θpref k) b ⊆ Metric.closedBall (0 : Euc n) 1 := fun u hu => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hsum : 0 ≤ ∑ j : Fin n, (b j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [hu.1, norm_nonneg u]
    have hle : volume (multiTiltSlice A (θpref k) b) ≤ ENNReal.ofReal (omega n) :=
      le_trans (measure_mono hsub) (by rw [volume_closedBall_euc n zero_le_one, one_pow, mul_one])
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto
  have hM0 : (volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal ≤ M 0 := by
    refine le_csSup (hbdd 0) ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    congr 2; ext u
    simp only [multiTiltSlice, θpref, Nat.not_lt_zero, ↓reduceIte, Real.cos_zero, one_mul,
      Real.sin_zero, zero_mul, sub_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero,
      mem_inter_iff, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    have h1 : (WithLp.toLp 2 fun j : Fin n => u j) = u := by ext j; rfl
    rw [h1]
    exact ⟨fun ⟨hA', hB⟩ => ⟨by nlinarith [norm_nonneg u], hA'⟩,
      fun ⟨hB, hA'⟩ => ⟨hA', by nlinarith [norm_nonneg u]⟩⟩
  have hstep : ∀ k : ℕ, k < n → M k ≤ M (k + 1) := by
    intro k hk
    let ik : Fin n := ⟨k, hk⟩
    have hne : {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θpref k i = 0 → b i = 0) ∧
        v = (volume (multiTiltSlice A (θpref k) b)).toReal}.Nonempty :=
      ⟨_, fun _ => 0, fun _ _ => rfl, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨b, hb0, rfl⟩
    by_cases hθk0 : θ ik = 0
    · have hpeq : θpref (k + 1) = θpref k := by
        ext i; dsimp only [θpref]
        by_cases h1 : i.val < k
        · have h2 : i.val < k + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : i.val < k + 1
          · have hi : i = ik := Fin.ext (by dsimp only [ik]; omega)
            simp [h1, h2, hi, hθk0]
          · simp [h1, h2]
      refine le_csSup (hbdd (k + 1)) ⟨b, fun i hi => hb0 i (hpeq ▸ hi), by rw [hpeq]⟩
    · have hbik0 : b ik = 0 := hb0 ik (by simp [θpref, ik])
      let sumRest : ℝ := ∑ j ∈ Finset.univ.erase ik, (b j) ^ 2
      have hsum_eq : ∑ j : Fin n, (b j) ^ 2 = sumRest := by
        have h := (Finset.add_sum_erase Finset.univ (fun j => (b j) ^ 2) (Finset.mem_univ ik)).symm
        rw [h, hbik0, zero_pow two_ne_zero, zero_add]
      by_cases hge1 : 1 ≤ sumRest
      · have : Nontrivial (Euc n) := by
          have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
          exact Module.nontrivial_of_finrank_pos this
        have hsub : multiTiltSlice A (θpref k) b ⊆ ({(0 : Euc n)} : Set (Euc n)) := by
          intro u hu
          have h0 : ‖u‖ = 0 := by nlinarith [hu.1, hsum_eq, norm_nonneg u, sq_nonneg ‖u‖]
          exact norm_eq_zero.mp h0
        rw [measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero]
        exact le_trans ENNReal.toReal_nonneg (le_csSup (hbdd (k + 1)) ⟨fun _ => 0, fun _ _ => rfl, rfl⟩)
      · push Not at hge1
        let R : ℝ := Real.sqrt (1 - sumRest)
        have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
        have hR2 : R ^ 2 = 1 - sumRest := Real.sq_sqrt (by linarith)
        let i₀ : Fin n := ⟨0, by omega⟩
        let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ ik
        let K : Set (Euc n) :=
          {x : Euc n | (WithLp.toLp 2 fun j : Fin n =>
            if j = ik then R * x i₀
            else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) ∈ A}
        have hK_poly : IsPolyhedron K := by
          rcases hA with ⟨m, a, c, rfl⟩
          let v : Fin m → Euc n := fun r =>
            WithLp.toLp 2 fun l : Fin n =>
              if l = i₀ then R * a r ik else R * Real.cos (θpref k (σ l)) * a r (σ l)
          let d : Fin m → ℝ := fun r =>
            c r + ∑ j ∈ Finset.univ.erase ik, Real.sin (θpref k j) * b j * a r j
          refine ⟨m, v, d, ?_⟩
          ext x
          simp only [K, mem_setOf_eq]
          refine forall_congr' fun r => ?_
          rw [PiLp.inner_apply, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
          have h1 := (Finset.add_sum_erase Finset.univ
            (fun j : Fin n =>
              (if j = ik then R * x i₀
               else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) * a r j)
            (Finset.mem_univ ik)).symm
          have h2 := (Finset.add_sum_erase Finset.univ
            (fun l : Fin n => x l * v r l) (Finset.mem_univ i₀)).symm
          have hswap_sum :
              ∑ l ∈ Finset.univ.erase i₀, x l * v r l =
              ∑ j ∈ Finset.univ.erase ik, Real.cos (θpref k j) * (R * x (σ j)) * a r j := by
            refine Finset.sum_bij (fun l _ => σ l)
              (fun l hl => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (by
                have := congrArg σ h; simp [σ] at this; exact this), Finset.mem_univ _⟩)
              (fun _ _ _ _ h => σ.injective h)
              (fun j hj => ⟨σ j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by
                have := congrArg σ h; simp [σ] at this; exact this), Finset.mem_univ _⟩, by simp [σ]⟩)
              (fun l hl => by
                have hne : l ≠ i₀ := (Finset.mem_erase.mp hl).1
                have hv : v r l = R * Real.cos (θpref k (σ l)) * a r (σ l) := by
                  change (if l = i₀ then _ else _) = _; simp [hne]
                rw [hv, show σ (σ l) = l by simp [σ]]; ring)
          have herase_split :
              ∑ j ∈ Finset.univ.erase ik,
                (if j = ik then R * x i₀
                 else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) * a r j =
              (∑ j ∈ Finset.univ.erase ik, Real.cos (θpref k j) * (R * x (σ j)) * a r j) -
              (∑ j ∈ Finset.univ.erase ik, Real.sin (θpref k j) * b j * a r j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ ik := (Finset.mem_erase.mp hj).1
            simp only [hne, ↓reduceIte]; ring
          change (∑ j : Fin n,
            (if j = ik then R * x i₀
             else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) * a r j) ≤ c r ↔
            (∑ l : Fin n, x l * v r l) ≤ d r
          rw [h1, herase_split, h2, hswap_sum]
          have hvi₀ : v r i₀ = R * a r ik := by
            change (if i₀ = i₀ then R * a r ik else R * Real.cos (θpref k (σ i₀)) * a r (σ i₀)) = R * a r ik
            simp
          simp only [↓reduceIte, hvi₀, d]
          constructor <;> intro h <;> linarith
        have h1angle := cylinder_tilt_one_angle hn hK_poly (hθ ik).1 (hθ ik).2
        rw [tiltMax_zero_eq] at h1angle
        let P_iso : Euc n ≃ₗᵢ[ℝ] Euc n :=
          { toLinearEquiv :=
              { toFun := fun x => WithLp.toLp 2 fun j : Fin n => x (σ j)
                invFun := fun y => WithLp.toLp 2 fun j : Fin n => y (σ j)
                map_add' := fun _ _ => by ext j; rfl
                map_smul' := fun _ _ => by ext j; rfl
                left_inv := fun x => by ext j; simp [σ]
                right_inv := fun y => by ext j; simp [σ] }
            norm_map' := fun x => by
              dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              have hsq : ‖WithLp.toLp 2 (fun j : Fin n => x (σ j))‖ ^ 2 = ‖x‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                exact Fintype.sum_equiv σ _ _ fun _ => rfl
              nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin n => x (σ j))), norm_nonneg x] }
        have hvol_scale : ∀ (S : Set (Euc n)),
            volume ((fun x : Euc n => R • P_iso x) '' S) = ENNReal.ofReal (R ^ n) * volume S := by
          intro S
          have himg : (fun x : Euc n => R • P_iso x) '' S = R • (P_iso '' S) := by
            ext z; simp [mem_image, mem_smul_set]
          have hPimg : P_iso '' S = P_iso.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S := by
            ext z; constructor
            · rintro ⟨x, hx, rfl⟩; simpa using hx
            · intro hz; exact ⟨P_iso.symm z, hz, P_iso.apply_symm_apply z⟩
          rw [himg, Measure.addHaar_smul volume R, finrank_euclideanSpace_fin,
            abs_of_pos (pow_pos hR_pos n), hPimg,
            P_iso.symm.measurePreserving.measure_preimage_equiv (f := P_iso.symm.toHomeomorph.toMeasurableEquiv) S]
        have hlhs_img : (fun x : Euc n => R • P_iso x) '' (K ∩ Metric.closedBall (0 : Euc n) 1) =
            multiTiltSlice A (θpref k) b := by
          ext u
          simp only [mem_image, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
            multiTiltSlice, mem_setOf_eq]
          constructor
          · rintro ⟨x, ⟨hxK, hx1⟩, rfl⟩
            have hnorm : ‖R • P_iso x‖ ^ 2 ≤ R ^ 2 := by
              rw [norm_smul, P_iso.norm_map, Real.norm_of_nonneg (le_of_lt hR_pos)]
              have hle : R * ‖x‖ ≤ R := by nlinarith
              have hnn : 0 ≤ R * ‖x‖ := mul_nonneg (le_of_lt hR_pos) (norm_nonneg x)
              nlinarith
            refine ⟨by rw [hsum_eq]; linarith, ?_⟩
            have hvec : (WithLp.toLp 2 fun j : Fin n =>
                Real.cos (θpref k j) * (R • P_iso x) j - Real.sin (θpref k j) * b j) =
                (WithLp.toLp 2 fun j : Fin n =>
                  if j = ik then R * x i₀
                  else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) := by
              ext j; by_cases hj : j = ik
              · subst hj
                have h0 : θpref k ik = 0 := by simp [θpref, ik]
                simp [h0, P_iso, σ]
              · simp [hj, P_iso]
            rw [hvec]; exact hxK
          · rintro ⟨hu1, huA⟩
            let x : Euc n := R⁻¹ • P_iso.symm u
            refine ⟨x, ⟨?_, ?_⟩, ?_⟩
            · have hvec : (WithLp.toLp 2 fun j : Fin n =>
                  if j = ik then R * x i₀
                  else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) =
                  (WithLp.toLp 2 fun j : Fin n => Real.cos (θpref k j) * u j - Real.sin (θpref k j) * b j) := by
                ext j
                have hRx : ∀ l : Fin n, R * x l = u (σ l) := fun l => by
                  change R * (R⁻¹ * u (σ l)) = u (σ l)
                  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hR_pos), one_mul]
                by_cases hj : j = ik
                · subst hj
                  have h0 : θpref k ik = 0 := by simp [θpref, ik]
                  simp [h0, hRx i₀, σ]
                · simp [hj, hRx (σ j), σ]
              change _ ∈ A; rw [hvec]; exact huA
            · rw [norm_smul, P_iso.symm.norm_map, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))]
              have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by rw [hsum_eq] at hu1; linarith
              have hle : ‖u‖ ≤ R := by nlinarith [norm_nonneg u]
              rw [inv_mul_le_iff₀ hR_pos, mul_one]; exact hle
            · dsimp only [x]; rw [map_smul, P_iso.apply_symm_apply, smul_smul,
                mul_inv_cancel₀ (ne_of_gt hR_pos), one_smul]
        have hlhs_vol : (volume (multiTiltSlice A (θpref k) b)).toReal =
            R ^ n * (volume (K ∩ Metric.closedBall (0 : Euc n) 1)).toReal := by
          rw [← hlhs_img, hvol_scale, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR_pos) n)]
        have hrhs_le : R ^ n * tiltMax hn K (θ ik) ≤ M (k + 1) := by
          unfold tiltMax
          rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (pow_nonneg (le_of_lt hR_pos) n)]
          have hne_t : ({v : ℝ | ∃ b₁ ∈ Icc (-1 : ℝ) 1, v = tiltVol hn K (θ ik) b₁}).Nonempty :=
            ⟨_, 0, by norm_num, rfl⟩
          refine csSup_le (hne_t.image _) ?_
          rintro _ ⟨_, ⟨b₁, _, rfl⟩, rfl⟩
          simp only [smul_eq_mul]
          let b' : Fin n → ℝ := fun j => if j = ik then R * b₁ else b j
          have hb'0 : ∀ i, θpref (k + 1) i = 0 → b' i = 0 := by
            intro i hi
            by_cases hik : i = ik
            · subst hik
              have hθ_eq : θpref (k + 1) ik = θ ik := by simp [θpref, ik]
              exact absurd (hθ_eq ▸ hi) hθk0
            · simp only [b', hik, ↓reduceIte]
              refine hb0 i ?_
              have hlt_iff : i.val < k ↔ i.val < k + 1 := by
                have hne : i.val ≠ k := fun h => hik (Fin.ext h)
                omega
              simpa [θpref, hlt_iff] using hi
          have himg_rhs : (fun x : Euc n => R • P_iso x) '' tiltSlice hn K (θ ik) b₁ ⊆
              multiTiltSlice A (θpref (k + 1)) b' := by
            rintro _ ⟨x, ⟨hx1, hxK⟩, rfl⟩
            have hnorm_sum : ‖R • P_iso x‖ ^ 2 + ∑ j : Fin n, (b' j) ^ 2 ≤ 1 := by
              rw [norm_smul, P_iso.norm_map, Real.norm_of_nonneg (le_of_lt hR_pos)]
              have hb'_sum : ∑ j : Fin n, (b' j) ^ 2 = (R * b₁) ^ 2 + sumRest := by
                rw [← Finset.add_sum_erase Finset.univ (fun j => (b' j) ^ 2) (Finset.mem_univ ik)]
                simp only [b', ↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun j hj => ?_
                have hne : j ≠ ik := (Finset.mem_erase.mp hj).1
                simp [hne]
              rw [hb'_sum]
              nlinarith [hR2, sq_nonneg R]
            refine ⟨hnorm_sum, ?_⟩
            have hvec : (WithLp.toLp 2 fun j : Fin n =>
                Real.cos (θpref (k + 1) j) * (R • P_iso x) j - Real.sin (θpref (k + 1) j) * b' j) =
                (WithLp.toLp 2 fun j : Fin n =>
                  if j = ik then R * (Real.cos (θ ik) * x i₀ - Real.sin (θ ik) * b₁)
                  else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) := by
              ext j; by_cases hj : j = ik
              · subst hj
                have h1 : θpref (k + 1) ik = θ ik := by simp [θpref, ik]
                change Real.cos (θpref (k + 1) ik) * (R * x (σ ik)) - Real.sin (θpref (k + 1) ik) * b' ik = _
                simp only [h1, ↓reduceIte, b', σ, Equiv.swap_apply_right]
                ring
              · have hlt_iff : j.val < k + 1 ↔ j.val < k := by
                  have hne : j.val ≠ k := fun h => hj (Fin.ext h); omega
                have h1 : θpref (k + 1) j = θpref k j := by simp [θpref, hlt_iff]
                change Real.cos (θpref (k + 1) j) * (R * x (σ j)) - Real.sin (θpref (k + 1) j) * b' j = _
                simp only [h1, hj, ↓reduceIte, b']
            rw [hvec]
            have hxK' : (WithLp.toLp 2 fun j : Fin n =>
                if j = ik then R * (Real.cos (θ ik) * x i₀ - Real.sin (θ ik) * b₁)
                else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) ∈ A := by
              have hx_eq : (WithLp.toLp 2 fun j : Fin n =>
                  if j = ik then R * (Real.cos (θ ik) * x i₀ - Real.sin (θ ik) * b₁)
                  else Real.cos (θpref k j) * (R * x (σ j)) - Real.sin (θpref k j) * b j) =
                (WithLp.toLp 2 fun j : Fin n =>
                  if j = ik then R * (WithLp.toLp 2 fun l : Fin n =>
                    if l = i₀ then Real.cos (θ ik) * x i₀ - Real.sin (θ ik) * b₁ else x l) i₀
                  else Real.cos (θpref k j) * (R * (WithLp.toLp 2 fun l : Fin n =>
                    if l = i₀ then Real.cos (θ ik) * x i₀ - Real.sin (θ ik) * b₁ else x l) (σ j)) -
                    Real.sin (θpref k j) * b j) := by
                ext j; by_cases hj : j = ik
                · simp [hj]
                · have hne : σ j ≠ i₀ := fun h => hj (by have := congrArg σ h; simp [σ] at this; exact this)
                  simp [hj, hne]
              rw [hx_eq]; exact hxK
            exact hxK'
          have hfin_rhs : volume (multiTiltSlice A (θpref (k + 1)) b') ≠ ⊤ := by
            have hsubB : multiTiltSlice A (θpref (k + 1)) b' ⊆ Metric.closedBall (0 : Euc n) 1 := fun u hu => by
              simp only [Metric.mem_closedBall, dist_zero_right]
              have hsum : 0 ≤ ∑ j : Fin n, (b' j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith [hu.1, norm_nonneg u]
            exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubB) (isCompact_closedBall (0 : Euc n) 1).measure_lt_top)
          have hvol_mono : ENNReal.ofReal (R ^ n) * volume (tiltSlice hn K (θ ik) b₁) ≤
              volume (multiTiltSlice A (θpref (k + 1)) b') := by
            rw [← hvol_scale]; exact measure_mono himg_rhs
          have hto := ENNReal.toReal_mono hfin_rhs hvol_mono
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR_pos) n)] at hto
          exact le_trans hto (le_csSup (hbdd (k + 1)) ⟨b', hb'0, rfl⟩)
        rw [hlhs_vol]
        exact le_trans (mul_le_mul_of_nonneg_left h1angle (pow_nonneg (le_of_lt hR_pos) n)) hrhs_le
  have hM0_le_Mn : M 0 ≤ M n := by
    have hind : ∀ k : ℕ, k ≤ n → M 0 ≤ M k := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact le_trans (ih (by omega)) (hstep k (by omega))
    exact hind n le_rfl
  have hθn : θpref n = θ := by ext i; simp [θpref, i.isLt]
  have hMn_eq : M n = sSup {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θ i = 0 → b i = 0) ∧
      v = (volume (multiTiltSlice A θ b)).toReal} := by
    dsimp only [M]; rw [hθn]
  rw [← hMn_eq]
  exact le_trans hM0 hM0_le_Mn

set_option maxHeartbeats 400000 in
/-- **Cylinder Tilting Comparison (`graph_capacity.tex:69–108`)**:
For `1 ≤ n ≤ D`, an `n`-plane `E ⊆ Euc D`, a closed convex polyhedron `A ⊆ Euc n` identified
with a subset of `E` via `eE : Euc n ≃ₗᵢ[ℝ] E`, any `n`-plane `P ⊆ Euc D`, and the cylinder
`C = {z ∈ B^D : eE.symm (Π_E z) ∈ A}`:
`(volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal ≤ maxParallelSection n P C`. -/
theorem cylinder_tilting {n D : ℕ} (hn : 1 ≤ n) (_hD : n ≤ D)
    (E : Submodule ℝ (Euc D)) (eE : Euc n ≃ₗᵢ[ℝ] E)
    {A : Set (Euc n)} (hA : IsPolyhedron A)
    (P : Submodule ℝ (Euc D)) (hP : Module.finrank ℝ P = n) :
    (volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal ≤
      maxParallelSection n P
        (Metric.closedBall (0 : Euc D) 1 ∩
          {z : Euc D | eE.symm (E.orthogonalProjectionOnto z) ∈ A}) := by
  let C : Set (Euc D) := Metric.closedBall (0 : Euc D) 1 ∩
    {z : Euc D | eE.symm (E.orthogonalProjectionOnto z) ∈ A}
  have : E.HasOrthogonalProjection := inferInstance
  have : P.HasOrthogonalProjection := inferInstance
  let S : P →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp
    (E.subtype.comp (E.orthogonalProjectionOnto.toLinearMap.comp P.subtype))
  have hproj_split : ∀ (V : Submodule ℝ (Euc D)) [V.HasOrthogonalProjection] (z : Euc D),
      (V.orthogonalProjectionOnto z : Euc D) + (Vᗮ.orthogonalProjectionOnto z : Euc D) = z := by
    intro V _ z
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal]
    simp [add_sub_cancel]
  have hproj_inner_left : ∀ (V : Submodule ℝ (Euc D)) [V.HasOrthogonalProjection] (z : Euc D) (v : V),
      inner ℝ (V.orthogonalProjectionOnto z : Euc D) (v : Euc D) = inner ℝ z (v : Euc D) := by
    intro V _ z v
    have hsplit := hproj_split V z
    have horth : inner ℝ (Vᗮ.orthogonalProjectionOnto z : Euc D) (v : Euc D) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal V _).mp (Vᗮ.orthogonalProjectionOnto z).2 _ v.2
    conv_rhs => rw [← hsplit]
    rw [inner_add_left, horth, add_zero]
  have hS_inner : ∀ x y : P, inner ℝ (S x) y =
      inner ℝ (E.orthogonalProjectionOnto (x : Euc D) : Euc D)
        (E.orthogonalProjectionOnto (y : Euc D) : Euc D) := by
    intro x y
    change inner ℝ (P.orthogonalProjectionOnto (E.orthogonalProjectionOnto (x : Euc D) : Euc D) : Euc D)
      (y : Euc D) = _
    rw [hproj_inner_left P _ y]
    have hsplit := hproj_split E (y : Euc D)
    conv_lhs => rw [← hsplit]
    rw [inner_add_right,
      (Submodule.mem_orthogonal E _).mp (Eᗮ.orthogonalProjectionOnto (y : Euc D)).2 _
        (E.orthogonalProjectionOnto (x : Euc D)).2, add_zero]
  have hS_symm : S.IsSymmetric := fun x y => by
    rw [hS_inner x y, real_inner_comm, ← hS_inner y x, real_inner_comm]
  let p_b : OrthonormalBasis (Fin n) ℝ P := hS_symm.eigenvectorBasis hP
  let lam : Fin n → ℝ := hS_symm.eigenvalues hP
  have hS_eig : ∀ i : Fin n, S (p_b i) = lam i • p_b i :=
    fun i => hS_symm.apply_eigenvectorBasis hP i
  have hlam_bounds : ∀ i : Fin n, 0 ≤ lam i ∧ lam i ≤ 1 := fun i => by
    have h1 : lam i = inner ℝ (S (p_b i)) (p_b i) := by
      rw [hS_eig i]
      change lam i = inner ℝ ((lam i • p_b i : P) : Euc D) (p_b i : Euc D)
      rw [SetLike.val_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖(p_b i : Euc D)‖ = 1 from p_b.orthonormal.1 i, one_pow, mul_one]
    rw [h1, hS_inner (p_b i) (p_b i), real_inner_self_eq_norm_sq]
    have hle : ‖(E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)‖ ≤ ‖(p_b i : Euc D)‖ := by
      have hsplit := hproj_split E (p_b i : Euc D)
      have horth : inner ℝ (E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)
          (Eᗮ.orthogonalProjectionOnto (p_b i : Euc D) : Euc D) = 0 :=
        (Submodule.mem_orthogonal E _).mp (Eᗮ.orthogonalProjectionOnto _).2 _
          (E.orthogonalProjectionOnto _).2
      have hsq : ‖(E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)‖ ^ 2 +
          ‖(Eᗮ.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)‖ ^ 2 = ‖(p_b i : Euc D)‖ ^ 2 := by
        conv_rhs => rw [← hsplit]
        rw [norm_add_sq_real, horth]; ring
      nlinarith [norm_nonneg (E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D),
        norm_nonneg (p_b i : Euc D), sq_nonneg ‖(Eᗮ.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)‖]
    have hp1 : ‖(p_b i : Euc D)‖ = 1 := p_b.orthonormal.1 i
    rw [hp1] at hle
    exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)]⟩
  let c : Fin n → ℝ := fun i => Real.sqrt (lam i)
  let s : Fin n → ℝ := fun i => Real.sqrt (1 - lam i)
  let θ : Fin n → ℝ := fun i => Real.arccos (c i)
  have hc_bounds : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hlam_bounds i).2⟩
  have hθ_bounds : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2 := fun i =>
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hc_bounds i).1⟩
  have hcos_θ : ∀ i, Real.cos (θ i) = c i := fun i =>
    Real.cos_arccos (by linarith [(hc_bounds i).1]) (hc_bounds i).2
  have hsin_θ : ∀ i, Real.sin (θ i) = s i := fun i => by
    rw [Real.sin_arccos]
    dsimp only [s, c]
    rw [Real.sq_sqrt (hlam_bounds i).1]
  let qE : Fin n → E := fun i => E.orthogonalProjectionOnto (p_b i : Euc D)
  let qPerp : Fin n → Euc D := fun i => (Eᗮ.orthogonalProjectionOnto (p_b i : Euc D) : Euc D)
  have hqE_inner : ∀ i j : Fin n, inner ℝ (qE i) (qE j) = if i = j then lam i else 0 := fun i j => by
    change inner ℝ (qE i : Euc D) (qE j : Euc D) = _
    rw [← hS_inner (p_b i) (p_b j), hS_eig i]
    change inner ℝ ((lam i • p_b i : P) : Euc D) (p_b j : Euc D) = _
    rw [SetLike.val_smul, real_inner_smul_left]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq,
        show ‖(p_b i : Euc D)‖ = 1 from p_b.orthonormal.1 i, one_pow, mul_one]
    · rw [if_neg hij, show inner ℝ (p_b i : Euc D) (p_b j : Euc D) = 0 from p_b.orthonormal.2 hij, mul_zero]
  have hqPerp_inner : ∀ i j : Fin n, inner ℝ (qPerp i) (qPerp j) = if i = j then 1 - lam i else 0 := by
    intro i j
    have hsplit : ∀ k : Fin n, (p_b k : Euc D) = (qE k : Euc D) + qPerp k :=
      fun k => (hproj_split E (p_b k : Euc D)).symm
    have hpi_pj : inner ℝ (p_b i : Euc D) (p_b j : Euc D) =
        inner ℝ (qE i : Euc D) (qE j : Euc D) + inner ℝ (qPerp i) (qPerp j) := by
      have ho1 : inner ℝ (qE i : Euc D) (qPerp j) = 0 :=
        (Submodule.mem_orthogonal E _).mp (Eᗮ.orthogonalProjectionOnto _).2 _ (qE i).2
      have ho2 : inner ℝ (qPerp i) (qE j : Euc D) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal E _).mp (Eᗮ.orthogonalProjectionOnto _).2 _ (qE j).2
      conv_lhs => rw [hsplit i, hsplit j]
      rw [inner_add_left, inner_add_right, inner_add_right, ho1, ho2, add_zero, zero_add]
    have hpb : inner ℝ (p_b i : Euc D) (p_b j : Euc D) = if i = j then 1 else 0 := by
      change inner ℝ (p_b i) (p_b j) = _
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, p_b.orthonormal.1 i, one_pow]
      · rw [if_neg hij]; exact p_b.orthonormal.2 hij
    have hqE' : inner ℝ (qE i : Euc D) (qE j : Euc D) = if i = j then lam i else 0 := hqE_inner i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hpb hqE' ⊢; linarith
    · simp only [hij, ↓reduceIte] at hpb hqE' ⊢; linarith
  let Ipos : Finset (Fin n) := Finset.univ.filter fun i => 0 < c i
  let Izero : Finset (Fin n) := Finset.univ.filter fun i => ¬ 0 < c i
  let uE : Ipos → E := fun i => (c i.1)⁻¹ • qE i.1
  have huE_orth : Orthonormal ℝ uE := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hci : 0 < c i.1 := (Finset.mem_filter.mp i.2).2
      have hsq : ‖uE i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [uE]
        change inner ℝ (((c i.1)⁻¹ • qE i.1 : E) : Euc D) (((c i.1)⁻¹ • qE i.1 : E) : Euc D) = 1
        rw [SetLike.val_smul, real_inner_smul_left, real_inner_smul_right]
        have hq : inner ℝ (qE i.1 : Euc D) (qE i.1 : Euc D) = lam i.1 := by
          simpa using hqE_inner i.1 i.1
        rw [hq, show lam i.1 = (c i.1) ^ 2 from (Real.sq_sqrt (hlam_bounds i.1).1).symm]
        field_simp [ne_of_gt hci]
      nlinarith [norm_nonneg (uE i)]
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      dsimp only [uE]
      change inner ℝ (((c i.1)⁻¹ • qE i.1 : E) : Euc D) (((c j.1)⁻¹ • qE j.1 : E) : Euc D) = 0
      rw [SetLike.val_smul, SetLike.val_smul, real_inner_smul_left, real_inner_smul_right]
      have hq : inner ℝ (qE i.1 : Euc D) (qE j.1 : Euc D) = 0 := by
        simpa [hne] using hqE_inner i.1 j.1
      rw [hq, mul_zero, mul_zero]
  let VE : Submodule ℝ E := Submodule.span ℝ (Set.range uE)
  have hVE_dim : Module.finrank ℝ VE = Ipos.card := by
    rw [finrank_span_eq_card huE_orth.linearIndependent, Fintype.card_coe]
  have hE_dim : Module.finrank ℝ E = n := by rw [← eE.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hVEp_dim : Module.finrank ℝ VEᗮ = Izero.card := by
    have h1 := Submodule.finrank_add_finrank_orthogonal VE
    have h2 : Ipos.card + Izero.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => 0 < c i)
      simpa [Ipos, Izero] using this
    omega
  let bVEp := (stdOrthonormalBasis ℝ VEᗮ).reindex (finCongr hVEp_dim)
  let eqZ : Izero ≃ Fin Izero.card := Izero.equivFin
  let eE_vec : Fin n → E := fun i =>
    if h : 0 < c i then uE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
    else (bVEp (eqZ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩) : E)
  have heE_orth : Orthonormal ℝ eE_vec := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp only [eE_vec]; split_ifs with h
      · exact huE_orth.1 _
      · exact bVEp.orthonormal.1 _
    · dsimp only [eE_vec]; split_ifs with hi hj
      · exact huE_orth.2 (fun h => hij (congrArg Subtype.val h))
      · exact (Submodule.mem_orthogonal VE _).mp (bVEp _).2 _ (Submodule.subset_span ⟨_, rfl⟩)
      · rw [real_inner_comm]
        exact (Submodule.mem_orthogonal VE _).mp (bVEp _).2 _ (Submodule.subset_span ⟨_, rfl⟩)
      · exact bVEp.orthonormal.2 (fun h => hij (congrArg Subtype.val (eqZ.injective h)))
  let e_E : OrthonormalBasis (Fin n) ℝ E :=
    OrthonormalBasis.mkOfOrthogonalEqBot heE_orth (by
      rw [eq_bot_iff]; intro x hx
      have htop : Submodule.span ℝ (Set.range eE_vec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card heE_orth.linearIndependent, Fintype.card_fin, hE_dim])
      have hx0 : inner ℝ x x = 0 := (Submodule.mem_orthogonal _ _).mp hx x (htop.symm ▸ Submodule.mem_top)
      exact inner_self_eq_zero.mp hx0)
  have hqE_eq : ∀ i : Fin n, qE i = c i • e_E i := fun i => by
    have he_val : e_E i = eE_vec i := by simp [e_E]
    rw [he_val]; dsimp only [eE_vec]
    by_cases hc_pos : 0 < c i
    · rw [dif_pos hc_pos]; dsimp only [uE]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
    · rw [dif_neg hc_pos]
      have hc0 : c i = 0 := le_antisymm (not_lt.mp hc_pos) (hc_bounds i).1
      have hlam0 : lam i = 0 := by
        have h1 := Real.sq_sqrt (hlam_bounds i).1
        dsimp only [c] at hc0; rw [hc0] at h1; linarith
      have hq0 : qE i = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp; rw [hqE_inner i i, if_pos rfl, hlam0]
      exact hq0.trans ((zero_smul ℝ _).symm.trans (congrArg (· • _) hc0.symm))
  let f_vec : Fin n → Euc D := fun i => if 0 < s i then (s i)⁻¹ • qPerp i else 0
  let w : Fin n → Euc D := fun i => if 0 < s i then -(s i) • (e_E i : Euc D) + c i • f_vec i else 0
  have hqPerp_eq : ∀ i : Fin n, qPerp i = s i • f_vec i := fun i => by
    dsimp only [f_vec]
    by_cases hs_pos : 0 < s i
    · rw [if_pos hs_pos, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
    · have hs0 : s i = 0 := le_antisymm (not_lt.mp hs_pos) (Real.sqrt_nonneg _)
      have h1m : 1 - lam i = 0 := by
        have h1 := Real.sq_sqrt (sub_nonneg.mpr (hlam_bounds i).2)
        dsimp only [s] at hs0; rw [hs0] at h1; linarith
      have hq0 : qPerp i = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp; rw [hqPerp_inner i i, if_pos rfl, h1m]
      rw [hs0, zero_smul, hq0]
  have hf_Eperp : ∀ i : Fin n, f_vec i ∈ Eᗮ := fun i => by
    dsimp only [f_vec]; split_ifs
    · exact Eᗮ.smul_mem _ (Eᗮ.orthogonalProjectionOnto (p_b i : Euc D)).2
    · exact Submodule.zero_mem _
  have hf_inner : ∀ i j : Fin n, 0 < s i → 0 < s j → inner ℝ (f_vec i) (f_vec j) = if i = j then 1 else 0 := by
    intro i j hsi hsj
    dsimp only [f_vec]; rw [if_pos hsi, if_pos hsj, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hqPerp_inner]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl,
        show 1 - lam i = (s i) ^ 2 from (Real.sq_sqrt (sub_nonneg.mpr (hlam_bounds i).2)).symm]
      field_simp [ne_of_gt hsi]
    · rw [if_neg hij, if_neg hij, mul_zero, mul_zero]
  have hp_decomp : ∀ i : Fin n, (p_b i : Euc D) = c i • (e_E i : Euc D) + s i • f_vec i := fun i => by
    have hsplit := hproj_split E (p_b i : Euc D)
    rw [← hsplit, show (E.orthogonalProjectionOnto (p_b i : Euc D) : Euc D) = (qE i : Euc D) from rfl,
      hqE_eq i, show (Eᗮ.orthogonalProjectionOnto (p_b i : Euc D) : Euc D) = qPerp i from rfl,
      hqPerp_eq i]; rfl
  have hw_Pperp : ∀ i : Fin n, w i ∈ Pᗮ := fun i => by
    dsimp only [w]; split_ifs with hsi
    · rw [Submodule.mem_orthogonal]
      intro x hxP
      have hx_sum : (x : Euc D) = ∑ j : Fin n, inner ℝ (p_b j) ⟨x, hxP⟩ • (p_b j : Euc D) := by
        have h := congrArg Subtype.val (p_b.sum_repr' ⟨x, hxP⟩).symm
        simpa using h
      rw [hx_sum, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, conj_trivial, hp_decomp j, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have h1 : inner ℝ (e_E j : Euc D) (f_vec i) = 0 :=
        (Submodule.mem_orthogonal E _).mp (hf_Eperp i) _ (e_E j).2
      have h2 : inner ℝ (f_vec j) (e_E i : Euc D) = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal E _).mp (hf_Eperp j) _ (e_E i).2
      have h3 : inner ℝ (e_E j : Euc D) (e_E i : Euc D) = if j = i then 1 else 0 := by
        change inner ℝ (e_E j) (e_E i) = _
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, real_inner_self_eq_norm_sq, e_E.orthonormal.1 j, one_pow]
        · rw [if_neg hji]; exact e_E.orthonormal.2 hji
      have h4 : s j * inner ℝ (f_vec j) (f_vec i) = if j = i then s i else 0 := by
        by_cases hsj : 0 < s j
        · rw [hf_inner j i hsj hsi]; by_cases hji : j = i <;> simp [hji]
        · have hsj0 : s j = 0 := le_antisymm (not_lt.mp hsj) (Real.sqrt_nonneg _)
          have hne : j ≠ i := fun h => hsj (h ▸ hsi)
          simp [hsj0, hne]
      rw [h1, h2, h3]; simp only [mul_zero, add_zero, zero_add]
      have h5 : c j * (-s i * (if j = i then (1 : ℝ) else 0)) + c i * (s j * inner ℝ (f_vec j) (f_vec i)) = 0 := by
        rw [h4]; by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hgoal : c j * (-s i * (if j = i then (1 : ℝ) else 0)) + s j * (c i * inner ℝ (f_vec j) (f_vec i)) = 0 := by
        linarith
      rw [hgoal, mul_zero]
    · exact Submodule.zero_mem _
  have hw_inner : ∀ i j : Fin n, 0 < s i → 0 < s j → inner ℝ (w i) (w j) = if i = j then 1 else 0 := by
    intro i j hsi hsj
    dsimp only [w]; rw [if_pos hsi, if_pos hsj, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h1 : inner ℝ (e_E i : Euc D) (f_vec j) = 0 := (Submodule.mem_orthogonal E _).mp (hf_Eperp j) _ (e_E i).2
    have h2 : inner ℝ (f_vec i) (e_E j : Euc D) = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal E _).mp (hf_Eperp i) _ (e_E j).2
    rw [h1, h2, hf_inner i j hsi hsj]
    have h3 : inner ℝ (e_E i : Euc D) (e_E j : Euc D) = if i = j then 1 else 0 := by
      change inner ℝ (e_E i) (e_E j) = _
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, e_E.orthonormal.1 i, one_pow]
      · rw [if_neg hij]; exact e_E.orthonormal.2 hij
    rw [h3]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      have hsc : (c i) ^ 2 + (s i) ^ 2 = 1 := by
        dsimp only [c, s]; rw [Real.sq_sqrt (hlam_bounds i).1, Real.sq_sqrt (sub_nonneg.mpr (hlam_bounds i).2)]; ring
      linarith
    · simp [hij]
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := e_E.repr.symm.trans eE.symm
  let A' : Set (Euc n) := U ⁻¹' A
  have hA'_poly : IsPolyhedron A' := by
    rcases hA with ⟨m, a, d, rfl⟩
    refine ⟨m, fun j => U.symm (a j), d, ?_⟩
    ext x; simp only [A', mem_preimage, mem_setOf_eq]
    refine forall_congr' fun j => ?_
    have h1 : inner ℝ (U.symm (a j)) x = inner ℝ (a j) (U x) := by
      calc
        inner ℝ (U.symm (a j)) x = inner ℝ (U (U.symm (a j))) (U x) := (U.inner_map_map _ _).symm
        _ = inner ℝ (a j) (U x) := by simp
    rw [h1]
  have hvol_A' : (volume (A ∩ Metric.closedBall (0 : Euc n) 1)).toReal =
      (volume (A' ∩ Metric.closedBall (0 : Euc n) 1)).toReal := by
    have hpre : U ⁻¹' (A ∩ Metric.closedBall (0 : Euc n) 1) = A' ∩ Metric.closedBall (0 : Euc n) 1 := by
      ext x; simp [A', Metric.mem_closedBall, dist_zero_right, U.norm_map]
    rw [← hpre, U.measurePreserving.measure_preimage
      (hA.isClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet]
  rw [hvol_A']
  refine le_trans (multi_angle_tilting hn hA'_poly θ hθ_bounds) ?_
  unfold maxParallelSection
  have hne_s : {v : ℝ | ∃ b : Fin n → ℝ, (∀ i, θ i = 0 → b i = 0) ∧
      v = (volume (multiTiltSlice A' θ b)).toReal}.Nonempty :=
    ⟨_, fun _ => 0, fun _ _ => rfl, rfl⟩
  refine csSup_le hne_s ?_
  rintro _ ⟨b, hb0, rfl⟩
  let b_vec : Euc D := ∑ i : Fin n, b i • w i
  have hb_Pperp : b_vec ∈ Pᗮ := Submodule.sum_mem _ fun i _ => Pᗮ.smul_mem (b i) (hw_Pperp i)
  have hb_norm_sq : ‖b_vec‖ ^ 2 = ∑ i : Fin n, (b i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin n, inner ℝ (b i • w i) (b j • w j) = if j = i then (b i) ^ 2 else 0 := by
      intro j
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      by_cases hsi : 0 < s i
      · by_cases hsj : 0 < s j
        · rw [hw_inner i j hsi hsj]
          by_cases hji : j = i
          · subst hji; simp; ring
          · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
        · have hsj0 : s j = 0 := le_antisymm (not_lt.mp hsj) (Real.sqrt_nonneg _)
          have hθj0 : θ j = 0 := by
            have h2 : c j = 1 := by
              have hsc : (c j) ^ 2 + (s j) ^ 2 = 1 := by
                dsimp only [c, s]; rw [Real.sq_sqrt (hlam_bounds j).1, Real.sq_sqrt (sub_nonneg.mpr (hlam_bounds j).2)]; ring
              nlinarith [hc_bounds j]
            dsimp only [θ]; rw [h2, Real.arccos_one]
          have hne : j ≠ i := fun h => hsj (h ▸ hsi)
          simp [hb0 j hθj0, hne]
      · have hsi0 : s i = 0 := le_antisymm (not_lt.mp hsi) (Real.sqrt_nonneg _)
        have hθi0 : θ i = 0 := by
          have h2 : c i = 1 := by
            have hsc : (c i) ^ 2 + (s i) ^ 2 = 1 := by
              dsimp only [c, s]; rw [Real.sq_sqrt (hlam_bounds i).1, Real.sq_sqrt (sub_nonneg.mpr (hlam_bounds i).2)]; ring
            nlinarith [hc_bounds i]
          dsimp only [θ]; rw [h2, Real.arccos_one]
        simp [hb0 i hθi0]
    simp [hterm]
  have hp_b_repr_symm : ∀ v : Euc n, p_b.repr.symm v = ∑ i : Fin n, v i • p_b i := fun v => by
    have h := (p_b.sum_repr' (p_b.repr.symm v)).symm
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← p_b.repr_apply_apply, p_b.repr.apply_symm_apply]
  have he_E_repr_symm : ∀ v : Euc n, e_E.repr.symm v = ∑ i : Fin n, v i • e_E i := fun v => by
    have h := (e_E.sum_repr' (e_E.repr.symm v)).symm
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← e_E.repr_apply_apply, e_E.repr.apply_symm_apply]
  let g : Euc n → Euc D := fun u => b_vec + ∑ i : Fin n, u i • (p_b i : Euc D)
  have hg_iso : Isometry g := Isometry.of_dist_eq fun u₁ u₂ => by
    dsimp only [g]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, (u₁ i • (p_b i : Euc D) - u₂ i • (p_b i : Euc D))) =
        (p_b.repr.symm (u₁ - u₂) : Euc D) := by
      have h := hp_b_repr_symm (u₁ - u₂)
      have hcoe := congrArg Subtype.val h
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, PiLp.sub_apply] at hcoe
      rw [hcoe]
      refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
    rw [h1, show ‖(p_b.repr.symm (u₁ - u₂) : Euc D)‖ = ‖p_b.repr.symm (u₁ - u₂)‖ from rfl,
      p_b.repr.symm.norm_map]
  have hsub : g '' multiTiltSlice A' θ b ⊆ C ∩ ((fun x => b_vec + x) '' (P : Set (Euc D))) := by
    rintro _ ⟨u, ⟨hu1, huA'⟩, rfl⟩
    have hpu_P : (∑ i : Fin n, u i • (p_b i : Euc D)) ∈ P :=
      Submodule.sum_mem P fun i _ => P.smul_mem (u i) (p_b i).2
    have hpu_norm : ‖∑ i : Fin n, u i • (p_b i : Euc D)‖ = ‖u‖ := by
      have h := congrArg Subtype.val (hp_b_repr_symm u)
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at h
      rw [← h, show ‖(p_b.repr.symm u : Euc D)‖ = ‖p_b.repr.symm u‖ from rfl, p_b.repr.symm.norm_map]
    refine ⟨⟨?_, ?_⟩, ∑ i : Fin n, u i • (p_b i : Euc D), hpu_P, rfl⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have horth : inner ℝ (∑ i : Fin n, u i • (p_b i : Euc D)) b_vec = 0 :=
        (Submodule.mem_orthogonal P _).mp hb_Pperp _ hpu_P
      have hsq : ‖g u‖ ^ 2 = ‖u‖ ^ 2 + ∑ i : Fin n, (b i) ^ 2 := by
        dsimp only [g]
        rw [add_comm b_vec _, norm_add_sq_real, horth, hpu_norm, hb_norm_sq]; ring
      have hle1 : ‖g u‖ ^ 2 ≤ 1 := by rw [hsq]; exact hu1
      nlinarith [norm_nonneg (g u)]
    · have hproj : E.orthogonalProjectionOnto (g u) =
          e_E.repr.symm (WithLp.toLp 2 fun i : Fin n => Real.cos (θ i) * u i - Real.sin (θ i) * b i) := by
        have hproj_p : ∀ i : Fin n, E.orthogonalProjectionOnto (p_b i : Euc D) = c i • e_E i := hqE_eq
        have hproj_w : ∀ i : Fin n, b i • E.orthogonalProjectionOnto (w i) = (-(s i * b i)) • e_E i := by
          intro i
          by_cases hsi : 0 < s i
          · dsimp only [w]; rw [if_pos hsi, map_add, map_smul, map_smul,
              Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hf_Eperp i), smul_zero, add_zero,
              Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e_E i), smul_smul]
            congr 1; ring
          · have hsi0 : s i = 0 := le_antisymm (not_lt.mp hsi) (Real.sqrt_nonneg _)
            dsimp only [w]; rw [if_neg hsi, map_zero, smul_zero, hsi0, zero_mul, neg_zero, zero_smul]
        dsimp only [g, b_vec]
        rw [map_add, map_sum, map_sum]
        simp_rw [map_smul, hproj_p, hproj_w]
        rw [← Finset.sum_add_distrib, he_E_repr_symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← add_smul]
        congr 1
        change -(s i * b i) + u i * c i = Real.cos (θ i) * u i - Real.sin (θ i) * b i
        rw [hcos_θ i, hsin_θ i]; ring
      change eE.symm (E.orthogonalProjectionOnto (g u)) ∈ A
      rw [hproj]
      exact huA'
  have hmu_eq : (μHE[n] : Measure (Euc n)) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc n)
    rwa [finrank_euclideanSpace_fin] at h
  have hmu_le : volume (multiTiltSlice A' θ b) ≤
      μHE[n] (C ∩ ((fun x => b_vec + x) '' (P : Set (Euc D)))) := by
    calc
      volume (multiTiltSlice A' θ b) = μHE[n] (multiTiltSlice A' θ b) := hmu_eq.symm ▸ rfl
      _ = μHE[n] (g '' multiTiltSlice A' θ b) := by
          simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
          rw [hg_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
      _ ≤ μHE[n] (C ∩ ((fun x => b_vec + x) '' (P : Set (Euc D)))) := measure_mono hsub
  have hsec_le_omega : ∀ b' : Euc D, b' ∈ Pᗮ →
      μHE[n] (C ∩ ((fun x => b' + x) '' (P : Set (Euc D)))) ≤ ENNReal.ofReal (omega n) := by
    intro b' hb'
    let eP : Euc n ≃ₗᵢ[ℝ] P := ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)).repr.symm
    let g₁ : Euc n → Euc D := fun y => b' + (eP y : Euc D)
    have hg₁ : Isometry g₁ := Isometry.of_dist_eq fun y₁ y₂ => by
      dsimp only [g₁]; rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
        ← Submodule.coe_sub, ← map_sub,
        show ‖(eP (y₁ - y₂) : Euc D)‖ = ‖eP (y₁ - y₂)‖ from rfl, eP.norm_map]
    have hsubB : C ∩ ((fun x => b' + x) '' (P : Set (Euc D))) ⊆ g₁ '' Metric.closedBall (0 : Euc n) 1 := by
      rintro z ⟨hzC, x, hxP, rfl⟩
      have hzn : ‖b' + x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzC.1
      have horth : inner ℝ x b' = 0 := (Submodule.mem_orthogonal P _).mp hb' _ hxP
      have hsq : ‖x‖ ^ 2 + ‖b'‖ ^ 2 = ‖b' + x‖ ^ 2 := by
        rw [add_comm b' x, norm_add_sq_real, horth]; ring
      have hxn : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg (b' + x), sq_nonneg ‖b'‖]
      exact ⟨eP.symm ⟨x, hxP⟩, by simpa [Metric.mem_closedBall, dist_zero_right, eP.symm.norm_map] using hxn,
        by simp [g₁]⟩
    calc
      μHE[n] (C ∩ ((fun x => b' + x) '' (P : Set (Euc D))))
        ≤ μHE[n] (g₁ '' Metric.closedBall (0 : Euc n) 1) := measure_mono hsubB
      _ = μHE[n] (Metric.closedBall (0 : Euc n) 1) := by
          simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
          rw [hg₁.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
      _ = ENNReal.ofReal (omega n) := by rw [hmu_eq, volume_closedBall_euc n zero_le_one, one_pow, mul_one]
  have hbdd_P : BddAbove {v : ℝ | ∃ b' : Euc D, b' ∈ Pᗮ ∧
      v = (μHE[n] (C ∩ ((fun x => b' + x) '' (P : Set (Euc D))))).toReal} := by
    refine ⟨omega n, ?_⟩
    rintro _ ⟨b', hb', rfl⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsec_le_omega b' hb')
    rwa [ENNReal.toReal_ofReal (le_of_lt (omega_pos n))] at hto
  have hfin_rhs : μHE[n] (C ∩ ((fun x => b_vec + x) '' (P : Set (Euc D)))) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hsec_le_omega b_vec hb_Pperp) ENNReal.ofReal_lt_top)
  exact le_trans (ENNReal.toReal_mono hfin_rhs hmu_le) (le_csSup hbdd_P ⟨b_vec, hb_Pperp, rfl⟩)

end MSS251.CylinderTilting

/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# MSS251.Statements.HaarConstants

Analytic and numerical inequalities for the universal Haar projection constants
`κ_{n,m}` and `κ_{n,∞}` in Theorem 3.1(a)–(c) (`proj_lift.tex:12–55`).
-/

open Filter Topology
open scoped BigOperators

namespace MSS251.HaarConstants

/-! ### Convexity and Gautschi inequalities for `Real.Gamma` -/

private lemma gamma_ratio_upper {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
  have hx1 : 0 < x + 1 := by linarith
  have hxs : 0 < x + s := by linarith
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hconv := Real.convexOn_log_Gamma
  have hmem_x : x ∈ Set.Ioi (0 : ℝ) := hx
  have hmem_x1 : x + 1 ∈ Set.Ioi (0 : ℝ) := hx1
  have h1s : 0 ≤ 1 - s := by linarith
  have hsum : (1 - s) + s = 1 := by ring
  have hcomb : (1 - s) * x + s * (x + 1) = x + s := by ring
  have hineq := hconv.2 hmem_x hmem_x1 h1s hs0 hsum
  simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
  have hgx1_eq : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hlog1 : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
    rw [hgx1_eq, Real.log_mul hx.ne' hgx.ne']
  have hlog_bound : Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) ≤ s * Real.log x := by
    rw [hlog1] at hineq
    linarith
  rw [← Real.log_div hgxs.ne' hgx.ne', ← Real.log_rpow hx] at hlog_bound
  exact (Real.log_le_log_iff (div_pos hgxs hgx) (Real.rpow_pos_of_pos hx s)).mp hlog_bound

private lemma gamma_ratio_lower {x s : ℝ} (hxs1 : 1 < x + s) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (x + s - 1) ^ s ≤ Real.Gamma (x + s) / Real.Gamma x := by
  have hx : 0 < x := by linarith
  have hxs : 0 < x + s := by linarith
  have hxs_sub : 0 < x + s - 1 := by linarith
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgxss : 0 < Real.Gamma (x + s - 1) := Real.Gamma_pos_of_pos hxs_sub
  have hconv := Real.convexOn_log_Gamma
  have hmem1 : x + s - 1 ∈ Set.Ioi (0 : ℝ) := hxs_sub
  have hmem2 : x + s ∈ Set.Ioi (0 : ℝ) := hxs
  have h1s : 0 ≤ 1 - s := by linarith
  have hsum : s + (1 - s) = 1 := by ring
  have hcomb : s * (x + s - 1) + (1 - s) * (x + s) = x := by ring
  have hineq := hconv.2 hmem1 hmem2 hs0 h1s hsum
  simp only [Function.comp_apply, smul_eq_mul, hcomb] at hineq
  have hg_eq : Real.Gamma (x + s) = (x + s - 1) * Real.Gamma (x + s - 1) := by
    have hstep := Real.Gamma_add_one hxs_sub.ne'
    have harg : x + s - 1 + 1 = x + s := by ring
    rw [harg] at hstep
    exact hstep
  have hlog_eq : Real.log (Real.Gamma (x + s)) =
      Real.log (x + s - 1) + Real.log (Real.Gamma (x + s - 1)) := by
    rw [hg_eq, Real.log_mul hxs_sub.ne' hgxss.ne']
  have hlog_bound : s * Real.log (x + s - 1) ≤
      Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) := by
    have hlog_eq' : Real.log (Real.Gamma (x + s - 1)) =
        Real.log (Real.Gamma (x + s)) - Real.log (x + s - 1) := by linarith
    rw [hlog_eq'] at hineq
    linarith
  rw [← Real.log_rpow hxs_sub, ← Real.log_div hgxs.ne' hgx.ne'] at hlog_bound
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hxs_sub s) (div_pos hgxs hgx)).mp hlog_bound

private lemma log_gamma_diff_mono {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) ≤
      Real.log (Real.Gamma (y + s)) - Real.log (Real.Gamma y) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · exact le_rfl
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp
  have hys : 0 < y + s := by linarith
  have hden : 0 < y - x + s := by linarith
  have hconv := Real.convexOn_log_Gamma
  have hx_mem : x ∈ Set.Ioi (0 : ℝ) := hx
  have hys_mem : y + s ∈ Set.Ioi (0 : ℝ) := hys
  set a : ℝ := (y - x) / (y - x + s)
  set b : ℝ := s / (y - x + s)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
  have hcomb1 : a * x + b * (y + s) = x + s := by
    dsimp [a, b]
    field_simp
    ring
  have hcomb2 : b * x + a * (y + s) = y := by
    dsimp [a, b]
    field_simp
    ring
  have h1 := hconv.2 hx_mem hys_mem ha hb hab
  have h2 := hconv.2 hx_mem hys_mem hb ha (by linarith)
  simp only [Function.comp_apply, smul_eq_mul, hcomb1] at h1
  simp only [Function.comp_apply, smul_eq_mul, hcomb2] at h2
  have hsum : Real.log (Real.Gamma (x + s)) + Real.log (Real.Gamma y) ≤
      (a + b) * Real.log (Real.Gamma x) + (b + a) * Real.log (Real.Gamma (y + s)) := by
    linarith
  rw [hab, add_comm b a, hab, one_mul, one_mul] at hsum
  linarith

private lemma gamma_ratio_mono {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    Real.Gamma (x + s) / Real.Gamma x ≤ Real.Gamma (y + s) / Real.Gamma y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hxs : 0 < x + s := by linarith
  have hys : 0 < y + s := by linarith
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgys : 0 < Real.Gamma (y + s) := Real.Gamma_pos_of_pos hys
  have hlog := log_gamma_diff_mono hx hxy hs
  rw [← Real.log_div hgxs.ne' hgx.ne', ← Real.log_div hgys.ne' hgy.ne'] at hlog
  exact (Real.log_le_log_iff (div_pos hgxs hgx) (div_pos hgys hgy)).mp hlog

private lemma log_gamma_scale_le {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x)) ≤
      Real.log (Real.Gamma (x + (n : ℝ) * s)) - Real.log (Real.Gamma x) := by
  rcases eq_or_lt_of_le hn with rfl | hn'
  · simp
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
  have hxns : 0 < x + (n : ℝ) * s := by positivity
  have hconv := Real.convexOn_log_Gamma
  have hx_mem : x ∈ Set.Ioi (0 : ℝ) := hx
  have hxns_mem : x + (n : ℝ) * s ∈ Set.Ioi (0 : ℝ) := hxns
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set a : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  set b : ℝ := 1 / (n : ℝ)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by linarith) hn_pos.le
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hcomb : a * x + b * (x + (n : ℝ) * s) = x + s := by
    dsimp [a, b]
    field_simp
    ring
  have h1 := hconv.2 hx_mem hxns_mem ha hb hab
  simp only [Function.comp_apply, smul_eq_mul, hcomb] at h1
  have h2 : (n : ℝ) * Real.log (Real.Gamma (x + s)) ≤
      (n : ℝ) * (a * Real.log (Real.Gamma x) + b * Real.log (Real.Gamma (x + (n : ℝ) * s))) :=
    mul_le_mul_of_nonneg_left h1 hn_pos.le
  have hna : (n : ℝ) * a = (n : ℝ) - 1 := by
    dsimp [a]
    field_simp
  have hnb : (n : ℝ) * b = 1 := by
    dsimp [b]
    field_simp
  have h3 : (n : ℝ) * (a * Real.log (Real.Gamma x) + b * Real.log (Real.Gamma (x + (n : ℝ) * s))) =
      ((n : ℝ) - 1) * Real.log (Real.Gamma x) + Real.log (Real.Gamma (x + (n : ℝ) * s)) := by
    calc (n : ℝ) * (a * Real.log (Real.Gamma x) + b * Real.log (Real.Gamma (x + (n : ℝ) * s)))
        = ((n : ℝ) * a) * Real.log (Real.Gamma x) + ((n : ℝ) * b) * Real.log (Real.Gamma (x + (n : ℝ) * s)) := by ring
      _ = ((n : ℝ) - 1) * Real.log (Real.Gamma x) + Real.log (Real.Gamma (x + (n : ℝ) * s)) := by
          rw [hna, hnb, one_mul]
  rw [h3] at h2
  linarith

private lemma gamma_ratio_pow_le {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (n : ℕ) (hn : 1 ≤ n) :
    (Real.Gamma (x + s) / Real.Gamma x) ^ n ≤ Real.Gamma (x + (n : ℝ) * s) / Real.Gamma x := by
  have hxs : 0 < x + s := by linarith
  have hxns : 0 < x + (n : ℝ) * s := by positivity
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgxns : 0 < Real.Gamma (x + (n : ℝ) * s) := Real.Gamma_pos_of_pos hxns
  have hlog := log_gamma_scale_le hx hs n hn
  rw [← Real.log_div hgxs.ne' hgx.ne', ← Real.log_pow,
    ← Real.log_div hgxns.ne' hgx.ne'] at hlog
  exact (Real.log_le_log_iff (pow_pos (div_pos hgxs hgx) n) (div_pos hgxns hgx)).mp hlog

/-! ### Helper functional `kappaFactor` and `kappaInf < kappa` -/

private noncomputable def kappaFactor (n : ℕ) (A : ℝ) : ℝ :=
  let p : ℝ := 1 / ((n : ℝ) - 1)
  let q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let num : ℝ := ∏ j ∈ Finset.Icc 1 n,
    Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)
  let den : ℝ := Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2)
  (num / den) ^ (((n : ℝ) - 1) / (n : ℝ))

private lemma kappaInf_eq_kappaFactor (n : ℕ) :
    kappaInf n = kappaFactor n ((n + 4 : ℕ) : ℝ) := rfl

private lemma kappaFactor_pos {n : ℕ} (hn : 3 ≤ n) {A : ℝ} (hA : (n : ℝ) < A) :
    0 < kappaFactor n A := by
  unfold kappaFactor
  dsimp only
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < 1 / ((n : ℝ) - 1) := by
    apply div_pos one_pos
    linarith
  have hq : 0 < (n : ℝ) / ((n : ℝ) - 1) := by
    apply div_pos <;> linarith
  have hnum : 0 < ∏ j ∈ Finset.Icc 1 n,
      Real.Gamma ((A + 1 - (j : ℝ) + 1 / ((n : ℝ) - 1)) / 2) /
        Real.Gamma ((A + 1 - (j : ℝ)) / 2) := by
    apply Finset.prod_pos
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hj).2
    have h1 : 0 < (A + 1 - (j : ℝ)) / 2 := by linarith
    have h2 : 0 < (A + 1 - (j : ℝ) + 1 / ((n : ℝ) - 1)) / 2 := by linarith
    exact div_pos (Real.Gamma_pos_of_pos h2) (Real.Gamma_pos_of_pos h1)
  have hden : 0 < Real.Gamma ((A + (n : ℝ) / ((n : ℝ) - 1)) / 2) / Real.Gamma (A / 2) := by
    have h1 : 0 < A / 2 := by linarith
    have h2 : 0 < (A + (n : ℝ) / ((n : ℝ) - 1)) / 2 := by linarith
    exact div_pos (Real.Gamma_pos_of_pos h2) (Real.Gamma_pos_of_pos h1)
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

private lemma kappa_eq_div_kappaFactor (n m : ℕ) (hn : 3 ≤ n) (hm : 5 ≤ m) :
    kappa n m = kappaInf n / kappaFactor n ((n + m : ℕ) : ℝ) := by
  unfold kappa kappaInf kappaFactor
  dsimp only
  set D : ℝ := ((n + m : ℕ) : ℝ)
  set k : ℝ := ((n + 4 : ℕ) : ℝ)
  set p : ℝ := 1 / ((n : ℝ) - 1)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_gt : (n : ℝ) < k := by
    dsimp [k]
    push_cast
    linarith
  have hD_gt : (n : ℝ) < D := by
    dsimp [D]
    push_cast
    linarith
  have hp : 0 < p := by
    dsimp [p]
    apply div_pos one_pos
    linarith
  have hq : 0 < q := by
    dsimp [q]
    apply div_pos <;> linarith
  have hnum_k_pos : 0 < ∏ j ∈ Finset.Icc 1 n,
      Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((k + 1 - (j : ℝ)) / 2) := by
    apply Finset.prod_pos
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hnum_D_pos : 0 < ∏ j ∈ Finset.Icc 1 n,
      Real.Gamma ((D + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((D + 1 - (j : ℝ)) / 2) := by
    apply Finset.prod_pos
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hden_k_pos : 0 < Real.Gamma ((k + q) / 2) / Real.Gamma (k / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hden_D_pos : 0 < Real.Gamma ((D + q) / 2) / Real.Gamma (D / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hbase_k : 0 ≤ (∏ j ∈ Finset.Icc 1 n,
      Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((k + 1 - (j : ℝ)) / 2)) /
      (Real.Gamma ((k + q) / 2) / Real.Gamma (k / 2)) :=
    (div_pos hnum_k_pos hden_k_pos).le
  have hbase_D : 0 ≤ (∏ j ∈ Finset.Icc 1 n,
      Real.Gamma ((D + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((D + 1 - (j : ℝ)) / 2)) /
      (Real.Gamma ((D + q) / 2) / Real.Gamma (D / 2)) :=
    (div_pos hnum_D_pos hden_D_pos).le
  rw [← Real.div_rpow hbase_k hbase_D]
  congr 1
  have hprod_eq : (∏ j ∈ Finset.Icc 1 n,
      (Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) * Real.Gamma ((D + 1 - (j : ℝ)) / 2)) /
      (Real.Gamma ((k + 1 - (j : ℝ)) / 2) * Real.Gamma ((D + 1 - (j : ℝ) + p) / 2))) =
      (∏ j ∈ Finset.Icc 1 n,
        Real.Gamma ((k + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((k + 1 - (j : ℝ)) / 2)) /
      (∏ j ∈ Finset.Icc 1 n,
        Real.Gamma ((D + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((D + 1 - (j : ℝ)) / 2)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp
  rw [hprod_eq]
  field_simp

private lemma kappaFactor_lt_one {n : ℕ} (hn : 3 ≤ n) {A : ℝ} (hA : (n : ℝ) < A) :
    kappaFactor n A < 1 := by
  unfold kappaFactor
  dsimp only
  set p : ℝ := 1 / ((n : ℝ) - 1)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < p := by
    dsimp [p]
    apply div_pos one_pos
    linarith
  have hq : 0 < q := by
    dsimp [q]
    apply div_pos <;> linarith
  have hexp_pos : 0 < ((n : ℝ) - 1) / (n : ℝ) := by
    apply div_pos <;> linarith
  set f : ℕ → ℝ := fun j =>
    Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)
  have hf_pos : ∀ j ∈ Finset.Icc 1 n, 0 < f j := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    dsimp [f]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hf_le : ∀ j ∈ Finset.Icc 1 n, f j ≤ Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    dsimp [f]
    have harg1 : (A + 1 - (j : ℝ) + p) / 2 = (A + 1 - (j : ℝ)) / 2 + p / 2 := by ring
    have harg2 : (A + p) / 2 = A / 2 + p / 2 := by ring
    rw [harg1, harg2]
    exact gamma_ratio_mono (by linarith) (by linarith) (by positivity)
  have hf3_lt : f 3 < Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2) := by
    dsimp [f]
    have hA2 : 0 < (A - 2) / 2 := by linarith
    have hA2p : 0 < (A - 2 + p) / 2 := by linarith
    have hg1 : Real.Gamma ((A + p) / 2) = ((A - 2 + p) / 2) * Real.Gamma ((A - 2 + p) / 2) := by
      have harg : (A + p) / 2 = (A - 2 + p) / 2 + 1 := by ring
      rw [harg, Real.Gamma_add_one hA2p.ne']
    have hg2 : Real.Gamma (A / 2) = ((A - 2) / 2) * Real.Gamma ((A - 2) / 2) := by
      have harg : A / 2 = (A - 2) / 2 + 1 := by ring
      rw [harg, Real.Gamma_add_one hA2.ne']
    have h3_arg1 : (A + 1 - (3 : ℝ) + p) / 2 = (A - 2 + p) / 2 := by ring
    have h3_arg2 : (A + 1 - (3 : ℝ)) / 2 = (A - 2) / 2 := by ring
    push_cast
    rw [h3_arg1, h3_arg2, hg1, hg2]
    have hratio_pos : 0 < Real.Gamma ((A - 2 + p) / 2) / Real.Gamma ((A - 2) / 2) :=
      div_pos (Real.Gamma_pos_of_pos hA2p) (Real.Gamma_pos_of_pos hA2)
    have hrewrite :
        ((A - 2 + p) / 2) * Real.Gamma ((A - 2 + p) / 2) /
          (((A - 2) / 2) * Real.Gamma ((A - 2) / 2)) =
        (((A - 2 + p) / 2) / ((A - 2) / 2)) *
          (Real.Gamma ((A - 2 + p) / 2) / Real.Gamma ((A - 2) / 2)) := by
      field_simp
    rw [hrewrite]
    have hgt1 : 1 < ((A - 2 + p) / 2) / ((A - 2) / 2) := by
      rw [one_lt_div hA2]
      linarith
    nlinarith
  have h3_mem : 3 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by norm_num, hn⟩
  have hprod_lt : ∏ j ∈ Finset.Icc 1 n, f j <
      ∏ _j ∈ Finset.Icc 1 n, (Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2)) := by
    have hlog_lt : ∑ j ∈ Finset.Icc 1 n, Real.log (f j) <
        ∑ _j ∈ Finset.Icc 1 n, Real.log (Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2)) := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact Real.log_le_log (hf_pos j hj) (hf_le j hj)
      · exact ⟨3, h3_mem, Real.log_lt_log (hf_pos 3 h3_mem) hf3_lt⟩
    have hnum_pos' : 0 < ∏ j ∈ Finset.Icc 1 n, f j := Finset.prod_pos hf_pos
    have hconst_pos : 0 < Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2) :=
      lt_trans (hf_pos 3 h3_mem) hf3_lt
    have hden_pos' : 0 < ∏ _j ∈ Finset.Icc 1 n, (Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2)) :=
      Finset.prod_pos (fun _ _ => hconst_pos)
    rw [← Real.log_prod (fun j hj => (hf_pos j hj).ne'),
      ← Real.log_prod (fun _ _ => hconst_pos.ne')] at hlog_lt
    exact (Real.log_lt_log_iff hnum_pos' hden_pos').mp hlog_lt
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [Finset.prod_const, hcard] at hprod_lt
  have hpow_le : (Real.Gamma ((A + p) / 2) / Real.Gamma (A / 2)) ^ n ≤
      Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2) := by
    have harg1 : (A + p) / 2 = A / 2 + p / 2 := by ring
    have harg2 : (A + q) / 2 = A / 2 + (n : ℝ) * (p / 2) := by
      dsimp [p, q]
      field_simp
    rw [harg1, harg2]
    exact gamma_ratio_pow_le (by linarith) (by positivity) n (by omega)
  have hnum_lt_den : ∏ j ∈ Finset.Icc 1 n, f j < Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2) :=
    lt_of_lt_of_le hprod_lt hpow_le
  have hden_pos : 0 < Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hnum_pos : 0 < ∏ j ∈ Finset.Icc 1 n, f j := Finset.prod_pos hf_pos
  have hdiv_lt : (∏ j ∈ Finset.Icc 1 n, f j) /
      (Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2)) < 1 :=
    (div_lt_one hden_pos).mpr hnum_lt_den
  have hdiv_pos : 0 < (∏ j ∈ Finset.Icc 1 n, f j) /
      (Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2)) :=
    div_pos hnum_pos hden_pos
  exact Real.rpow_lt_one hdiv_pos.le hdiv_lt hexp_pos

private lemma kappaInf_lt_kappa (n m : ℕ) (hn : 3 ≤ n) (hm : 5 ≤ m) :
    kappaInf n < kappa n m := by
  have hk_gt : (n : ℝ) < ((n + 4 : ℕ) : ℝ) := by push_cast; linarith
  have hD_gt : (n : ℝ) < ((n + m : ℕ) : ℝ) := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  have hkinf_pos : 0 < kappaInf n := by
    rw [kappaInf_eq_kappaFactor]
    exact kappaFactor_pos hn hk_gt
  have hfac_pos : 0 < kappaFactor n ((n + m : ℕ) : ℝ) := kappaFactor_pos hn hD_gt
  have hfac_lt : kappaFactor n ((n + m : ℕ) : ℝ) < 1 := kappaFactor_lt_one hn hD_gt
  rw [kappa_eq_div_kappaFactor n m hn hm]
  exact (lt_div_iff₀ hfac_pos).mpr (by nlinarith)

/-! ### Numerical bounds for `e^{-1/2}`, `κ_{3,∞}^3`, and `κ_{3,5}^3` -/

private lemma exp_neg_half_bounds :
    (0.60653 : ℝ) < Real.exp (-(1 / 2 : ℝ)) ∧
    Real.exp (-(1 / 2 : ℝ)) < (0.60654 : ℝ) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    ring_nf
  have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have h1 : (0.60653 : ℝ) ^ 2 < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) he_pos]
      calc Real.exp 1 < 2.7182818286 := he_lt
        _ < ((0.60653 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [← hsq] at h1
    nlinarith
  · have h2 : (Real.exp 1)⁻¹ < (0.60654 : ℝ) ^ 2 := by
      rw [inv_lt_comm₀ he_pos (by positivity)]
      calc ((0.60654 : ℝ) ^ 2)⁻¹ < 2.7182818283 := by norm_num
        _ < Real.exp 1 := he_gt
    rw [← hsq] at h2
    nlinarith

private lemma gamma_shift_prod (z : ℝ) (hz : 0 < z) (N : ℕ) :
    Real.Gamma (z + (N : ℝ)) = (∏ i ∈ Finset.range N, (z + (i : ℝ))) * Real.Gamma z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), ih]
    ring

private lemma watson_refined_step {z : ℝ} (hz : 1 / 2 ≤ z) :
    (Real.Gamma (z + 1 + 1 / 2) / Real.Gamma (z + 1)) ^ 2 / ((z + 1 - 1 / 4) + 1 / (32 * (z + 1))) ≤
      (Real.Gamma (z + 1 / 2) / Real.Gamma z) ^ 2 / ((z - 1 / 4) + 1 / (32 * z)) := by
  have hz_pos : 0 < z := by linarith
  have hzh_pos : 0 < z + 1 / 2 := by linarith
  have hg1 : Real.Gamma (z + 1 + 1 / 2) = (z + 1 / 2) * Real.Gamma (z + 1 / 2) := by
    have : z + 1 + 1 / 2 = z + 1 / 2 + 1 := by ring
    rw [this, Real.Gamma_add_one hzh_pos.ne']
  have hg2 : Real.Gamma (z + 1) = z * Real.Gamma z := Real.Gamma_add_one hz_pos.ne'
  rw [hg1, hg2]
  have hgz : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz_pos
  have hgzh : 0 < Real.Gamma (z + 1 / 2) := Real.Gamma_pos_of_pos hzh_pos
  set d0 : ℝ := (z - 1 / 4) + 1 / (32 * z)
  set d1 : ℝ := (z + 1 - 1 / 4) + 1 / (32 * (z + 1))
  have hd0_pos : 0 < d0 := by
    dsimp [d0]
    have : 0 < z - 1 / 4 := by linarith
    positivity
  have hd1_pos : 0 < d1 := by
    dsimp [d1]
    have : 0 < z + 1 - 1 / 4 := by linarith
    positivity
  set R : ℝ := (Real.Gamma (z + 1 / 2) / Real.Gamma z) ^ 2
  have hR_pos : 0 < R := pow_pos (div_pos hgzh hgz) 2
  have hmul_sq : ((z + 1 / 2) * Real.Gamma (z + 1 / 2) / (z * Real.Gamma z)) ^ 2 =
      ((z + 1 / 2) ^ 2 / z ^ 2) * R := by
    dsimp [R]
    rw [mul_div_mul_comm, mul_pow, div_pow]
  rw [hmul_sq]
  have hfactor : (((z + 1 / 2) ^ 2 / z ^ 2) * R) / d1 =
      (((z + 1 / 2) ^ 2 * d0) / (z ^ 2 * d1)) * (R / d0) := by
    have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_pos.ne'
    have hd0_ne : d0 ≠ 0 := hd0_pos.ne'
    have hd1_ne : d1 ≠ 0 := hd1_pos.ne'
    rw [div_mul_eq_mul_div, div_div, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hz2_ne hd1_ne) (mul_ne_zero (mul_ne_zero hz2_ne hd1_ne) hd0_ne)]
    ring
  rw [hfactor]
  have hQ_pos : 0 < R / d0 := div_pos hR_pos hd0_pos
  have hfrac_le : ((z + 1 / 2) ^ 2 * d0) / (z ^ 2 * d1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hz1_pos : 0 < z + 1 := by linarith
    have hdiff_pos : 0 ≤ (32 * z * (z + 1)) * (z ^ 2 * d1 - (z + 1 / 2) ^ 2 * d0) := by
      have hid : (32 * z * (z + 1)) * (z ^ 2 * d1 - (z + 1 / 2) ^ 2 * d0) =
          (3 / 4) * z - 1 / 4 := by
        dsimp [d0, d1]
        have hz_ne : z ≠ 0 := hz_pos.ne'
        have hz1_ne : z + 1 ≠ 0 := hz1_pos.ne'
        field_simp
        ring
      rw [hid]
      linarith
    have hscale_pos : 0 < 32 * z * (z + 1) := by positivity
    nlinarith
  nlinarith

private lemma watson_refined_iter (y : ℝ) (hy : 1 / 2 ≤ y) (m : ℕ) :
    (Real.Gamma (y + (m : ℝ) + 1 / 2) / Real.Gamma (y + (m : ℝ))) ^ 2 /
        ((y + (m : ℝ) - 1 / 4) + 1 / (32 * (y + (m : ℝ)))) ≤
      (Real.Gamma (y + 1 / 2) / Real.Gamma y) ^ 2 / ((y - 1 / 4) + 1 / (32 * y)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_gt : 1 / 2 ≤ y + (m : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hstep := watson_refined_step hm_gt
    have hcast : y + ((m + 1 : ℕ) : ℝ) = y + (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact le_trans hstep ih

private lemma gamma_ratio_34_14_sq_ge :
    (1142365 / 10000000 : ℝ) ≤
      (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
  have hiter := watson_refined_iter (81 / 4 : ℝ) (by norm_num) 100000000
  have harg1 : (81 / 4 : ℝ) + ((100000000 : ℕ) : ℝ) + 1 / 2 = 400000083 / 4 := by norm_num
  have harg2 : (81 / 4 : ℝ) + ((100000000 : ℕ) : ℝ) = 400000081 / 4 := by norm_num
  have harg3 : (400000081 / 4 : ℝ) - 1 / 4 + 1 / (32 * (400000081 / 4 : ℝ)) =
      100000020 + 1 / 3200000648 := by norm_num
  have harg4 : (81 / 4 : ℝ) + 1 / 2 = 83 / 4 := by norm_num
  have harg5 : (81 / 4 : ℝ) - 1 / 4 + 1 / (32 * (81 / 4 : ℝ)) = 12961 / 648 := by norm_num
  rw [harg1, harg2, harg3, harg4, harg5] at hiter
  have hgautschi : (400000079 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤
      Real.Gamma (400000083 / 4 : ℝ) / Real.Gamma (400000081 / 4 : ℝ) := by
    have h := gamma_ratio_lower (x := (400000081 / 4 : ℝ)) (s := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  rw [← Real.sqrt_eq_rpow] at hgautschi
  have hg_sq : (400000079 / 4 : ℝ) ≤
      (Real.Gamma (400000083 / 4 : ℝ) / Real.Gamma (400000081 / 4 : ℝ)) ^ 2 := by
    have hpos1 : 0 ≤ Real.sqrt (400000079 / 4 : ℝ) := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ Real.Gamma (400000083 / 4 : ℝ) / Real.Gamma (400000081 / 4 : ℝ) :=
      (div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))).le
    have hm := mul_le_mul hgautschi hgautschi hpos1 hpos2
    rw [Real.mul_self_sqrt (by norm_num), ← sq] at hm
    exact hm
  have hG81 : ((400000079 / 4 : ℝ) / (100000020 + 1 / 3200000648 : ℝ)) * (12961 / 648 : ℝ) ≤
      (Real.Gamma (83 / 4 : ℝ) / Real.Gamma (81 / 4 : ℝ)) ^ 2 := by
    have h1 : (400000079 / 4 : ℝ) / (100000020 + 1 / 3200000648 : ℝ) ≤
        (Real.Gamma (83 / 4 : ℝ) / Real.Gamma (81 / 4 : ℝ)) ^ 2 / (12961 / 648 : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hg_sq (by norm_num)) hiter
    linarith
  have h83 : (83 / 4 : ℝ) = (3 / 4 : ℝ) + ((20 : ℕ) : ℝ) := by norm_num
  have h81 : (81 / 4 : ℝ) = (1 / 4 : ℝ) + ((20 : ℕ) : ℝ) := by norm_num
  have hshift34 := gamma_shift_prod (3 / 4) (by norm_num) 20
  have hshift14 := gamma_shift_prod (1 / 4) (by norm_num) 20
  rw [← h83] at hshift34
  rw [← h81] at hshift14
  have hP34_eq : (∏ i ∈ Finset.range 20, ((3 / 4 : ℝ) + (i : ℝ))) =
      ((3 / 4 : ℝ) * (7 / 4) * (11 / 4) * (15 / 4) * (19 / 4) *
        (23 / 4) * (27 / 4) * (31 / 4) * (35 / 4) * (39 / 4) *
        (43 / 4) * (47 / 4) * (51 / 4) * (55 / 4) * (59 / 4) *
        (63 / 4) * (67 / 4) * (71 / 4) * (75 / 4) * (79 / 4)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hP14_eq : (∏ i ∈ Finset.range 20, ((1 / 4 : ℝ) + (i : ℝ))) =
      ((1 / 4 : ℝ) * (5 / 4) * (9 / 4) * (13 / 4) * (17 / 4) *
        (21 / 4) * (25 / 4) * (29 / 4) * (33 / 4) * (37 / 4) *
        (41 / 4) * (45 / 4) * (49 / 4) * (53 / 4) * (57 / 4) *
        (61 / 4) * (65 / 4) * (69 / 4) * (73 / 4) * (77 / 4)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  set p34 : ℝ := (3 / 4 : ℝ) * (7 / 4) * (11 / 4) * (15 / 4) * (19 / 4) *
    (23 / 4) * (27 / 4) * (31 / 4) * (35 / 4) * (39 / 4) *
    (43 / 4) * (47 / 4) * (51 / 4) * (55 / 4) * (59 / 4) *
    (63 / 4) * (67 / 4) * (71 / 4) * (75 / 4) * (79 / 4)
  set p14 : ℝ := (1 / 4 : ℝ) * (5 / 4) * (9 / 4) * (13 / 4) * (17 / 4) *
    (21 / 4) * (25 / 4) * (29 / 4) * (33 / 4) * (37 / 4) *
    (41 / 4) * (45 / 4) * (49 / 4) * (53 / 4) * (57 / 4) *
    (61 / 4) * (65 / 4) * (69 / 4) * (73 / 4) * (77 / 4)
  rw [hP34_eq] at hshift34
  rw [hP14_eq] at hshift14
  have hp34_pos : 0 < p34 := by positivity
  have hp14_pos : 0 < p14 := by positivity
  have hratio20 : Real.Gamma (83 / 4 : ℝ) / Real.Gamma (81 / 4 : ℝ) =
      (p34 / p14) * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) := by
    rw [hshift34, hshift14, mul_div_mul_comm]
  rw [hratio20, mul_pow] at hG81
  have hbound : (p14 / p34) ^ 2 *
      (((400000079 / 4 : ℝ) / (100000020 + 1 / 3200000648 : ℝ)) * (12961 / 648 : ℝ)) ≤
      (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hG81 (pow_pos (div_pos hp14_pos hp34_pos) 2).le
    have hcancel : (p14 / p34) ^ 2 *
        ((p34 / p14) ^ 2 * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2) =
        (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
      have hp34_ne : p34 ≠ 0 := hp34_pos.ne'
      have hp14_ne : p14 ≠ 0 := hp14_pos.ne'
      field_simp
    rwa [hcancel] at hm
  have hval : (1142365 / 10000000 : ℝ) ≤
      (p14 / p34) ^ 2 *
        (((400000079 / 4 : ℝ) / (100000020 + 1 / 3200000648 : ℝ)) * (12961 / 648 : ℝ)) := by
    dsimp only [p14, p34]
    norm_num
  exact le_trans hval hbound

private lemma kappaInf_3_cube_gt : (0.67779 : ℝ) < (kappaInf 3) ^ 3 := by
  unfold kappaInf
  dsimp only
  have hexp : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) := by norm_num
  rw [hexp]
  have hp : (1 : ℝ) / (((3 : ℕ) : ℝ) - 1) = 1 / 2 := by norm_num
  have hq : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  have hk : ((3 + 4 : ℕ) : ℝ) = 7 := by norm_num
  rw [hp, hq, hk]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.prod_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide),
    Finset.prod_singleton]
  push_cast
  have a1 : (7 + 1 - 1 + (1 / 2 : ℝ)) / 2 = 15 / 4 := by norm_num
  have b1 : (7 + 1 - (1 : ℝ)) / 2 = 7 / 2 := by norm_num
  have a2 : (7 + 1 - 2 + (1 / 2 : ℝ)) / 2 = 13 / 4 := by norm_num
  have b2 : (7 + 1 - (2 : ℝ)) / 2 = 3 := by norm_num
  have a3 : (7 + 1 - 3 + (1 / 2 : ℝ)) / 2 = 11 / 4 := by norm_num
  have b3 : (7 + 1 - (3 : ℝ)) / 2 = 5 / 2 := by norm_num
  have c1 : (7 + (3 / 2 : ℝ)) / 2 = 17 / 4 := by norm_num
  rw [a1, b1, a2, b2, a3, b3, c1]
  set base : ℝ :=
    (Real.Gamma (15 / 4 : ℝ) / Real.Gamma (7 / 2 : ℝ) *
      (Real.Gamma (13 / 4 : ℝ) / Real.Gamma (3 : ℝ) *
        (Real.Gamma (11 / 4 : ℝ) / Real.Gamma (5 / 2 : ℝ)))) /
      (Real.Gamma (17 / 4 : ℝ) / Real.Gamma (7 / 2 : ℝ))
  have hbase_pos : 0 < base := by
    dsimp [base]
    positivity
  have hpow3 : (base ^ (2 / 3 : ℝ)) ^ 3 = base ^ 2 := by
    rw [← Real.rpow_natCast (base ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hbase_pos.le]
    norm_num
  rw [hpow3]
  have hg34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13_pos : 0 < Real.Gamma (13 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg72_pos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg17 : Real.Gamma (17 / 4 : ℝ) = (13 / 4) * Real.Gamma (13 / 4 : ℝ) := by
    have : (17 / 4 : ℝ) = 13 / 4 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num)]
  have hg11 : Real.Gamma (11 / 4 : ℝ) = (21 / 16) * Real.Gamma (3 / 4 : ℝ) := by
    have s1 : Real.Gamma (7 / 4 : ℝ) = (3 / 4) * Real.Gamma (3 / 4 : ℝ) := by
      have : (7 / 4 : ℝ) = 3 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * Real.Gamma (7 / 4 : ℝ) := by
      have : (11 / 4 : ℝ) = 7 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s2, s1]
    ring
  have hg15 : Real.Gamma (15 / 4 : ℝ) = (231 / 64) * Real.Gamma (3 / 4 : ℝ) := by
    have : (15 / 4 : ℝ) = 11 / 4 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), hg11]
    ring
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    have s1 : Real.Gamma (2 : ℝ) = 1 * Real.Gamma (1 : ℝ) := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (3 : ℝ) = 2 * Real.Gamma (2 : ℝ) := by
      have : (3 : ℝ) = 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s2, s1, Real.Gamma_one]
    norm_num
  have hg52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt Real.pi := by
    have s1 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.Gamma (1 / 2 : ℝ) := by
      have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (5 / 2 : ℝ) = (3 / 2) * Real.Gamma (3 / 2 : ℝ) := by
      have : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s2, s1, Real.Gamma_one_half_eq]
    ring
  have hbase_eq : base = (1617 / 1664 : ℝ) * (Real.Gamma (3 / 4 : ℝ) ^ 2 / Real.sqrt Real.pi) := by
    dsimp [base]
    rw [hg17, hg15, hg11, hg3, hg52]
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    ring
  have hbase_sq : base ^ 2 =
      (1617 / 1664 : ℝ) ^ 2 * ((Real.Gamma (3 / 4 : ℝ) ^ 2) ^ 2 / Real.pi) := by
    rw [hbase_eq, mul_pow]
    congr 1
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hbase_sq]
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    have h1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [h1, harg, Real.sin_pi_div_four] at h
    rw [h]
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hgsq4 : (Real.Gamma (3 / 4 : ℝ) ^ 2) ^ 2 / Real.pi =
      2 * Real.pi * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
    have hgsq_eq : Real.Gamma (3 / 4 : ℝ) ^ 2 =
        Real.pi * Real.sqrt 2 * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) := by
      rw [← hrefl]
      field_simp
    rw [hgsq_eq]
    have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    calc (Real.pi * Real.sqrt 2 * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ))) ^ 2 / Real.pi
        = Real.pi ^ 2 * Real.sqrt 2 ^ 2 *
            (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 / Real.pi := by ring
      _ = 2 * Real.pi * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
          rw [hsq2]
          field_simp
  rw [hgsq4]
  have hratio_sq_ge := gamma_ratio_34_14_sq_ge
  have hrat_ineq : (0.67779 : ℝ) <
      (1617 / 1664 : ℝ) ^ 2 * (2 * 3.141592 * (1142365 / 10000000 : ℝ)) := by
    norm_num
  have hstep1 : 2 * 3.141592 * (1142365 / 10000000 : ℝ) <
      2 * Real.pi * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
    calc 2 * 3.141592 * (1142365 / 10000000 : ℝ)
        < 2 * Real.pi * (1142365 / 10000000 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) (by norm_num)
      _ ≤ 2 * Real.pi * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hratio_sq_ge (by positivity)
  calc (0.67779 : ℝ)
      < (1617 / 1664 : ℝ) ^ 2 * (2 * 3.141592 * (1142365 / 10000000 : ℝ)) := hrat_ineq
    _ < (1617 / 1664 : ℝ) ^ 2 * (2 * Real.pi * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2) :=
        mul_lt_mul_of_pos_left hstep1 (by norm_num)

private lemma kappa_3_5_cube_gt : (0.94395 : ℝ) < (kappa 3 5) ^ 3 := by
  unfold kappa
  dsimp only
  have hexp : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) := by norm_num
  rw [hexp]
  have hp : (1 : ℝ) / (((3 : ℕ) : ℝ) - 1) = 1 / 2 := by norm_num
  have hq : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  have hk : ((3 + 4 : ℕ) : ℝ) = 7 := by norm_num
  have hD : ((3 + 5 : ℕ) : ℝ) = 8 := by norm_num
  rw [hp, hq, hk, hD]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.prod_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide),
    Finset.prod_singleton]
  push_cast
  norm_num only
  set base : ℝ :=
    (Real.Gamma (15 / 4 : ℝ) * Real.Gamma (4 : ℝ) /
        (Real.Gamma (7 / 2 : ℝ) * Real.Gamma (17 / 4 : ℝ)) *
      (Real.Gamma (13 / 4 : ℝ) * Real.Gamma (7 / 2 : ℝ) /
          (Real.Gamma (3 : ℝ) * Real.Gamma (15 / 4 : ℝ)) *
        (Real.Gamma (11 / 4 : ℝ) * Real.Gamma (3 : ℝ) /
          (Real.Gamma (5 / 2 : ℝ) * Real.Gamma (13 / 4 : ℝ))))) /
      (Real.Gamma (17 / 4 : ℝ) * Real.Gamma (4 : ℝ) /
        (Real.Gamma (7 / 2 : ℝ) * Real.Gamma (19 / 4 : ℝ)))
  have hbase_pos : 0 < base := by
    dsimp [base]
    positivity
  have hpow3 : (base ^ (2 / 3 : ℝ)) ^ 3 = base ^ 2 := by
    rw [← Real.rpow_natCast (base ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hbase_pos.le]
    norm_num
  rw [hpow3]
  -- Notice how cleanly `base` simplifies!
  -- `base = (Γ(11/4) * Γ(19/4) * Γ(7/2)) / (Γ(5/2) * Γ(17/4)^2)`!
  -- And `Γ(7/2) / Γ(5/2) = 5/2`!
  -- `Γ(11/4) = (21/16) * Γ(3/4)`, `Γ(19/4) = (3465/256) * Γ(3/4)`!
  -- `Γ(17/4) = (585/256) * Γ(1/4)`!
  -- Wait: `17/4 = 4 + 1/4` -> `(13/4)*(9/4)*(5/4)*(1/4) * Γ(1/4) = (585/256) * Γ(1/4)`!
  -- So `base` is a pure rational times `(Γ(3/4) / Γ(1/4))^2`!!
  have hg14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg52_pos : 0 < Real.Gamma (5 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg3_pos : 0 < Real.Gamma (3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg4_pos : 0 < Real.Gamma (4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13_pos : 0 < Real.Gamma (13 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg15_pos : 0 < Real.Gamma (15 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg17_pos : 0 < Real.Gamma (17 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg72 : Real.Gamma (7 / 2 : ℝ) = (5 / 2) * Real.Gamma (5 / 2 : ℝ) := by
    have : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num)]
  have hg11 : Real.Gamma (11 / 4 : ℝ) = (21 / 16) * Real.Gamma (3 / 4 : ℝ) := by
    have s1 : Real.Gamma (7 / 4 : ℝ) = (3 / 4) * Real.Gamma (3 / 4 : ℝ) := by
      have : (7 / 4 : ℝ) = 3 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (11 / 4 : ℝ) = (7 / 4) * Real.Gamma (7 / 4 : ℝ) := by
      have : (11 / 4 : ℝ) = 7 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s2, s1]
    ring
  have hg19 : Real.Gamma (19 / 4 : ℝ) = (3465 / 256) * Real.Gamma (3 / 4 : ℝ) := by
    have s1 : Real.Gamma (15 / 4 : ℝ) = (11 / 4) * Real.Gamma (11 / 4 : ℝ) := by
      have : (15 / 4 : ℝ) = 11 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (19 / 4 : ℝ) = (15 / 4) * Real.Gamma (15 / 4 : ℝ) := by
      have : (19 / 4 : ℝ) = 15 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s2, s1, hg11]
    ring
  have hg17 : Real.Gamma (17 / 4 : ℝ) = (585 / 256) * Real.Gamma (1 / 4 : ℝ) := by
    have s1 : Real.Gamma (5 / 4 : ℝ) = (1 / 4) * Real.Gamma (1 / 4 : ℝ) := by
      have : (5 / 4 : ℝ) = 1 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s2 : Real.Gamma (9 / 4 : ℝ) = (5 / 4) * Real.Gamma (5 / 4 : ℝ) := by
      have : (9 / 4 : ℝ) = 5 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s3 : Real.Gamma (13 / 4 : ℝ) = (9 / 4) * Real.Gamma (9 / 4 : ℝ) := by
      have : (13 / 4 : ℝ) = 9 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    have s4 : Real.Gamma (17 / 4 : ℝ) = (13 / 4) * Real.Gamma (13 / 4 : ℝ) := by
      have : (17 / 4 : ℝ) = 13 / 4 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [s4, s3, s2, s1]
    ring
  have hbase_cancel : base =
      (Real.Gamma (11 / 4 : ℝ) * Real.Gamma (19 / 4 : ℝ) * Real.Gamma (7 / 2 : ℝ)) /
        (Real.Gamma (5 / 2 : ℝ) * Real.Gamma (17 / 4 : ℝ) ^ 2) := by
    dsimp [base]
    have hg72_pos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    field_simp
  have hbase_eq : base =
      (4312 / 507 : ℝ) * (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
    have hK : ((21 / 16 : ℝ) * (3465 / 256) * (5 / 2) / (585 / 256) ^ 2) = 4312 / 507 := by
      norm_num
    rw [hbase_cancel, hg72, hg11, hg19, hg17]
    have : (21 / 16 * Real.Gamma (3 / 4) * (3465 / 256 * Real.Gamma (3 / 4)) *
        (5 / 2 * Real.Gamma (5 / 2))) /
        (Real.Gamma (5 / 2) * (585 / 256 * Real.Gamma (1 / 4)) ^ 2) =
        ((21 / 16 : ℝ) * (3465 / 256) * (5 / 2) / (585 / 256) ^ 2) *
          (Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) ^ 2 := by
      field_simp
    rw [this, hK]
  have hratio_sq_ge := gamma_ratio_34_14_sq_ge
  have hbase_ge : (4312 / 507 : ℝ) * (1142365 / 10000000 : ℝ) ≤ base := by
    rw [hbase_eq]
    exact mul_le_mul_of_nonneg_left hratio_sq_ge (by norm_num)
  have hbase_sq_ge :
      ((4312 / 507 : ℝ) * (1142365 / 10000000 : ℝ)) ^ 2 ≤ base ^ 2 := by
    have hlb_nonneg : 0 ≤ (4312 / 507 : ℝ) * (1142365 / 10000000 : ℝ) := by
      norm_num
    nlinarith
  have hrat_gt :
      (0.94395 : ℝ) < ((4312 / 507 : ℝ) * (1142365 / 10000000 : ℝ)) ^ 2 := by
    norm_num
  linarith

/-! ### Elementary telescoping bounds for `∑ log` and `log (kappaFactor n A)` -/

private lemma log_ge_telescope {x : ℝ} (hx : 1 < x) :
    x * Real.log x - (x - 1) * Real.log (x - 1) - 1 ≤ Real.log x := by
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hdiv : 0 < x / (x - 1) := div_pos hx0 hx1
  have hle : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 := Real.log_le_sub_one_of_pos hdiv
  have hsub : x / (x - 1) - 1 = 1 / (x - 1) := by
    field_simp
    ring
  rw [hsub, Real.log_div hx0.ne' hx1.ne'] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hx1.le
  have hrhs : (x - 1) * (1 / (x - 1)) = 1 := by field_simp
  rw [hrhs] at hmul
  linarith

private lemma log_le_telescope {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (x + 1) * Real.log (x + 1) - x * Real.log x - 1 := by
  have hx1 : 0 < x + 1 := by linarith
  have hdiv : 0 < x / (x + 1) := div_pos hx hx1
  have hle : Real.log (x / (x + 1)) ≤ x / (x + 1) - 1 := Real.log_le_sub_one_of_pos hdiv
  have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by
    field_simp
    ring
  rw [hsub, Real.log_div hx.ne' hx1.ne'] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hx1.le
  have hrhs : (x + 1) * -(1 / (x + 1)) = -1 := by field_simp
  rw [hrhs] at hmul
  linarith

private lemma sum_log_shift_ge (c : ℝ) (hc : 1 < c) (n : ℕ) :
    (c + (n : ℝ)) * Real.log (c + (n : ℝ)) - c * Real.log c - (n : ℝ) ≤
      ∑ i ∈ Finset.range n, Real.log (c + 1 + (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hstep := log_ge_telescope (x := c + 1 + (n : ℝ)) (by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
    have h1 : c + 1 + (n : ℝ) - 1 = c + (n : ℝ) := by ring
    have h2 : c + ((n : ℝ) + 1) = c + 1 + (n : ℝ) := by ring
    rw [h1] at hstep
    rw [h2]
    linarith

private lemma sum_log_shift_le (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.log (c + (i : ℝ)) ≤
      (c + (n : ℝ)) * Real.log (c + (n : ℝ)) - c * Real.log c - (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hstep := log_le_telescope (x := c + (n : ℝ)) (by positivity)
    have h1 : c + ((n : ℝ) + 1) = c + (n : ℝ) + 1 := by ring
    rw [h1]
    linarith

private lemma log_kappaFactor_lower {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 3 < c) :
    (1 / (2 * (n : ℝ))) *
      ((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
        (c - 2) * Real.log (c - 2) - (n : ℝ) -
        (n : ℝ) * Real.log (c + (n : ℝ))) <
      Real.log (kappaFactor n (c + (n : ℝ))) := by
  set A : ℝ := c + (n : ℝ)
  set p : ℝ := 1 / ((n : ℝ) - 1)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp [p]; exact div_pos one_pos (by linarith)
  have hp_le1 : p / 2 ≤ 1 := by
    dsimp [p]
    have : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    rw [div_div, div_le_one (by linarith)]
    linarith
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos hn_pos (by linarith)
  have hq_le1 : q / 2 ≤ 1 := by
    dsimp [q]
    rw [div_div, div_le_one (by linarith)]
    linarith
  unfold kappaFactor
  dsimp only
  set num : ℝ := ∏ j ∈ Finset.Icc 1 n,
    Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)
  set den : ℝ := Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2)
  have hfactor_pos : ∀ j ∈ Finset.Icc 1 n,
      0 < Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hA_sub : 0 < A + 1 - (j : ℝ) := by dsimp [A]; linarith
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hnum_pos : 0 < num := Finset.prod_pos hfactor_pos
  have hden_pos : 0 < den := by
    dsimp [den, A]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [Real.log_rpow (div_pos hnum_pos hden_pos), Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_prod (fun j hj => (hfactor_pos j hj).ne')]
  -- Lower bound each numerator term strictly:
  have hterm_gt : ∀ j ∈ Finset.Icc 1 n,
      (p / 2) * Real.log ((A - 1 - (j : ℝ)) / 2) <
        Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hx_gt : 1 < (A + 1 - (j : ℝ)) / 2 + p / 2 := by dsimp [A]; linarith
    have hlow := gamma_ratio_lower hx_gt (by positivity) hp_le1
    have harg1 : (A + 1 - (j : ℝ)) / 2 + p / 2 = (A + 1 - (j : ℝ) + p) / 2 := by ring
    have harg2 : (A + 1 - (j : ℝ) + p) / 2 - 1 = (A - 1 - (j : ℝ) + p) / 2 := by ring
    rw [harg1] at hlow
    rw [harg2] at hlow
    have hbase_pos1 : 0 < (A - 1 - (j : ℝ)) / 2 := by dsimp [A]; linarith
    have hbase_lt : (A - 1 - (j : ℝ)) / 2 < (A - 1 - (j : ℝ) + p) / 2 := by linarith
    have hrpow_lt : ((A - 1 - (j : ℝ)) / 2) ^ (p / 2) <
        ((A - 1 - (j : ℝ) + p) / 2) ^ (p / 2) :=
      Real.rpow_lt_rpow hbase_pos1.le hbase_lt (by positivity)
    have hlt := lt_of_lt_of_le hrpow_lt hlow
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hbase_pos1 _) hlt
    rwa [Real.log_rpow hbase_pos1] at hlog
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsum_gt : ∑ j ∈ Finset.Icc 1 n, (p / 2) * Real.log ((A - 1 - (j : ℝ)) / 2) <
      ∑ j ∈ Finset.Icc 1 n,
        Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact (hterm_gt j hj).le
    · exact ⟨1, h1_mem, hterm_gt 1 h1_mem⟩
  -- Upper bound denominator:
  have hden_le : Real.log den ≤ (q / 2) * Real.log (A / 2) := by
    dsimp [den]
    have hA2 : 0 < A / 2 := by dsimp [A]; linarith
    have hup := gamma_ratio_upper hA2 (by positivity) hq_le1
    have harg : A / 2 + q / 2 = (A + q) / 2 := by ring
    rw [harg] at hup
    have hlog := Real.log_le_log hden_pos hup
    rwa [Real.log_rpow hA2] at hlog
  -- Reindex `j ∈ Icc 1 n` to `i ∈ range n` via `j = n - i`!
  have hreindex : ∑ j ∈ Finset.Icc 1 n, Real.log ((A - 1 - (j : ℝ)) / 2) =
      ∑ i ∈ Finset.range n, (Real.log (c - 1 + (i : ℝ)) - Real.log 2) := by
    symm
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
      have harg : A - 1 - ((n - i : ℕ) : ℝ) = c - 1 + (i : ℝ) := by
        dsimp [A]
        rw [hcast]
        ring
      have hci_pos : 0 < c - 1 + (i : ℝ) := by
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      rw [harg, Real.log_div hci_pos.ne' (by norm_num)]
  rw [← Finset.mul_sum, hreindex] at hsum_gt
  have hsum_split : ∑ i ∈ Finset.range n, (Real.log (c - 1 + (i : ℝ)) - Real.log 2) =
      (∑ i ∈ Finset.range n, Real.log ((c - 2) + 1 + (i : ℝ))) - (n : ℝ) * Real.log 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  rw [hsum_split] at hsum_gt
  have htelesc := sum_log_shift_ge (c - 2) (by linarith) n
  have hA2_log : Real.log (A / 2) = Real.log (c + (n : ℝ)) - Real.log 2 := by
    dsimp [A]
    exact Real.log_div (by linarith) (by norm_num)
  rw [hA2_log] at hden_le
  have hqp : q = (n : ℝ) * p := by
    dsimp [q, p]
    ring
  have hexp_p : (((n : ℝ) - 1) / (n : ℝ)) * (p / 2) = 1 / (2 * (n : ℝ)) := by
    dsimp [p]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hdiff_gt : (p / 2) *
      (((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
        (c - 2) * Real.log (c - 2) - (n : ℝ)) -
        (n : ℝ) * Real.log (c + (n : ℝ))) <
      (∑ j ∈ Finset.Icc 1 n,
        Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2))) -
        Real.log den := by
    have h1 : (p / 2) *
        (((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
          (c - 2) * Real.log (c - 2) - (n : ℝ)) - (n : ℝ) * Real.log 2) ≤
        (p / 2) * ((∑ i ∈ Finset.range n, Real.log ((c - 2) + 1 + (i : ℝ))) - (n : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : Real.log den ≤ (p / 2) * ((n : ℝ) * (Real.log (c + (n : ℝ)) - Real.log 2)) := by
      calc Real.log den ≤ (q / 2) * (Real.log (c + (n : ℝ)) - Real.log 2) := hden_le
        _ = (p / 2) * ((n : ℝ) * (Real.log (c + (n : ℝ)) - Real.log 2)) := by rw [hqp]; ring
    linarith
  have hexp_pos : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) hn_pos
  have hmul_final := mul_lt_mul_of_pos_left hdiff_gt hexp_pos
  calc (1 / (2 * (n : ℝ))) *
        ((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
          (c - 2) * Real.log (c - 2) - (n : ℝ) -
          (n : ℝ) * Real.log (c + (n : ℝ)))
      = (((n : ℝ) - 1) / (n : ℝ)) * ((p / 2) *
          (((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
            (c - 2) * Real.log (c - 2) - (n : ℝ)) -
            (n : ℝ) * Real.log (c + (n : ℝ)))) := by
        rw [← mul_assoc, hexp_p]
    _ < (((n : ℝ) - 1) / (n : ℝ)) *
        ((∑ j ∈ Finset.Icc 1 n,
          Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2))) -
          Real.log den) := hmul_final

private lemma log_kappaFactor_upper {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 3 < c) :
    Real.log (kappaFactor n (c + (n : ℝ))) ≤
      (1 / (2 * (n : ℝ))) *
        ((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
          (c + 1) * Real.log (c + 1) - (n : ℝ) -
          (n : ℝ) * Real.log (c - 2 + (n : ℝ))) := by
  set A : ℝ := c + (n : ℝ)
  set p : ℝ := 1 / ((n : ℝ) - 1)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp [p]; exact div_pos one_pos (by linarith)
  have hp_le1 : p / 2 ≤ 1 := by
    dsimp [p]
    rw [div_div, div_le_one (by linarith)]
    linarith
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos hn_pos (by linarith)
  have hq_le1 : q / 2 ≤ 1 := by
    dsimp [q]
    rw [div_div, div_le_one (by linarith)]
    linarith
  unfold kappaFactor
  dsimp only
  set num : ℝ := ∏ j ∈ Finset.Icc 1 n,
    Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)
  set den : ℝ := Real.Gamma ((A + q) / 2) / Real.Gamma (A / 2)
  have hfactor_pos : ∀ j ∈ Finset.Icc 1 n,
      0 < Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hA_sub : 0 < A + 1 - (j : ℝ) := by dsimp [A]; linarith
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hnum_pos : 0 < num := Finset.prod_pos hfactor_pos
  have hden_pos : 0 < den := by
    dsimp [den, A]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  rw [Real.log_rpow (div_pos hnum_pos hden_pos), Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_prod (fun j hj => (hfactor_pos j hj).ne')]
  have hterm_le : ∀ j ∈ Finset.Icc 1 n,
      Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)) ≤
        (p / 2) * Real.log ((A + 1 - (j : ℝ)) / 2) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hx_pos : 0 < (A + 1 - (j : ℝ)) / 2 := by dsimp [A]; linarith
    have hup := gamma_ratio_upper hx_pos (by positivity) hp_le1
    have harg : (A + 1 - (j : ℝ)) / 2 + p / 2 = (A + 1 - (j : ℝ) + p) / 2 := by ring
    rw [harg] at hup
    have hlog := Real.log_le_log (hfactor_pos j hj) hup
    rwa [Real.log_rpow hx_pos] at hlog
  have hsum_le : ∑ j ∈ Finset.Icc 1 n,
      Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2)) ≤
      ∑ j ∈ Finset.Icc 1 n, (p / 2) * Real.log ((A + 1 - (j : ℝ)) / 2) :=
    Finset.sum_le_sum hterm_le
  have hden_ge : (q / 2) * Real.log ((A - 2) / 2) ≤ Real.log den := by
    dsimp [den]
    have hx_gt : 1 < A / 2 + q / 2 := by dsimp [A]; linarith
    have hlow := gamma_ratio_lower hx_gt (by positivity) hq_le1
    have harg1 : A / 2 + q / 2 = (A + q) / 2 := by ring
    have harg2 : (A + q) / 2 - 1 = (A - 2 + q) / 2 := by ring
    rw [harg1] at hlow
    rw [harg2] at hlow
    have hbase_pos : 0 < (A - 2) / 2 := by dsimp [A]; linarith
    have hrpow_le : ((A - 2) / 2) ^ (q / 2) ≤ ((A - 2 + q) / 2) ^ (q / 2) :=
      Real.rpow_le_rpow hbase_pos.le (by linarith) (by positivity)
    have hle := le_trans hrpow_le hlow
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hbase_pos _) hle
    rwa [Real.log_rpow hbase_pos] at hlog
  have hreindex : ∑ j ∈ Finset.Icc 1 n, Real.log ((A + 1 - (j : ℝ)) / 2) =
      ∑ i ∈ Finset.range n, (Real.log (c + 1 + (i : ℝ)) - Real.log 2) := by
    symm
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
      have harg : A + 1 - ((n - i : ℕ) : ℝ) = c + 1 + (i : ℝ) := by
        dsimp [A]
        rw [hcast]
        ring
      have hci_pos : 0 < c + 1 + (i : ℝ) := by
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      rw [harg, Real.log_div hci_pos.ne' (by norm_num)]
  rw [← Finset.mul_sum, hreindex] at hsum_le
  have hsum_split : ∑ i ∈ Finset.range n, (Real.log (c + 1 + (i : ℝ)) - Real.log 2) =
      (∑ i ∈ Finset.range n, Real.log ((c + 1) + (i : ℝ))) - (n : ℝ) * Real.log 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_split] at hsum_le
  have htelesc := sum_log_shift_le (c + 1) (by linarith) n
  have hAm2_log : Real.log ((A - 2) / 2) = Real.log (c - 2 + (n : ℝ)) - Real.log 2 := by
    have harg : A - 2 = c - 2 + (n : ℝ) := by dsimp [A]; ring
    rw [harg]
    exact Real.log_div (by linarith) (by norm_num)
  rw [hAm2_log] at hden_ge
  have hqp : q = (n : ℝ) * p := by
    dsimp [q, p]
    ring
  have hexp_p : (((n : ℝ) - 1) / (n : ℝ)) * (p / 2) = 1 / (2 * (n : ℝ)) := by
    dsimp [p]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hdiff_le :
      (∑ j ∈ Finset.Icc 1 n,
        Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2))) -
        Real.log den ≤
      (p / 2) *
        (((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
          (c + 1) * Real.log (c + 1) - (n : ℝ)) -
          (n : ℝ) * Real.log (c - 2 + (n : ℝ))) := by
    have h1 : (p / 2) * ((∑ i ∈ Finset.range n, Real.log ((c + 1) + (i : ℝ))) - (n : ℝ) * Real.log 2) ≤
        (p / 2) *
          (((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
            (c + 1) * Real.log (c + 1) - (n : ℝ)) - (n : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (p / 2) * ((n : ℝ) * (Real.log (c - 2 + (n : ℝ)) - Real.log 2)) ≤ Real.log den := by
      calc (p / 2) * ((n : ℝ) * (Real.log (c - 2 + (n : ℝ)) - Real.log 2))
          = (q / 2) * (Real.log (c - 2 + (n : ℝ)) - Real.log 2) := by rw [hqp]; ring
        _ ≤ Real.log den := hden_ge
    linarith
  have hexp_pos : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) hn_pos
  have hmul_final := mul_le_mul_of_nonneg_left hdiff_le hexp_pos.le
  calc (((n : ℝ) - 1) / (n : ℝ)) *
        ((∑ j ∈ Finset.Icc 1 n,
          Real.log (Real.Gamma ((A + 1 - (j : ℝ) + p) / 2) / Real.Gamma ((A + 1 - (j : ℝ)) / 2))) -
          Real.log den)
      ≤ (((n : ℝ) - 1) / (n : ℝ)) * ((p / 2) *
          (((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
            (c + 1) * Real.log (c + 1) - (n : ℝ)) -
            (n : ℝ) * Real.log (c - 2 + (n : ℝ)))) := hmul_final
    _ = (1 / (2 * (n : ℝ))) *
          ((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
            (c + 1) * Real.log (c + 1) - (n : ℝ) -
            (n : ℝ) * Real.log (c - 2 + (n : ℝ))) := by
        rw [← mul_assoc, hexp_p]

/-! ### Lower bound `e^{-1/2} < κ_{n,∞}` and limits as `n → ∞` -/

private lemma exp_neg_half_lt_kappaInf (n : ℕ) (hn : 3 ≤ n) :
    Real.exp (-(1 / 2 : ℝ)) < kappaInf n := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_eq : ((n + 4 : ℕ) : ℝ) = (4 : ℝ) + (n : ℝ) := by push_cast; ring
  have hkinf_pos : 0 < kappaInf n := by
    rw [kappaInf_eq_kappaFactor, hk_eq]
    exact kappaFactor_pos hn (by linarith)
  rw [← Real.log_lt_log_iff (Real.exp_pos _) hkinf_pos, Real.log_exp]
  rw [kappaInf_eq_kappaFactor, hk_eq]
  have hlow := log_kappaFactor_lower hn (c := 4) (by norm_num)
  -- At `c = 4`:
  -- LHS of `hlow` is `(1 / (2 * n)) * ((2 + n) * log (2 + n) - 2 * log 2 - n - n * log (4 + n))`
  -- `= -1/2 + (1 / (2 * n)) * ((n + 2) * log ((n + 2) / (n + 4)) + 2 * log ((n + 4) / 2))`!
  -- Use `log ((n + 2) / (n + 4)) = -log ((n + 4) / (n + 2)) ≥ -((n + 4) / (n + 2) - 1) = -2 / (n + 2)`!
  -- So `(n + 2) * log ((n + 2) / (n + 4)) ≥ -2`!
  -- And for `n ≥ 3`, `(n + 4) / 2 ≥ 7 / 2 = 3.5 > e`, so `log ((n + 4) / 2) > 1`,
  -- hence `2 * log ((n + 4) / 2) > 2`, so the bracket is `> -n`!
  have hn2_pos : 0 < (2 : ℝ) + (n : ℝ) := by linarith
  have hn4_pos : 0 < (4 : ℝ) + (n : ℝ) := by linarith
  have hlog_ratio : -2 ≤ ((2 : ℝ) + (n : ℝ)) * (Real.log ((2 : ℝ) + (n : ℝ)) - Real.log ((4 : ℝ) + (n : ℝ))) := by
    have h1 : Real.log (((4 : ℝ) + (n : ℝ)) / ((2 : ℝ) + (n : ℝ))) ≤
        ((4 : ℝ) + (n : ℝ)) / ((2 : ℝ) + (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn4_pos hn2_pos)
    have hsub : ((4 : ℝ) + (n : ℝ)) / ((2 : ℝ) + (n : ℝ)) - 1 = 2 / ((2 : ℝ) + (n : ℝ)) := by
      field_simp
      ring
    rw [hsub, Real.log_div hn4_pos.ne' hn2_pos.ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hn2_pos.le
    have hrhs : ((2 : ℝ) + (n : ℝ)) * (2 / ((2 : ℝ) + (n : ℝ))) = 2 := by field_simp
    rw [hrhs] at hmul
    linarith
  have hlog_gt_one : 1 < Real.log (((4 : ℝ) + (n : ℝ)) / 2) := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos 1)
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog_div2 : Real.log (((4 : ℝ) + (n : ℝ)) / 2) = Real.log ((4 : ℝ) + (n : ℝ)) - Real.log 2 :=
    Real.log_div hn4_pos.ne' (by norm_num)
  rw [hlog_div2] at hlog_gt_one
  have hbracket : -(n : ℝ) <
      ((4 : ℝ) - 2 + (n : ℝ)) * Real.log ((4 : ℝ) - 2 + (n : ℝ)) -
        ((4 : ℝ) - 2) * Real.log ((4 : ℝ) - 2) - (n : ℝ) -
        (n : ℝ) * Real.log ((4 : ℝ) + (n : ℝ)) := by
    have h42 : (4 : ℝ) - 2 = 2 := by norm_num
    rw [h42]
    linarith
  have hdiv_gt : -(1 / 2 : ℝ) <
      (1 / (2 * (n : ℝ))) *
        (((4 : ℝ) - 2 + (n : ℝ)) * Real.log ((4 : ℝ) - 2 + (n : ℝ)) -
          ((4 : ℝ) - 2) * Real.log ((4 : ℝ) - 2) - (n : ℝ) -
          (n : ℝ) * Real.log ((4 : ℝ) + (n : ℝ))) := by
    have hmul := mul_lt_mul_of_pos_left hbracket (show 0 < 1 / (2 * (n : ℝ)) by positivity)
    have hlhs : (1 / (2 * (n : ℝ))) * (-(n : ℝ)) = -(1 / 2 : ℝ) := by field_simp
    rwa [hlhs] at hmul
  exact lt_trans hdiv_gt hlow

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_sqrt : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    rw [← hsq, Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

private lemma tendsto_log_shift_div_nat (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.log (a + (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => 2 * Real.sqrt (a + 1) / Real.sqrt (n : ℝ))
    atTop (𝓝 0) from ?_)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have han_ge1 : (1 : ℝ) ≤ a + (n : ℝ) := by linarith
    have han_pos : 0 < a + (n : ℝ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log (a + (n : ℝ)) := Real.log_nonneg han_ge1
    rw [Real.norm_of_nonneg (div_nonneg hlog_nonneg hn_pos.le)]
    have hlog_le : Real.log (a + (n : ℝ)) ≤ 2 * Real.sqrt (a + (n : ℝ)) := log_le_two_sqrt han_pos
    have han_le : a + (n : ℝ) ≤ (a + 1) * (n : ℝ) := by nlinarith
    have hsqrt_le : Real.sqrt (a + (n : ℝ)) ≤ Real.sqrt (a + 1) * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt han_le
    calc Real.log (a + (n : ℝ)) / (n : ℝ)
        ≤ (2 * (Real.sqrt (a + 1) * Real.sqrt (n : ℝ))) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          linarith
      _ = 2 * Real.sqrt (a + 1) / Real.sqrt (n : ℝ) := by
          have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            (Real.mul_self_sqrt hn_pos.le).symm
          have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          rw [div_eq_div_iff hn_pos.ne' hsqrt_ne]
          conv_rhs => rw [hsq]
          ring
  · have hsqrt_tendsto : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      by_cases hb : b ≤ 0
      · refine ⟨0, fun n _ => le_trans hb (Real.sqrt_nonneg _)⟩
      · push_neg at hb
        obtain ⟨N, hN⟩ := exists_nat_ge (b ^ 2)
        refine ⟨N, fun n hn => ?_⟩
        have hn_ge : b ^ 2 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hn)
        rw [← Real.sqrt_sq hb.le]
        exact Real.sqrt_le_sqrt hn_ge
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_tendsto)

private lemma tendsto_bracket_div_two_n (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (1 / (2 * (n : ℝ))) *
        ((a + (n : ℝ)) * Real.log (a + (n : ℝ)) - d - (n : ℝ) -
          (n : ℝ) * Real.log (b + (n : ℝ))))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have h1 : Tendsto (fun n : ℕ =>
      ((a + (n : ℝ)) / (2 * (n : ℝ))) * (Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun n : ℕ => (a + 1) * |a - b| / (min a b + (n : ℝ))) atTop (𝓝 0) from ?_)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have han : 0 < a + (n : ℝ) := by linarith
      have hbn : 0 < b + (n : ℝ) := by linarith
      have hmin_pos : 0 < min a b := lt_min ha hb
      have hmin_n : 0 < min a b + (n : ℝ) := by linarith
      have hcoef_le : |(a + (n : ℝ)) / (2 * (n : ℝ))| ≤ a + 1 := by
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
      have hlog_abs : |Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ))| ≤
          |a - b| / (min a b + (n : ℝ)) := by
        rcases le_total a b with hab | hba
        · have hsub_nonpos : Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ)) ≤ 0 :=
            sub_nonpos.mpr (Real.log_le_log han (by linarith))
          rw [abs_of_nonpos hsub_nonpos, neg_sub, ← Real.log_div hbn.ne' han.ne']
          have hle1 : Real.log ((b + (n : ℝ)) / (a + (n : ℝ))) ≤
              (b + (n : ℝ)) / (a + (n : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hbn han)
          have hrew : (b + (n : ℝ)) / (a + (n : ℝ)) - 1 = (b - a) / (a + (n : ℝ)) := by
            field_simp
            ring
          rw [hrew] at hle1
          have habs : b - a = |a - b| := by
            rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
          have hmin_eq : min a b = a := min_eq_left hab
          rw [hmin_eq, ← habs]
          exact hle1
        · have hsub_nonneg : 0 ≤ Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ)) :=
            sub_nonneg.mpr (Real.log_le_log hbn (by linarith))
          rw [abs_of_nonneg hsub_nonneg, ← Real.log_div han.ne' hbn.ne']
          have hle1 : Real.log ((a + (n : ℝ)) / (b + (n : ℝ))) ≤
              (a + (n : ℝ)) / (b + (n : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos han hbn)
          have hrew : (a + (n : ℝ)) / (b + (n : ℝ)) - 1 = (a - b) / (b + (n : ℝ)) := by
            field_simp
            ring
          rw [hrew] at hle1
          have habs : a - b = |a - b| := (abs_of_nonneg (by linarith)).symm
          have hmin_eq : min a b = b := min_eq_right hba
          rw [hmin_eq, ← habs]
          exact hle1
      rw [Real.norm_eq_abs, abs_mul]
      calc |(a + (n : ℝ)) / (2 * (n : ℝ))| * |Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ))|
          ≤ (a + 1) * (|a - b| / (min a b + (n : ℝ))) :=
            mul_le_mul hcoef_le hlog_abs (abs_nonneg _) (by positivity)
        _ = (a + 1) * |a - b| / (min a b + (n : ℝ)) := by ring
    · have hden_atTop : Tendsto (fun n : ℕ => min a b + (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (min a b) tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_atTop)
  have h2 : Tendsto (fun n : ℕ => (a / 2) * (Real.log (b + (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_log_shift_div_nat b hb)
  have h3 : Tendsto (fun n : ℕ => d / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h2n : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2n)
  have hcomb : Tendsto (fun n : ℕ =>
      -(1 / 2 : ℝ) +
        ((a + (n : ℝ)) / (2 * (n : ℝ))) * (Real.log (a + (n : ℝ)) - Real.log (b + (n : ℝ))) +
        (a / 2) * (Real.log (b + (n : ℝ)) / (n : ℝ)) -
        d / (2 * (n : ℝ)))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
    simpa using ((tendsto_const_nhds.add h1).add h2).sub h3
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]
  ring

private lemma tendsto_log_kappaFactor (c : ℝ) (hc : 3 < c) :
    Tendsto (fun n : ℕ => Real.log (kappaFactor n (c + (n : ℝ))))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have hlow_lim : Tendsto (fun n : ℕ =>
      (1 / (2 * (n : ℝ))) *
        ((c - 2 + (n : ℝ)) * Real.log (c - 2 + (n : ℝ)) -
          (c - 2) * Real.log (c - 2) - (n : ℝ) -
          (n : ℝ) * Real.log (c + (n : ℝ))))
      atTop (𝓝 (-(1 / 2 : ℝ))) :=
    tendsto_bracket_div_two_n (c - 2) c ((c - 2) * Real.log (c - 2)) (by linarith) (by linarith)
  have hup_lim : Tendsto (fun n : ℕ =>
      (1 / (2 * (n : ℝ))) *
        ((c + 1 + (n : ℝ)) * Real.log (c + 1 + (n : ℝ)) -
          (c + 1) * Real.log (c + 1) - (n : ℝ) -
          (n : ℝ) * Real.log (c - 2 + (n : ℝ))))
      atTop (𝓝 (-(1 / 2 : ℝ))) :=
    tendsto_bracket_div_two_n (c + 1) (c - 2) ((c + 1) * Real.log (c + 1)) (by linarith) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    exact (log_kappaFactor_lower hn (by linarith)).le
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    exact log_kappaFactor_upper hn hc

private lemma tendsto_kappaFactor (c : ℝ) (hc : 3 < c) :
    Tendsto (fun n : ℕ => kappaFactor n (c + (n : ℝ)))
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
  have hexp := (Real.continuous_exp.tendsto (-(1 / 2 : ℝ))).comp (tendsto_log_kappaFactor c hc)
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  have hpos : 0 < kappaFactor n (c + (n : ℝ)) := kappaFactor_pos hn (by linarith)
  exact Real.exp_log hpos

private lemma tendsto_kappaInf :
    Tendsto kappaInf atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
  have h := tendsto_kappaFactor 4 (by norm_num)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n _
  rw [kappaInf_eq_kappaFactor]
  congr 1
  push_cast
  ring

private lemma tendsto_kappa (m : ℕ) (hm : 5 ≤ m) :
    Tendsto (fun n => kappa n m) atTop (𝓝 1) := by
  have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum := tendsto_kappaInf
  have hden := tendsto_kappaFactor (m : ℝ) (by linarith)
  have hexp_ne : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv : Tendsto (fun n : ℕ => kappaInf n / kappaFactor n ((m : ℝ) + (n : ℝ)))
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)) / Real.exp (-(1 / 2 : ℝ)))) :=
    Filter.Tendsto.div hnum hden hexp_ne
  rw [div_self hexp_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  rw [kappa_eq_div_kappaFactor n m hn hm]
  congr 2
  push_cast
  ring

/-- **Theorem 3.1(a) — Constant inequalities and asymptotics** (`proj_lift.tex:29–35`, `121–138`):
For every `n ≥ 3` and `m ≥ 5`:
1. `κ_{n,m} > κ_{n,∞} > e^{-1/2}`.
2. `lim_{n → ∞} κ_{n,∞} = e^{-1/2}`.
3. For every fixed `m ≥ 5`, `lim_{n → ∞} κ_{n,m} = 1`. -/
theorem thm_3_1_kappa_bounds :
    (∀ n m : ℕ, 3 ≤ n → 5 ≤ m →
      Real.exp (-(1 / 2 : ℝ)) < kappaInf n ∧ kappaInf n < kappa n m) ∧
    Tendsto kappaInf atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) ∧
    (∀ m : ℕ, 5 ≤ m → Tendsto (fun n => kappa n m) atTop (𝓝 1)) := by
  exact ⟨fun n m hn hm => ⟨exp_neg_half_lt_kappaInf n hn, kappaInf_lt_kappa n m hn hm⟩,
    tendsto_kappaInf, tendsto_kappa⟩

/-- **Theorem 3.1(b)–(c) — Certified numerical lower bounds** (`proj_lift.tex:37–54`):
The explicit `n = 3` capacity constant lower bounds `κ_{3,5}³ ≥ 0.94395` and
`κ_{3,∞}³ ≥ 0.67779`, plus the Table 1 numerical enclosures (rounded to 5 decimal places). -/
theorem thm_3_1_numeric_bounds :
    (0.94395 : ℝ) < (kappa 3 5) ^ 3 ∧
    (0.67779 : ℝ) < (kappaInf 3) ^ 3 ∧
    (0.60653 : ℝ) < Real.exp (-(1 / 2 : ℝ)) ∧
    Real.exp (-(1 / 2 : ℝ)) < (0.60654 : ℝ) := by
  exact ⟨kappa_3_5_cube_gt, kappaInf_3_cube_gt, exp_neg_half_bounds.1, exp_neg_half_bounds.2⟩

end MSS251.HaarConstants

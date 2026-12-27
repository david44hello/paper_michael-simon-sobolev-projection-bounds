/-
Copyright (c) 2026–now Dave Goel.
Released under the Apache License, Version 2.0.
-/
module

public import MSS251.Defs.PointwiseFourier

@[expose] public section

/-!
# MSS251.Defs.Thresh74Gauss

Shared Gaussian-integral and algebraic helpers for `MSS251.Proofs.Thresh74`
(`scalar_stability.tex:260–540`, `§7.4–§7.5`).
-/

open scoped RealInnerProductSpace BigOperators MeasureTheory
open MeasureTheory Set

namespace MSS251.Thresh74

noncomputable def F_gauss {n : ℕ} (Q : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, (1 + x * Q i) ^ (-(1 / 2 : ℝ))

noncomputable def I_gauss {n : ℕ} (Q : Fin n → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), F_gauss Q x

noncomputable def h_gauss {n : ℕ} (Q : Fin n → ℝ) : ℝ :=
  ((n : ℝ) / 2 - 1) * I_gauss Q

noncomputable def W_gauss {n : ℕ} (Q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (∫ x in Set.Ioi (0 : ℝ), (x * Q i / (1 + x * Q i)) * F_gauss Q x) / I_gauss Q

noncomputable def y_fn {n : ℕ} (T : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (∑ i : Fin n, T i * (T i - 1) / (1 + lam * (T i - 1))) /
    (∑ i : Fin n, T i / (1 + lam * (T i - 1)))

end MSS251.Thresh74

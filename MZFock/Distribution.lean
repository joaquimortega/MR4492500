/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# The distribution of the points of a Marcinkiewicz–Zygmund family (Lemma 5.1)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- **(14)**, with `(1 - ε) n ≤ π|z|²`: `(1 - ε)ⁿ kₙ(z, z) ≤ (n + 1) (π|z|²)ⁿ / n!`. -/
theorem pow_mul_norm_fockKernelN_self_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ}
    (hz : n * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2) :
    (1 - ε) ^ n * ‖fockKernelN n z z‖ ≤ (n + 1) * ((Real.pi * ‖z‖ ^ 2) ^ n / n.factorial) := by
  sorry

/-- **Lemma 5.1 (i).** The number of points outside the disc `B_{σₙ}`, `πσₙ² = n (1 - ε)`. -/
theorem lemma5_1_i {B : ℝ} {n : ℕ} {Λ : Set ℂ} (h : UpperMZ B n Λ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) :
    ((Λ ∩ {z | n * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (B * (n + 1) / (1 - ε) ^ n) := by
  sorry

/-- **Lemma 5.1 (ii).** The number of points in the discs of radius `ρ` with centre in `B_{σₙ}`,
`πσₙ² = n (1 - ε)`. The disc need not be contained in `B_{σₙ}`. -/
theorem lemma5_1_ii {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B : ℝ) (Λ : Set ℂ), UpperMZ B n Λ → ∀ z ∈ fockDisc (n * (1 - ε)),
      ((Λ ∩ closedBall z ρ).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * B * Real.exp (Real.pi * ρ ^ 2)) := by
  sorry

/-- **Lemma 5.1**, last part: `Λₙ ∩ B_{σₙ}` is a union of at most `L` separated sets with separation
`δ`, where `L` and `δ` do not depend on `n`. -/
theorem lemma5_1_union {ε : ℝ} (hε : 0 < ε) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ Λ : Set ℂ, UpperMZ B n Λ → ∃ P : Fin L → Set ℂ,
      (∀ i, IsSeparatedBy δ (P i)) ∧ ⋃ i, P i = Λ ∩ fockDisc (n * (1 - ε)) := by
  sorry

/-- The number of points in the transition region `n - √n τ ≤ π|z|² ≤ n + √n τ` is at most
`C B √n e^{τ²/2}`. The estimate holds for the points with `n - √n τ ≤ π|z|²`. -/
theorem encard_transition_le :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B : ℝ) (Λ : Set ℂ), UpperMZ B n Λ →
      ((Λ ∩ {z | n - √n * τ ≤ Real.pi * ‖z‖ ^ 2}).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * B * √n * Real.exp (τ ^ 2 / 2)) := by
  sorry

end MZFock

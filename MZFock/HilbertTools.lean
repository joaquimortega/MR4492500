/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Riesz sequences, Bessel sequences and interpolation in a Hilbert space

For a family `v` of vectors of a Hilbert space, the relation between the interpolation problem
`⟪v i, x⟫ = a i` and the inequalities `A ∑ |a i|² ≤ ‖∑ a i • v i‖² ≤ B ∑ |a i|²`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H}

/-- If the interpolation problem can be solved for all data in `ℓ²`, it can be solved with a bound
for the norm (open mapping theorem). -/
theorem exists_interpolation_constant [CompleteSpace H]
    (h : ∀ a : ι → ℂ, Summable (fun i ↦ ‖a i‖ ^ 2) → ∃ x : H, ∀ i, inner ℂ (v i) x = a i) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ι → ℂ, Summable (fun i ↦ ‖a i‖ ^ 2) →
      ∃ x : H, (∀ i, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ M * ∑' i, ‖a i‖ ^ 2 := by
  sorry

/-- Interpolation with the constant `M` gives the lower Riesz inequality with the constant
`M⁻¹`. -/
theorem le_norm_sum_sq_of_interpolation {s : Finset ι} {M : ℝ} (hM : 0 < M) (a : ι → ℂ)
    (h : ∃ x : H, (∀ i ∈ s, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ M * ∑ i ∈ s, ‖a i‖ ^ 2) :
    M⁻¹ * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
  sorry

/-- The lower Riesz inequality for the finite sums gives the solution of the interpolation problem
for all data in `ℓ²`, with a bound for the norm. -/
theorem exists_interpolation_of_le_norm_sum_sq [CompleteSpace H] {A : ℝ} (hA : 0 < A)
    (h : ∀ (s : Finset ι) (a : ι → ℂ),
      A * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2) {a : ι → ℂ}
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) :
    ∃ x : H, (∀ i, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ A⁻¹ * ∑' i, ‖a i‖ ^ 2 := by
  sorry

/-- The upper Riesz inequality is the Bessel inequality. -/
theorem norm_sum_sq_le_iff_sum_inner_sq_le {s : Finset ι} {B : ℝ} (hB : 0 ≤ B) :
    (∀ a : ι → ℂ, ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖a i‖ ^ 2) ↔
      ∀ x : H, ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  sorry

/-- For a number of vectors equal to the dimension, the lower frame inequality implies the lower
Riesz inequality with the same constant. -/
theorem le_norm_sum_sq_of_card_eq_finrank [FiniteDimensional ℂ H] {s : Finset ι} {A : ℝ}
    (hA : 0 < A) (hs : s.card = Module.finrank ℂ H)
    (h : ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2) (a : ι → ℂ) :
    A * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
  sorry

/-- The norm of a linear combination is bounded by the trace of the Gram matrix. -/
theorem norm_sum_smul_sq_le (s : Finset ι) (a : ι → ℂ) (e : ι → H) :
    ‖∑ i ∈ s, a i • e i‖ ^ 2 ≤ (∑ i ∈ s, ‖e i‖ ^ 2) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  sorry

end MZFock

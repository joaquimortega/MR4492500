/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Interpolation
public import MZFock.Distribution

/-!
# The two definitions of uniform interpolating families

The upper Riesz inequality in Definition 6.1 follows from the lower one, with a constant that does
not depend on `n`. In the disc `π|z|² ≤ n + √n` this is a consequence of the separation of the
points; outside of it, the polynomials are compared with functions of the Hardy space of the disc.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- For finitely many points of the unit disc, interpolation in the Hardy space by polynomials, with
the constant `M`, implies the upper sampling inequality with the same constant. -/
theorem sum_one_sub_sq_mul_norm_sq_le {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) {M : ℝ} (hM : 0 < M)
    (h : ∀ a : ℂ → ℂ, ∃ q : ℂ[X], (∀ w ∈ s, q.eval w = a w) ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ ^ 2 ≤
        M * ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖a w‖ ^ 2) (p : ℂ[X]) :
    ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖p.eval w‖ ^ 2 ≤
      M * ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 := by
  sorry

/-- The lower Riesz inequality for the kernels of `𝒫ₙ` implies the upper one, with a constant that
does not depend on `n`. -/
theorem exists_upperRiesz_of_lowerRiesz {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (Λ : Set ℂ), LowerRiesz A (fockKernelN n) Λ →
      UpperRiesz B (fockKernelN n) Λ := by
  sorry

/-- The definition of uniform interpolating families in the introduction is equivalent to
Definition 6.1. -/
theorem isUniformInterpolating_iff_isUniformRiesz {Λ : ℕ → Set ℂ} :
    IsUniformInterpolating Λ ↔ IsUniformRiesz Λ := by
  sorry

end MZFock

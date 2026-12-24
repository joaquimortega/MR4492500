/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Defs

/-!
# Sampling sums

Elementary properties of the sums `∑_{λ ∈ Λ} |f(λ)|² / K(λ, λ)` of the sampling inequalities of
K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*:
monotonicity and subadditivity in the set of points, comparison of kernels and finite sets. All are
termwise estimates of sums in `[0, ∞]`.

Copied from `MZPolynomials/SampleSum.lean` of MR4289270.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

variable {K K' : ℂ → ℂ → ℂ} {Λ Λ' : Set ℂ} {f g : ℂ → ℂ}

/-- `|x + y|² ≤ 2 |x|² + 2 |y|²` for the extended norm. -/
theorem enorm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  refine (pow_left_mono 2 (eNorm_add_le x y)).trans ?_
  simp only [eNorm_eq_nnNorm, ← mul_add]
  exact_mod_cast add_sq_le (a := ‖x‖₊) (b := ‖y‖₊)

/-- Sampling sums are monotone in the set of points. -/
theorem sampleSum_mono (h : Λ ⊆ Λ') : sampleSum K Λ f ≤ sampleSum K Λ' f :=
  tsum_mono_subtype (fun a ↦ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ) h

/-- Sampling sums only depend on the values of the function at the points. -/
theorem sampleSum_congr (h : EqOn f g Λ) : sampleSum K Λ f = sampleSum K Λ g :=
  tsum_congr fun a ↦ by rw [h a.property]

/-- Comparison of the sums for two kernels: a smaller kernel gives a larger sum. -/
theorem sampleSum_le_mul_of_kernel_le {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ Λ, c * ‖K a a‖ ≤ ‖K' a a‖) :
    sampleSum K' Λ f ≤ ENNReal.ofReal c⁻¹ * sampleSum K Λ f := by
  rw [sampleSum, sampleSum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a ↦ ?_
  have hle : ENNReal.ofReal c * ‖K a a‖ₑ ≤ ‖K' a a‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (h a a.property)
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_inv_of_pos hc, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
    ← ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)]
  gcongr

/-- The sum over a union is at most the sum of the sums. -/
theorem sampleSum_union_le : sampleSum K (Λ ∪ Λ') f ≤ sampleSum K Λ f + sampleSum K Λ' f :=
  tsum_union_le (fun a ↦ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ) Λ Λ'

/-- The sum over a finite union is at most the sum of the sums. -/
theorem sampleSum_iUnion_le {ι : Type*} [Fintype ι] (Λs : ι → Set ℂ) :
    sampleSum K (⋃ i, Λs i) f ≤ ∑ i, sampleSum K (Λs i) f :=
  tsum_iUnion_le (fun a ↦ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ) Λs

/-- `|f + g|² ≤ 2 |f|² + 2 |g|²` for sampling sums. -/
theorem sampleSum_add_le :
    sampleSum K Λ (fun z ↦ f z + g z) ≤ 2 * sampleSum K Λ f + 2 * sampleSum K Λ g := by
  simp only [sampleSum]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ENNReal.div_add_div_same]
  gcongr
  exact enorm_add_sq_le (f a) (g a)

/-- If every term of a sampling sum is at least `c`, the sum is at least `c` times the number of
points. -/
theorem mul_encard_le_sampleSum {c : ℝ≥0∞} (h : ∀ a ∈ Λ, c ≤ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ) :
    c * (Λ.encard : ℝ≥0∞) ≤ sampleSum K Λ f := by
  rw [mul_comm, ← ENNReal.tsum_set_const]
  exact tsum_le_tsum fun a ↦ h a a.property

/-- The sampling sum of a finite set, as a sum of real numbers. -/
theorem sampleSum_coe_finset (s : Finset ℂ) (h : ∀ a ∈ s, K a a ≠ 0) :
    sampleSum K (s : Set ℂ) f = ENNReal.ofReal (∑ a ∈ s, ‖f a‖ ^ 2 / ‖K a a‖) := by
  rw [sampleSum, Finset.tsum_subtype' s fun a ↦ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (norm_pos_iff.2 (h a ha)), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm]

end MZFock

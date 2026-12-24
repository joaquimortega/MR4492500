/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.FockHilbert

/-!
# Tail estimates and separation (Section 4)

The inequalities (12) and (13), and the relation between the upper sampling inequality, the number
of points in discs, and finite unions of separated sets.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

variable {f : ℂ → ℂ} {Λ : Set ℂ}

/-- The constant `c_ρ = e^{πρ²} / (πρ²)` in (12). -/
noncomputable def tailConst (ρ : ℝ) : ℝ := Real.exp (Real.pi * ρ ^ 2) / (Real.pi * ρ ^ 2)

/-- `|f(w)|² / k(w, w) = |f(w)|² e^{-π|w|²}`. -/
theorem enorm_sq_div_fockKernel (f : ℂ → ℂ) (w : ℂ) :
    ‖f w‖ₑ ^ 2 / ‖fockKernel w w‖ₑ =
      ‖f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) := by
  sorry

/-- **(12).** `|f(λ)|² e^{-π|λ|²} ≤ c_ρ ∫_{B(λ,ρ)} |f(z)|² e^{-π|z|²} dm(z)`. -/
theorem enorm_sq_mul_exp_le (hf : Differentiable ℂ f) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    ‖f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
      ENNReal.ofReal (tailConst ρ) *
        ∫⁻ z in ball w ρ, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  sorry

/-- The inequality (12) for the derivative at a zero of `f`. -/
theorem enorm_deriv_sq_mul_exp_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ w : ℂ, f w = 0 →
      ‖deriv f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
        C * ∫⁻ z in ball w ρ, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  sorry

/-- The integrals over the disjoint discs of radius `δ/2` centred at the points of a set with
separation `δ` add up to the integral over the union. -/
theorem tsum_lintegral_ball_eq {δ : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ) (F : ℂ → ℝ≥0∞) :
    ∑' w : Λ, ∫⁻ z in ball (w : ℂ) (δ / 2), F z = ∫⁻ z in ⋃ w ∈ Λ, ball w (δ / 2), F z := by
  sorry

/-- **(13)** for one separated set. The discs of radius `δ/2` are disjoint, so the constant is
`c_{δ/2}`; with `c_δ`, as in the paper, the discs in the proof overlap. -/
theorem sampleSum_le_of_isSeparatedBy (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsSeparatedBy δ Λ) {R : ℝ} (hR : ∀ w ∈ Λ, R < ‖w‖) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2)) *
      ∫⁻ z in {z | R - δ / 2 < ‖z‖},
        ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  sorry

/-- **(13)** for a union of `K` separated sets. -/
theorem sampleSum_le_of_iUnion (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ) {K : ℕ}
    {P : Fin K → Set ℂ} (hP : ∀ i, IsSeparatedBy δ (P i)) (hΛ : Λ ⊆ ⋃ i, P i) {R : ℝ}
    (hR : ∀ w ∈ Λ, R < ‖w‖) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2) * K) *
      ∫⁻ z in {z | R - δ / 2 < ‖z‖},
        ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  sorry

/-- The upper sampling inequality for a union of `K` separated sets. -/
theorem sampleSum_le_fockSq_of_iUnion (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ) {K : ℕ}
    {P : Fin K → Set ℂ} (hP : ∀ i, IsSeparatedBy δ (P i)) (hΛ : Λ ⊆ ⋃ i, P i) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2) * K) * fockSq f := by
  sorry

/-- The upper sampling inequality bounds the number of points in the discs. -/
theorem encard_inter_closedBall_le {B : ℝ}
    (h : ∀ f : ℂ → ℂ, MemFock f → sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f)
    (z : ℂ) (r : ℝ) :
    ((Λ ∩ closedBall z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal (B * Real.exp (Real.pi * r ^ 2)) := by
  sorry

/-- A set with at most `N` points in the discs of radius `δ` centred at its points is a union of `N`
sets with separation `δ`. -/
theorem exists_partition_of_encard_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ w ∈ Λ, (Λ ∩ ball w δ).encard ≤ N) :
    ∃ P : Fin N → Set ℂ, (∀ i, IsSeparatedBy δ (P i)) ∧ ⋃ i, P i = Λ := by
  sorry

/-- The upper sampling inequality holds if and only if the set is relatively separated. -/
theorem exists_upper_iff_isRelativelySeparated :
    (∃ B : ℝ, 0 < B ∧ ∀ f : ℂ → ℂ, MemFock f →
      sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f) ↔ IsRelativelySeparated Λ := by
  sorry

/-- A separated set has at most `(2r/δ + 1)²` points in a disc of radius `r`. -/
theorem IsSeparatedBy.encard_inter_closedBall_le {δ : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ)
    (z : ℂ) (r : ℝ) :
    ((Λ ∩ closedBall z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
  sorry

/-- A relatively separated set meets a disc in a finite set. -/
theorem IsRelativelySeparated.finite_inter_closedBall (hΛ : IsRelativelySeparated Λ) (z : ℂ)
    (r : ℝ) : (Λ ∩ closedBall z r).Finite := by
  sorry

end MZFock

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.SampleSum
public import MZFock.IncompleteGamma

/-!
# The norm of the Fock space (Section 2)

The norm in terms of the Taylor coefficients, the mass of a polynomial in a disc, (6), Lemma 2.2,
the density of the polynomials.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The mass of an entire function in the disc `B_ρ`, `π ρ² = x`, in terms of its Taylor
coefficients, see (6). -/
theorem setLIntegral_fockDisc_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z in fockDisc x, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) =
      ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (lowerGamma k x / Real.pi ^ k) := by
  sorry

/-- The norm of an entire function in terms of its Taylor coefficients:
`‖f‖² = ∑ |a_k|² k! / πᵏ`. -/
theorem fockSq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    fockSq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (k.factorial / Real.pi ^ k) := by
  sorry

/-- The norm of a polynomial of degree at most `n`. -/
theorem fockSq_eval {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    fockSq (fun z ↦ p.eval z) = ENNReal.ofReal
      (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k)) := by
  sorry

/-- Polynomials belong to the Fock space. -/
theorem memFock_eval (p : ℂ[X]) : MemFock fun z ↦ p.eval z := by
  sorry

/-- The disc `π|z|² ≤ x` is the closed disc of radius `√(x/π)`. -/
theorem fockDisc_eq_closedBall {x : ℝ} (hx : 0 ≤ x) :
    fockDisc x = closedBall 0 √(x / Real.pi) := by
  sorry

/-- **(6).** `∫_{B_ρ} |z|^{2k} e^{-π|z|²} dm(z) = γ(k + 1, πρ²) / πᵏ`. -/
theorem integral_fockDisc_norm_pow (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z in closedBall (0 : ℂ) ρ, ‖z‖ ^ (2 * k) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      lowerGamma k (Real.pi * ρ ^ 2) / Real.pi ^ k := by
  sorry

/-- The energy of a polynomial on the disc `B_ρ`, `π ρ² = x`. -/
theorem lowerGamma_mul_fockSq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (lowerGamma n x / n.factorial) * fockSq (fun z ↦ p.eval z) ≤
      ∫⁻ z in fockDisc x, ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  sorry

/-- **Lemma 2.2**, (7), with `π ρ² = x`. -/
theorem lemma2_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z in (fockDisc x)ᶜ, ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal (incGamma n x / n.factorial) * fockSq fun z ↦ p.eval z := by
  sorry

/-- `‖f + g‖² ≤ 2 ‖f‖² + 2 ‖g‖²`. -/
theorem fockSq_add_le {f g : ℂ → ℂ} (hf : Continuous f) :
    fockSq (fun z ↦ f z + g z) ≤ 2 * fockSq f + 2 * fockSq g := by
  sorry

/-- The difference of two functions of the Fock space is in the Fock space. -/
theorem MemFock.sub {f g : ℂ → ℂ} (hf : MemFock f) (hg : MemFock g) :
    MemFock fun z ↦ f z - g z := by
  sorry

/-- Polynomials are dense in the Fock space. -/
theorem exists_polynomial_fockSq_sub_lt {f : ℂ → ℂ} (hf : MemFock f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], fockSq (fun z ↦ f z - p.eval z) < ENNReal.ofReal ε := by
  sorry

end MZFock

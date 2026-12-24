/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Defs

/-!
# The incomplete gamma function (Section 3 and the appendix)

Lemma 2.1, Proposition 3.1 and the zero order asymptotics of `Γ(n + 1, n + √n τ) / n!`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### Lemma 2.1 -/

/-- `Γ(n + 1, x) = n! e^{-x} ∑_{k ≤ n} xᵏ / k!`. -/
theorem incGamma_eq (n : ℕ) (x : ℝ) :
    incGamma n x =
      n.factorial * Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial := by
  sorry

/-- The formula for `Γ(n + 1, ζ)` in the complex plane. -/
theorem incGammaC_eq (n : ℕ) (ζ : ℂ) :
    incGammaC n ζ =
      n.factorial * Complex.exp (-ζ) * ∑ k ∈ Finset.range (n + 1), ζ ^ k / k.factorial := by
  sorry

/-- `incGammaC` extends `incGamma`. -/
theorem incGammaC_ofReal (n : ℕ) (x : ℝ) : incGammaC n x = incGamma n x := by
  sorry

/-- **Lemma 2.1.** `kₙ(z, w) = e^{π z w̄} Γ(n + 1, π z w̄) / n!`. -/
theorem lemma2_1 (n : ℕ) (z w : ℂ) :
    fockKernelN n z w =
      Complex.exp (Real.pi * z * conj w) * (incGammaC n (Real.pi * z * conj w) / n.factorial) := by
  sorry

/-- **Lemma 2.1** on the diagonal: `kₙ(z, z) = e^{π|z|²} Γ(n + 1, π|z|²) / n!`. -/
theorem lemma2_1_diag (n : ℕ) (z : ℂ) :
    fockKernelN n z z = (Real.exp (Real.pi * ‖z‖ ^ 2) *
      (incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial) : ℝ) := by
  sorry

/-! ### Elementary properties -/

/-- `γ(n + 1, x) + Γ(n + 1, x) = n!`. -/
theorem lowerGamma_add_incGamma (n : ℕ) (x : ℝ) : lowerGamma n x + incGamma n x = n.factorial := by
  sorry

/-- `Γ(n + 1, x) > 0` for `x ≥ 0`. -/
theorem incGamma_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < incGamma n x := by
  sorry

/-- `Γ(n + 1, x) ≤ n!` for `x ≥ 0`. -/
theorem incGamma_le_factorial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : incGamma n x ≤ n.factorial := by
  sorry

/-- `x ↦ Γ(n + 1, x)` is decreasing on `[0, ∞)`. -/
theorem incGamma_antitoneOn (n : ℕ) : AntitoneOn (incGamma n) (Ici 0) := by
  sorry

/-- `x^{n-N} Γ(N + 1, x) ≤ Γ(n + 1, x)`, used in the proof of Theorem 5.1. -/
theorem pow_mul_incGamma_le {N n : ℕ} (h : N ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (n - N) * incGamma N x ≤ incGamma n x := by
  sorry

/-- `Γ(n + 1, x) → 0` as `x → ∞`. -/
theorem tendsto_incGamma_atTop (n : ℕ) : Tendsto (incGamma n) atTop (𝓝 0) := by
  sorry

/-- Stirling's inequality `n! ≤ e √n (n/e)ⁿ` of the appendix. -/
theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  sorry

/-- `k ↦ Γ(k + 1, x) / k!` is increasing, so that `k ↦ γ(k + 1, x) / k!` is decreasing. -/
theorem incGamma_div_factorial_monotone {x : ℝ} (hx : 0 ≤ x) :
    Monotone fun k : ℕ ↦ incGamma k x / k.factorial := by
  sorry

/-- The derivative of `Γ(n + 1, ζ)` is `-ζⁿ e^{-ζ}`. -/
theorem hasDerivAt_incGammaC (n : ℕ) (ζ : ℂ) :
    HasDerivAt (incGammaC n) (-(ζ ^ n * Complex.exp (-ζ))) ζ := by
  sorry

/-! ### Proposition 3.1 -/

/-- The complementary error function is positive. -/
theorem erfc_pos (y : ℝ) : 0 < erfc y := by
  sorry

/-- The zero order term of the asymptotic expansion (9): `Γ(n + 1, n + √n τ) / n!` tends to
`erfc(τ/√2) / 2`. -/
theorem tendsto_incGamma_div_factorial (τ : ℝ) :
    Tendsto (fun n : ℕ ↦ incGamma n (n + √n * τ) / n.factorial) atTop
      (𝓝 (erfc (τ / √2) / 2)) := by
  sorry

/-- **Proposition 3.1 (i).** -/
theorem proposition3_1_i {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ τ ≥ τ₀,
      incGamma n (n + √n * τ) / n.factorial < ε := by
  sorry

/-- **Proposition 3.1 (ii)**, with the constant `C(τ) = erfc(τ/√2) / 4`. -/
theorem proposition3_1_ii (τ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, erfc (τ / √2) / 4 ≤ incGamma n (n + √n * τ) / n.factorial := by
  sorry

/-- **Proposition 3.1 (iii)**, with a factor `1/2`. The condition `τ ≤ √n` is not in the paper;
see `proposition3_1_iii_printed_false`. -/
theorem proposition3_1_iii {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hn : τ ≤ √n) :
    1 - incGamma n (n - √n * τ) / n.factorial ≤ Real.exp (-(τ ^ 2 / 2)) / 2 := by
  sorry

/-- Proposition 3.1 (iii) is false for some `τ > √n`. -/
theorem proposition3_1_iii_printed_false :
    ∃ (n : ℕ) (τ : ℝ), 0 < τ ∧
      Real.exp (-(τ ^ 2 / 2)) < 1 - incGamma n (n - √n * τ) / n.factorial := by
  sorry

/-- Proposition 3.1 (iii) in terms of `x = n - √n τ`: the convergence in (iv) is exponentially
fast. -/
theorem one_sub_incGamma_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : x ≤ n) :
    1 - incGamma n x / n.factorial ≤ Real.exp (-((n - x) ^ 2 / (2 * n))) := by
  sorry

/-- **Proposition 3.1 (iv).** -/
theorem proposition3_1_iv (R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ incGamma n x / n.factorial) 1 atTop (Icc 0 R) := by
  sorry

/-- **Proposition 3.1 (v).** -/
theorem proposition3_1_v (n : ℕ) : 1 / 2 < incGamma n n / n.factorial := by
  sorry

/-! ### The kernels -/

/-- `k(z, z) = e^{π|z|²}`. -/
theorem fockKernel_self (z : ℂ) : fockKernel z z = (Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) := by
  sorry

/-- The norm of the kernel on the diagonal. -/
theorem norm_fockKernelN_self (n : ℕ) (z : ℂ) : ‖fockKernelN n z z‖ =
    Real.exp (Real.pi * ‖z‖ ^ 2) * (incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial) := by
  sorry

/-- `kₙ(z, z) > 0`. -/
theorem norm_fockKernelN_self_pos (n : ℕ) (z : ℂ) : 0 < ‖fockKernelN n z z‖ := by
  sorry

/-- `kₙ(z, z) ≤ k(z, z)`. -/
theorem norm_fockKernelN_self_le (n : ℕ) (z : ℂ) : ‖fockKernelN n z z‖ ≤ ‖fockKernel z z‖ := by
  sorry

/-- `kₙ(z, z) ≥ k(z, z) / 2` for `π|z|² ≤ n`. -/
theorem half_mul_norm_fockKernel_self_le {n : ℕ} {z : ℂ} (hz : Real.pi * ‖z‖ ^ 2 ≤ n) :
    1 / 2 * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖ := by
  sorry

/-- **Corollary 3.1.** The kernels `kₙ` and `k` are comparable on the diagonal for
`π|z|² ≤ n + √n τ`. -/
theorem corollary3_1 (τ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z : ℂ), Real.pi * ‖z‖ ^ 2 ≤ n + √n * τ →
      c * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖ ∧ ‖fockKernelN n z z‖ ≤ ‖fockKernel z z‖ := by
  sorry

/-- **Lemma 3.1.** The off-diagonal estimate for the kernel. The threshold `n₀` depends on `ε` and
on `τ`. -/
theorem lemma3_1 {ε τ : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z w : ℂ, Real.pi * ‖z‖ ^ 2 < n * (1 - ε) → ‖z - w‖ ≤ τ →
      ‖incGammaC n (Real.pi * z * conj w) / n.factorial -
        incGammaC n (Real.pi * ‖z‖ ^ 2 : ℝ) / n.factorial‖ ≤ Real.exp (-(ε ^ 2 * n / 4)) := by
  sorry

end MZFock

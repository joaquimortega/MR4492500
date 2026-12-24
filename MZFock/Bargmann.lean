/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.FockHilbert

/-!
# The Bargmann transform (Section 7)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The inner products with the time-frequency shifts of the Gaussian are values of the Bargmann
transform: `⟨f, φ_z⟩ = 2^{-1/4} e^{iπxy} e^{-π|z|²/2} B f(z)`. -/
theorem integral_mul_conj_gaussianShift (f : ℝ → ℂ) (z : ℂ) :
    ∫ t, f t * conj (gaussianShift z t) =
      ((2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℝ) *
        Complex.exp (Real.pi * Complex.I * z.re * z.im) * bargmann f z := by
  sorry

/-- The Bargmann transform is an isometry from `L²(ℝ)` to the Fock space. -/
theorem memFock_bargmann {f : ℝ → ℂ} (hf : MemLp f 2) :
    MemFock (bargmann f) ∧ fockSq (bargmann f) = lineSq f := by
  sorry

/-- The Bargmann transform is linear on `L²(ℝ)`. -/
theorem bargmann_add_smul {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (a b : ℂ) :
    bargmann (fun t ↦ a * f t + b * g t) = fun z ↦ a * bargmann f z + b * bargmann g z := by
  sorry

/-- The time-frequency shifts of the Gaussian are in `L²(ℝ)`. -/
theorem memLp_gaussianShift (z : ℂ) : MemLp (gaussianShift z) 2 := by
  sorry

/-- The Bargmann transform of `φ_z` is a multiple of the kernel `k_z`:
`B φ_z(w) = 2^{-1/4} e^{-iπxy} e^{-π|z|²/2} e^{π z̄ w}`. (The paper omits the factor.) -/
theorem bargmann_gaussianShift (z w : ℂ) :
    bargmann (gaussianShift z) w =
      ((2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℝ) *
        Complex.exp (-(Real.pi * Complex.I * z.re * z.im)) * fockKernel w z := by
  sorry

/-- Property (i): the Bargmann transform maps `L²(ℝ)` onto the Fock space. -/
theorem exists_bargmann_eq {F : ℂ → ℂ} (hF : MemFock F) :
    ∃ f : ℝ → ℂ, MemLp f 2 ∧ bargmann f = F := by
  sorry

/-- The Hermite functions are in `L²(ℝ)`. -/
theorem memLp_hermiteFun (k : ℕ) : MemLp (hermiteFun k) 2 := by
  sorry

/-- Property (iii): the Bargmann transform maps the Hermite function `h_k` to `e_k`. -/
theorem bargmann_hermiteFun (k : ℕ) : bargmann (hermiteFun k) = monomialFock k := by
  sorry

/-- The Hermite functions are orthonormal; in particular `‖h_k‖ = 1`. -/
theorem integral_hermiteFun_mul_conj (j k : ℕ) :
    ∫ t, hermiteFun j t * conj (hermiteFun k t) = if j = k then 1 else 0 := by
  sorry

/-- The first Hermite function is the normalized Gaussian: `φ = 2^{-1/4} h_0`. -/
theorem hermiteFun_zero (t : ℝ) :
    hermiteFun 0 t = ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * t ^ 2)) : ℝ) := by
  sorry

end MZFock

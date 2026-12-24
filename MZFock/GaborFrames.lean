/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Bargmann
public import MZFock.SamplingToMZ

/-!
# Gabor frames for the spaces spanned by Hermite functions (Theorems 1.3 and 7.1)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- `Λ` is a sampling set for the Fock space if and only if `{φ_λ : λ ∈ Λ}` is a frame for
`L²(ℝ)`. -/
theorem isFrame_gaussianShift_iff {Λ : Set ℂ} :
    IsFrame gaussianShift Λ ↔ IsSamplingFock Λ := by
  sorry

/-- The Bargmann transform of the functions of `Vₙ` are the polynomials of degree at most `n`. -/
theorem exists_bargmann_eq_eval {n : ℕ} {f : ℝ → ℂ} (hf : f ∈ hermiteSpan n) :
    MemLp f 2 ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧ bargmann f = fun z ↦ p.eval z := by
  sorry

/-- **Theorem 7.1**: if `Λ` is a sampling set for the Fock space and `τ` is large enough, the
functions `φ_λ`, `λ ∈ Λ`, `π|λ|² ≤ n + √n τ`, satisfy the frame inequalities in `Vₙ` with bounds
that do not depend on `n`, for `n ≥ n₀`. -/
theorem theorem7_1 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ hermiteSpan n, FrameBoundsAt A B gaussianShift (Λ ∩ fockDisc (n + √n * τ)) f := by
  sorry

/-- The reflection `z ↦ z̄` preserves the sampling sets. -/
theorem IsSamplingFock.image_conj {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    IsSamplingFock ((fun z ↦ conj z) '' Λ) := by
  sorry

/-- **Theorem 1.3**: the same for the functions `π(λ) h_0` of the introduction, whose time-frequency
shifts have the opposite sign in the exponent. -/
theorem theorem1_3 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ hermiteSpan n,
        FrameBoundsAt A B (timeFreqShift (hermiteFun 0)) (Λ ∩ fockDisc (n + √n * τ)) f := by
  sorry

end MZFock

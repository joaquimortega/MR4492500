/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Interpolation
public import MZFock.WeakLimits

/-!
# Weak limits of uniform interpolating families (Theorem 6.2)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The normalized kernels of `𝒫ₙ` at points `λₙ → λ` converge to the normalized kernel at `λ`, see
(20). -/
theorem tendsto_fockSq_normKernel_sub {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℂ} {w : ℂ}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j ↦ fockSq fun z ↦
      normKernel fockKernel w z - normKernel (fockKernelN (φ j)) (u j) z) atTop (𝓝 0) := by
  sorry

/-- **Theorem 6.2**: a weak limit of a uniform interpolating family, or of one of its subsequences,
is a set of interpolation. It is enough to have the definition of the introduction. -/
theorem theorem6_2 {Λ : ℕ → Set ℂ} (hΛ : IsUniformInterpolating Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : Set ℂ} (hL : WeaklyConverges (Λ ∘ φ) L) : IsInterpolatingFock L := by
  sorry

/-- **Theorem 1.2 (ii)**: every weak limit of a uniform interpolating family is a set of
interpolation. -/
theorem theorem1_2_ii {Λ : ℕ → Set ℂ} (hΛ : IsUniformInterpolating Λ) {L : Set ℂ}
    (hL : WeaklyConverges Λ L) : IsInterpolatingFock L := by
  sorry

end MZFock

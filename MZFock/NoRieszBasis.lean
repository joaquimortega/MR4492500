/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.SamplingToMZ
public import MZFock.MZToSampling
public import MZFock.InterpolationLimits

/-!
# There is no Marcinkiewicz–Zygmund family with `n + 1` points (Proposition 6.1)

The Fock space has no set that is both sampling and interpolating, and the consequence for
Marcinkiewicz–Zygmund families.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The Fock space has no set that is at the same time sampling and interpolating. -/
theorem not_isSamplingFock_and_isInterpolatingFock (Λ : Set ℂ) :
    ¬ (IsSamplingFock Λ ∧ IsInterpolatingFock Λ) := by
  sorry

/-- A set of `n + 1` points with the lower Marcinkiewicz–Zygmund inequality for `𝒫ₙ` satisfies the
lower Riesz inequality with the same constant. -/
theorem lowerRiesz_of_lowerMZ {A : ℝ} {n : ℕ} {Λ : Set ℂ} (h : LowerMZ A n Λ)
    (hn : Λ.encard = (n + 1 : ℕ)) : LowerRiesz A (fockKernelN n) Λ := by
  sorry

/-- A Marcinkiewicz–Zygmund family has at least `n + 2` points for all large `n`. -/
theorem IsMZFamily.eventually_lt_encard {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) :
    ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℕ∞) < (Λ n).encard := by
  sorry

/-- **Proposition 6.1**: there is no Marcinkiewicz–Zygmund family `(Λₙ)` with `#Λₙ = n + 1`. -/
theorem proposition6_1 : ¬ ∃ Λ : ℕ → Set ℂ, IsMZFamily Λ ∧ ∀ n, (Λ n).encard = (n + 1 : ℕ) := by
  sorry

end MZFock

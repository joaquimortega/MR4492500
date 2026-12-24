/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# Sampling implies Marcinkiewicz–Zygmund inequalities (Section 4)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- **Theorem 4.1**, with the constants: if `Λ` is a sampling set with bounds `A`, `B`, the lower
bound for the sets `Λ ∩ B_{ρₙ}`, `πρₙ² = n + √n τ`, is as close to `A` as we want for `τ` large, and
the upper bound is `4 B / erfc(τ/√2)`. -/
theorem theorem4_1_bounds {Λ : Set ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hΛ : SamplingBounds A B Λ) {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Λ ∩ fockDisc (n + √n * τ)).Finite ∧
        LowerMZ ((1 - η) * A) n (Λ ∩ fockDisc (n + √n * τ)) ∧
          UpperMZ (4 / erfc (τ / √2) * B) n (Λ ∩ fockDisc (n + √n * τ)) := by
  sorry

/-- **Theorem 4.1** and **Theorem 1.1 (i)**: if `Λ` is a sampling set for the Fock space, then for
`τ` large enough the sets `Λ ∩ B_{ρₙ}`, `πρₙ² = n + √n τ`, form a Marcinkiewicz–Zygmund family. -/
theorem theorem4_1 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, IsMZFamily fun n ↦ Λ ∩ fockDisc (n + √n * τ) := by
  sorry

/-- The lower Marcinkiewicz–Zygmund inequality for `𝒫ₙ` needs at least `n + 1` points. -/
theorem succ_le_encard_of_lowerMZ {A : ℝ} (hA : 0 < A) {n : ℕ} {Λ : Set ℂ} (h : LowerMZ A n Λ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ Λ.encard := by
  sorry

end MZFock

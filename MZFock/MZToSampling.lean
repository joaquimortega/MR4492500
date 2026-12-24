/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Distribution
public import MZFock.WeakLimits

/-!
# Marcinkiewicz–Zygmund inequalities imply sampling (Theorem 5.1)
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- **Theorem 5.1**: a weak limit of a Marcinkiewicz–Zygmund family, or of one of its subsequences,
is a sampling set for the Fock space. -/
theorem theorem5_1 {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ}
    (hL : WeaklyConverges (Λ ∘ φ) L) : IsSamplingFock L := by
  sorry

/-- **Theorem 1.1 (ii)**: every weak limit of a Marcinkiewicz–Zygmund family is a sampling set. -/
theorem theorem1_1_ii {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) {L : Set ℂ} (hL : WeaklyConverges Λ L) :
    IsSamplingFock L := by
  sorry

end MZFock

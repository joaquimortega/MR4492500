/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.SamplingToMZ
public import MZFock.Interpolation
public import FockHypersurfaces.Interpolation
public import FockHypersurfaces.Sampling
public import FockHypersurfaces.Planar

/-!
# Density conditions and families with nearly optimal cardinality (Corollaries 4.1 and 6.1)

The sufficient density conditions of Lyubarskii, Seip and Seip–Wallstén for sampling and
interpolation in the Fock space, and the corollaries for square lattices.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The upper sampling inequality fails for the whole plane, so that the statement (i) of Section 4
needs that `Λ` is relatively separated. -/
theorem fact_i_printed_false :
    ∃ Λ Λ' : Set ℂ, Λ' ⊆ Λ ∧ (∃ δ : ℝ, 0 < δ ∧ IsSeparatedBy δ Λ') ∧ 1 < lowerBeurling Λ' ∧
      ¬ IsSamplingFock Λ := by
  sorry

/-- A separated set with at least `(1 + c) πr²` points in every disc of one radius `r` is a sampling
set. -/
theorem isSamplingFock_of_le_encard {Λ : Set ℂ} {δ r c : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ)
    (hr : 0 < r) (hc : 0 < c)
    (h : ∀ z, ENNReal.ofReal ((1 + c) * (Real.pi * r ^ 2)) ≤ (Λ ∩ ball z r).encard) :
    IsSamplingFock Λ := by
  sorry

/-- A separated set with at most `(1 - c) πr²` points in every disc of one radius `r` is a set of
interpolation. -/
theorem isInterpolatingFock_of_encard_le {Λ : Set ℂ} {δ r c : ℝ} (hδ : 0 < δ)
    (hΛ : IsSeparatedBy δ Λ) (hr : 0 < r) (hc : 0 < c)
    (h : ∀ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - c) * (Real.pi * r ^ 2))) :
    IsInterpolatingFock Λ := by
  sorry

/-- Statement (i) of Section 4, sufficiency: a relatively separated set that contains a uniformly
separated set `Λ'` with `D⁻(Λ') > 1` is a sampling set. -/
theorem isSamplingFock_of_one_lt_lowerBeurling {Λ Λ' : Set ℂ} (hΛ : IsRelativelySeparated Λ)
    (hsub : Λ' ⊆ Λ) {δ : ℝ} (hδ : 0 < δ) (hsep : IsSeparatedBy δ Λ')
    (hD : 1 < lowerBeurling Λ') : IsSamplingFock Λ := by
  sorry

/-- A uniformly separated set with `D⁺(Λ) < 1` is a set of interpolation. -/
theorem isInterpolatingFock_of_upperBeurling_lt_one {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : IsSeparatedBy δ Λ) (hD : upperBeurling Λ < 1) : IsInterpolatingFock Λ := by
  sorry

/-- For every density `d > 0` there is a separated set (a square lattice) with
`D⁻(Λ) = D⁺(Λ) = d`. -/
theorem exists_isSeparatedBy_beurling_eq {d : ℝ} (hd : 0 < d) :
    ∃ (Λ : Set ℂ) (δ : ℝ), 0 < δ ∧ IsSeparatedBy δ Λ ∧ lowerBeurling Λ = ENNReal.ofReal d ∧
      upperBeurling Λ = ENNReal.ofReal d := by
  sorry

/-- **Corollary 4.1**: for every `ε > 0` there are Marcinkiewicz–Zygmund families with at most
`(1 + ε) (n + 1)` points. -/
theorem corollary4_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℕ → Set ℂ, IsMZFamily Λ ∧
      ∀ n : ℕ, ((Λ n).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε) * (n + 1)) := by
  sorry

/-- **Corollary 6.1**: for every `ε > 0` there are uniform interpolating families with at least
`(1 - ε) (n + 1)` points. -/
theorem corollary6_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℕ → Set ℂ, IsUniformRiesz Λ ∧
      ∀ n : ℕ, ENNReal.ofReal ((1 - ε) * (n + 1)) ≤ ((Λ n).encard : ℝ≥0∞) := by
  sorry

end MZFock

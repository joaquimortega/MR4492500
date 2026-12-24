/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# Weak limits of sequences of sets (Section 5)

The convergence of the sampling sums under weak convergence, (15), and the existence of weak limits.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- Weak convergence in terms of the discs centred at `0`. -/
theorem weaklyConverges_iff {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n ∩ closedBall 0 r, ∃ b ∈ L, dist a b < ε) ∧
        ∀ b ∈ L ∩ closedBall 0 r, ∃ a ∈ Λ n, dist a b < ε := by
  sorry

/-- A weak limit of a sequence is the weak limit of its subsequences. -/
theorem WeaklyConverges.comp {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeaklyConverges (Λ ∘ φ) L := by
  sorry

/-- Every sequence of sets has a weakly convergent subsequence. -/
theorem exists_subseq_weaklyConverges (Λ : ℕ → Set ℂ) :
    ∃ (φ : ℕ → ℕ) (L : Set ℂ), StrictMono φ ∧ WeaklyConverges (Λ ∘ φ) L := by
  sorry

/-- A bound for the number of points of `Λₙ` in an open disc passes to the weak limit. -/
theorem WeaklyConverges.encard_inter_ball_le {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {w : ℂ} {r : ℝ} {C : ℕ}
    (hC : ∃ᶠ n in atTop, (Λ n ∩ ball w r).encard ≤ C) : (L ∩ ball w r).encard ≤ C := by
  sorry

/-- (15), lower inequality: the sum over a part of the limit in an open set is at most the lower
limit of the sums over `Λₙ`. -/
theorem WeaklyConverges.le_liminf {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F U) :
    ∑' a : (L ∩ U : Set ℂ), F a ≤ liminf (fun n ↦ ∑' a : (Λ n ∩ U : Set ℂ), F a) atTop := by
  sorry

/-- (15), upper inequality: if every point of the limit in the compact set `S` attracts at most `K`
points of `Λₙ`, the upper limit of the sums over `Λₙ ∩ S` is at most `K` times the sum over
`L ∩ S`. The limit has to be locally finite. -/
theorem WeaklyConverges.limsup_le {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hL : ∀ r, (L ∩ closedBall 0 r).Finite) {S : Set ℂ} (hS : IsCompact S) {K : ℕ}
    (hK : ∀ b ∈ L ∩ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K)
    {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F S) :
    limsup (fun n ↦ ∑' a : (Λ n ∩ S : Set ℂ), F a) atTop ≤ K * ∑' a : (L ∩ S : Set ℂ), F a := by
  sorry

/-- The terms of the sampling sums are continuous functions of the point. -/
theorem continuous_enorm_sq_div_fockKernel {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ‖f z‖ₑ ^ 2 / ‖fockKernel z z‖ₑ := by
  sorry

/-- (15) for uniformly separated sets, when the limit has no point in the boundary of the disc. -/
theorem WeaklyConverges.tendsto_sampleSum {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsSeparatedBy δ (Λ n)) {c : ℂ} {r : ℝ}
    (hL : L ∩ sphere c r = ∅) {f : ℂ → ℂ} (hf : Continuous f) :
    Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) f) atTop
      (𝓝 (sampleSum fockKernel (L ∩ closedBall c r) f)) := by
  sorry

/-- The convergence (15) as printed is false for uniformly separated sets, for any multiplicities
`m ≥ 1`, if the limit has points in the boundary of the disc. -/
theorem eq15_boundary_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ) (c : ℂ) (r : ℝ), 0 < r ∧ (∀ n, IsSeparatedBy 1 (Λ n)) ∧
      WeaklyConverges Λ L ∧ ∀ m : ℂ → ℕ, (∀ w, 1 ≤ m w) →
        ¬ Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) fun _ ↦ 1) atTop
          (𝓝 (∑' w : (L ∩ closedBall c r : Set ℂ), m w * (1 / ‖fockKernel w w‖ₑ))) := by
  sorry

/-- The convergence (15) as printed is false for unions of two uniformly separated sets, for any
multiplicities, also if the limit has no point in the boundary of the disc: the number of points of
`Λₙ` which converge to a point of the limit can change with `n`. -/
theorem eq15_multiplicity_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ) (c : ℂ) (r : ℝ), 0 < r ∧
      (∀ n, ∃ P : Fin 2 → Set ℂ, (∀ i, IsSeparatedBy 1 (P i)) ∧ ⋃ i, P i = Λ n) ∧
      WeaklyConverges Λ L ∧ L ∩ sphere c r = ∅ ∧ ∀ m : ℂ → ℕ,
        ¬ Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) fun _ ↦ 1) atTop
          (𝓝 (∑' w : (L ∩ closedBall c r : Set ℂ), m w * (1 / ‖fockKernel w w‖ₑ))) := by
  sorry

end MZFock

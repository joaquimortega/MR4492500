/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs

/-!
# Separated nets and partitions of unity

The covering step of `blueprint/M15_Patching.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A finite sum does not depend on the index set, as long as it contains the nonzero terms. -/
theorem sum_eq_sum_of_forall_ne_zero {α β : Type*} [AddCommMonoid β] {f : α → β} {s : Set α}
    {t u : Finset α} (ht : ↑t ⊆ s) (hu : ↑u ⊆ s) (h : ∀ a ∈ s, f a ≠ 0 → a ∈ t ∧ a ∈ u) :
    ∑ a ∈ t, f a = ∑ a ∈ u, f a := by
  classical
  exact Finset.sum_congr_of_eq_on_inter
    (fun a ha hu' ↦ by_contra fun hne ↦ hu' (h a (ht ha) hne).2)
    (fun a ha ht' ↦ by_contra fun hne ↦ ht' (h a (hu ha) hne).1) fun _ _ _ ↦ rfl

/-- A maximal `δ`-separated subset of `W`. -/
theorem exists_separated_net (W : Set (Cn n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ⊆ W, s.Pairwise (fun a b ↦ δ ≤ dist a b) ∧ ∀ w ∈ W, ∃ a ∈ s, dist w a < δ := by
  set S : Set (Set (Cn n)) := {s | s ⊆ W ∧ s.Pairwise fun a b ↦ δ ≤ dist a b}
  obtain ⟨m, hm⟩ : ∃ m, Maximal (· ∈ S) m := by
    refine zorn_subset S fun c hc hchain ↦ ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs ↦ (hc hs).1
    · exact (pairwise_sUnion hchain.directedOn).2 fun s hs ↦ (hc hs).2
  refine ⟨m, hm.prop.1, hm.prop.2, fun w hw ↦ ?_⟩
  by_contra! h
  have hmem : insert w m ∈ S := by
    refine ⟨insert_subset hw hm.prop.1, ?_⟩
    refine pairwise_insert.2 ⟨hm.prop.2, fun b hb _ ↦ ⟨h b hb, ?_⟩⟩
    rw [dist_comm]
    exact h b hb
  have hwm : w ∈ m := hm.le_of_ge hmem (subset_insert _ _) (mem_insert _ _)
  have := h w hwm
  rw [dist_self] at this
  linarith

/-- A `δ`-separated set has a bounded number of points in any ball of radius `R`. -/
theorem exists_card_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ N : ℕ, ∀ s : Set (Cn n), s.Pairwise (fun a b ↦ δ ≤ dist a b) → ∀ z (t : Finset (Cn n)),
      ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ R) → t.card ≤ N := by
  classical
  obtain ⟨c, hc, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : Cn n) R).totallyBounded (δ / 2) (by positivity)
  refine ⟨hc.toFinset.card, fun s hs z t ht hR ↦ ?_⟩
  have key : ∀ a : Cn n, ∃ y, a ∈ t → y ∈ c ∧ dist (a - z) y < δ / 2 := by
    intro a
    by_cases ha : a ∈ t
    · have : a - z ∈ closedBall (0 : Cn n) R := by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact hR a ha
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hcov this)
      exact ⟨y, fun _ ↦ ⟨hy, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose y hy using key
  refine Finset.card_le_card_of_injOn y (fun a ha ↦ hc.mem_toFinset.2 (hy a ha).1)
    fun a ha b hb hab ↦ ?_
  by_contra hne
  have h1 := (hy a ha).2
  have h2 := (hy b hb).2
  rw [hab] at h1
  have h3 := dist_triangle_right (a - z) (b - z) (y b)
  rw [dist_sub_right] at h3
  linarith [hs (ht ha) (ht hb) hne]

/-- A separated set is locally finite. -/
theorem finite_inter_closedBall {s : Set (Cn n)} {δ : ℝ} (hδ : 0 < δ)
    (hs : s.Pairwise (fun a b ↦ δ ≤ dist a b)) (z : Cn n) (R : ℝ) :
    (s ∩ closedBall z R).Finite := by
  obtain ⟨N, hN⟩ := exists_card_le n hδ R
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
  have := hN s hs z t (fun a ha ↦ (ht ha).1) fun a ha ↦ (ht ha).2
  omega

/-- A smooth bounded function `h` with `h t = 1 / t` for `t ≥ 1` and `h = 0` near `0`. -/
private theorem exists_inverse_cutoff :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, h t ∈ Icc (0 : ℝ) 2) ∧ (∀ t, 1 ≤ t → t * h t = 1) ∧
      ∃ C, ∀ t, ‖deriv h t‖ ≤ C := by
  set h : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1) / t with hdef
  have h0 (t : ℝ) (ht : t ≤ 1 / 2) : h t = 0 := by
    simp only [hdef, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith),
      zero_div]
  have h1 (t : ℝ) (ht : 1 ≤ t) : h t = t⁻¹ := by
    simp only [hdef, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith),
      one_div]
  have hsm : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with u hu using h0 u hu.le
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div contDiffAt_id
        (by linarith)
  refine ⟨h, hsm, fun t ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rcases le_or_gt t (1 / 2) with ht | ht
    · simp [h0 t ht]
    · have ht0 : 0 < t := by linarith
      refine ⟨div_nonneg (Real.smoothTransition.nonneg _) ht0.le, ?_⟩
      rw [hdef]
      simp only
      rw [div_le_iff₀ ht0]
      linarith [Real.smoothTransition.le_one (2 * t - 1)]
  · rw [h1 t ht, mul_inv_cancel₀ (by linarith)]
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hsm.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 1, fun t ↦ ?_⟩
    rcases lt_or_ge t (1 / 2) with ht | ht
    · have : h =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds ht] with u hu using h0 u hu.le
      rw [this.deriv_eq, deriv_const, norm_zero]
      positivity
    rcases le_or_gt t 1 with ht' | ht'
    · exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)
    · have : h =ᶠ[𝓝 t] fun u ↦ u⁻¹ := by
        filter_upwards [Ioi_mem_nhds ht'] with u hu using h1 u hu.le
      rw [this.deriv_eq, deriv_inv, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg
        (by linarith : (0 : ℝ) ≤ t)]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ ht'.le)).trans (le_max_right _ _)

/-- A smooth cut-off with a bounded derivative. -/
private theorem exists_bump (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : Cn n → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ‖x‖ ≤ ρ / 4 → β x = 1) ∧ (∀ x, ρ / 2 < ‖x‖ → β x = 0) ∧
      ∃ C, ∀ x, ‖fderiv ℝ β x‖ ≤ C := by
  let β : ContDiffBump (0 : Cn n) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have h0 (x : Cn n) (hx : ρ / 2 < ‖x‖) : x ∉ tsupport β := by
    rw [β.tsupport_eq, mem_closedBall_zero_iff]
    exact not_le.2 hx
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨β, β.contDiff, fun x ↦ ⟨β.nonneg, β.le_one⟩,
    fun x hx ↦ β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx),
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (h0 x hx), C, hC⟩

/-- A partition of unity subordinate to the balls `B(a, ρ/2)` centred on a `ρ/8`-separated set,
equal to `1` at distance `≤ ρ/4` from the set, with uniform bounds. -/
theorem exists_partition (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s : Set (Cn n), s.Pairwise (fun a b ↦ ρ / 8 ≤ dist a b) →
      (∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ ρ) → t.card ≤ N) ∧
      ∃ χ : Cn n → Cn n → ℝ, (∀ a, ContDiff ℝ ∞ (χ a)) ∧
        (∀ a z, ρ / 2 < dist a z → χ a z = 0) ∧ (∀ a z, χ a z ∈ Icc 0 2) ∧
        (∀ a ∈ s, ∀ z, ‖fderiv ℝ (χ a) z‖ ≤ C) ∧
        ∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ ρ / 2 → a ∈ t) →
          (∃ a ∈ s, dist a z ≤ ρ / 4) → ∑ a ∈ t, χ a z = 1 := by
  classical
  obtain ⟨β, hβ, hβI, hβ1, hβ0, Cβ, hCβ⟩ := exists_bump n hρ
  obtain ⟨h, hh, hhI, hh1, Ch, hCh⟩ := exists_inverse_cutoff
  have hρ8 : 0 < ρ / 8 := by positivity
  obtain ⟨N, hN⟩ := exists_card_le n hρ8 ρ
  have hCβ0 : 0 ≤ Cβ := (norm_nonneg _).trans (hCβ 0)
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  refine ⟨N, Ch * (N * Cβ) + 2 * Cβ, by positivity, fun s hs ↦ ⟨hN s hs, ?_⟩⟩
  set A : Cn n → Finset (Cn n) := fun z ↦ (finite_inter_closedBall hρ8 hs z ρ).toFinset with hA
  have hAmem (z a : Cn n) : a ∈ A z ↔ a ∈ s ∧ dist a z ≤ ρ := by simp [hA]
  have hAs (z : Cn n) : ↑(A z) ⊆ s := fun a ha ↦ ((hAmem z a).1 ha).1
  set S : Cn n → ℝ := fun z ↦ ∑ a ∈ A z, β (z - a)
  have hβne (z a : Cn n) (hne : β (z - a) ≠ 0) : dist a z ≤ ρ / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact not_lt.1 fun h ↦ hne (hβ0 _ h)
  have hSeq (z : Cn n) (t : Finset (Cn n)) (ht : ↑t ⊆ s)
      (htm : ∀ a ∈ s, dist a z ≤ ρ / 2 → a ∈ t) : S z = ∑ a ∈ t, β (z - a) :=
    sum_eq_sum_of_forall_ne_zero (hAs z) ht fun a ha hne ↦
      ⟨(hAmem z a).2 ⟨ha, (hβne z a hne).trans (by linarith)⟩, htm a ha (hβne z a hne)⟩
  have hSev (x : Cn n) : S =ᶠ[𝓝 x] fun z ↦ ∑ a ∈ A x, β (z - a) := by
    filter_upwards [ball_mem_nhds x (half_pos hρ)] with z hz
    refine hSeq z _ (hAs x) fun a ha haz ↦ (hAmem x a).2 ⟨ha, ?_⟩
    linarith [dist_triangle a z x, mem_ball.1 hz]
  have hsum (x : Cn n) : ContDiff ℝ ∞ fun z ↦ ∑ a ∈ A x, β (z - a) :=
    ContDiff.sum fun a _ ↦ hβ.comp (contDiff_id.sub contDiff_const)
  have hSsm : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.2 fun x ↦
    (hsum x).contDiffAt.congr_of_eventuallyEq (hSev x)
  have hS' (x : Cn n) : ‖fderiv ℝ S x‖ ≤ N * Cβ := by
    have hd : HasFDerivAt (fun z ↦ ∑ a ∈ A x, β (z - a))
        (∑ a ∈ A x, fderiv ℝ β (x - a)) x :=
      HasFDerivAt.fun_sum fun a _ ↦
        ((hβ.differentiable (by simp) (x - a)).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const a)
    rw [(hSev x).fderiv_eq, hd.fderiv]
    refine (norm_sum_le_of_le _ fun a _ ↦ hCβ (x - a)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact hN s hs x _ (hAs x) fun a ha ↦ ((hAmem x a).1 ha).2
  refine ⟨fun a z ↦ β (z - a) * h (S z), fun a ↦ ?_, fun a z haz ↦ ?_, fun a z ↦ ?_,
    fun a _ z ↦ ?_, fun z t ht htm ⟨a, ha, haz⟩ ↦ ?_⟩
  · exact (hβ.comp (contDiff_id.sub contDiff_const)).mul (hh.comp hSsm)
  · rw [dist_comm, dist_eq_norm] at haz
    simp only [hβ0 _ haz, zero_mul]
  · refine ⟨mul_nonneg (hβI _).1 (hhI _).1, ?_⟩
    exact (mul_le_mul (hβI _).2 (hhI _).2 (hhI _).1 zero_le_one).trans_eq (one_mul 2)
  · have hd1 : HasFDerivAt (fun z ↦ β (z - a)) (fderiv ℝ β (z - a)) z :=
      ((hβ.differentiable (by simp) (z - a)).hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const a)
    have hd2 : HasFDerivAt (fun z ↦ h (S z)) (deriv h (S z) • fderiv ℝ S z) z :=
      (hh.differentiable (by simp) (S z)).hasDerivAt.comp_hasFDerivAt z
        (hSsm.differentiable (by simp) z).hasFDerivAt
    rw [(hd1.fun_mul hd2).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (hβI _).1]
      exact (mul_le_of_le_one_left (by positivity) (hβI _).2).trans
        (mul_le_mul (hCh _) (hS' z) (norm_nonneg _) hCh0)
    · rw [norm_smul, Real.norm_of_nonneg (hhI _).1]
      exact mul_le_mul (hhI _).2 (hCβ _) (norm_nonneg _) zero_le_two
  · have haz2 : dist a z ≤ ρ / 2 := haz.trans (by linarith)
    have hS1 : 1 ≤ S z := by
      rw [hSeq z t ht htm]
      refine le_of_eq_of_le (hβ1 (z - a) ?_).symm
        (Finset.single_le_sum (fun b _ ↦ (hβI (z - b)).1) (htm a ha haz2))
      rwa [← dist_eq_norm, dist_comm]
    rw [← Finset.sum_mul, ← hSeq z t ht htm]
    exact hh1 _ hS1

end FH

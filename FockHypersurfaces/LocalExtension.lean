/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Gauge
public import FockHypersurfaces.Flat

/-!
# Local extension from the hypersurface

See `blueprint/M14_LocalExtension.md` (Proposition 5.1 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The case `n = m + 1` of `exists_local_extension`, in a graph chart at `w`: the extension is
`f ∘ π`, twisted by the gauge `H`, where `π` is the projection onto `W` along the normal lines. -/
private theorem exists_local_extension_chart {m : ℕ} {T : Cn (m + 1) → ℂ}
    {w : Cn (m + 1)} {ρ₀ : ℝ} (G : GraphChart T w ρ₀) (hρ₀ : 0 < ρ₀) (hρ₀' : ρ₀ ≤ 1 / 4)
    {φ : Cn (m + 1) → ℝ} {H : Cn (m + 1) → ℂ} (hH : Differentiable ℂ H) {C₀ : ℝ}
    (hHφ : ∀ z ∈ ball w 1, |φ z - (H z).re| ≤ C₀) {f : Cn (m + 1) → ℂ}
    (hf : IsHolomorphicOn T f) {B : ℝ}
    (hB : ∀ w' ∈ zeroSet T ∩ ball w 1, ‖f w'‖ * Real.exp (-φ w') ≤ B) :
    ∃ F : Cn (m + 1) → ℂ, DifferentiableOn ℂ F (ball w (ρ₀ / 2)) ∧
      (∀ z ∈ zeroSet T ∩ ball w (ρ₀ / 2), F z = f z) ∧
      ∀ z ∈ ball w (ρ₀ / 2), ‖F z‖ * Real.exp (-φ z) ≤ Real.exp (2 * C₀) * B := by
  obtain ⟨x, hx⟩ : ∃ x : Cn (m + 1) → Cn m, x = fun z ↦ (G.A.symm (z - w)).fst := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Cn (m + 1) → ℂ, y = fun z ↦ (G.A.symm (z - w)).snd := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : Cn (m + 1) → Cn (m + 1),
      π = fun z ↦ w + G.A (WithLp.toLp 2 (x z, G.γ (x z))) := ⟨_, rfl⟩
  have hxy (z : Cn (m + 1)) : w + G.A (WithLp.toLp 2 (x z, y z)) = z := by
    have : WithLp.toLp 2 (x z, y z) = G.A.symm (z - w) := by
      simp only [hx, hy]
      rfl
    rw [this, G.A.apply_symm_apply, add_sub_cancel]
  have hsmall (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : ‖x z‖ < ρ₀ / 2 ∧ ‖y z‖ < ρ₀ / 2 := by
    have h : ‖G.A.symm (z - w)‖ < ρ₀ / 2 := by
      rwa [G.A.symm.norm_map, ← dist_eq_norm]
    simp only [hx, hy]
    exact ⟨(WithLp.norm_fst_le _ _).trans_lt h, (WithLp.norm_snd_le _ _).trans_lt h⟩
  have hxball (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : x z ∈ ball (0 : Cn m) ρ₀ :=
    mem_ball_zero_iff.2 ((hsmall z hz).1.trans (by linarith))
  have hγ (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : ‖G.γ (x z)‖ < ρ₀ / 4 := by
    have := G.norm_le _ (hxball z hz)
    have := (hsmall z hz).1
    linarith
  have hπW (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : π z ∈ zeroSet T := by
    rw [hπ]
    exact (G.mem_iff _ (hxball z hz) _ ((hγ z hz).trans (by linarith))).2 rfl
  have hπ1 (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : π z ∈ ball w 1 := by
    have h1 : ‖WithLp.toLp 2 (x z, G.γ (x z))‖ ≤ ‖x z‖ + ‖G.γ (x z)‖ := by
      have h : WithLp.toLp 2 (x z, G.γ (x z)) =
          WithLp.toLp 2 (x z, 0) + WithLp.toLp 2 (0, G.γ (x z)) := by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [h]
      refine (norm_add_le _ _).trans_eq ?_
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
    have h2 : dist (π z) w = ‖WithLp.toLp 2 (x z, G.γ (x z))‖ := by
      rw [dist_eq_norm, hπ]
      simp only [add_sub_cancel_left, G.A.norm_map]
    rw [mem_ball, h2]
    linarith [(hsmall z hz).1, hγ z hz]
  have hxd : Differentiable ℂ x := by
    rw [hx]
    exact ((WithLp.fstL 2 ℂ (Cn m) ℂ).comp
      (G.A.symm.toContinuousLinearEquiv : Cn (m + 1) →L[ℂ] WithLp 2 (Cn m × ℂ))
      ).differentiable.comp (differentiable_id.sub_const w)
  have hπd (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) : DifferentiableAt ℂ π z := by
    have hγd : DifferentiableAt ℂ (fun z ↦ G.γ (x z)) z :=
      (G.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hxball z hz))).comp z (hxd z)
    rw [hπ]
    exact ((coordsCLM G.A).differentiableAt.comp z ((hxd z).prodMk hγd)).const_add w
  have hfπ (z : Cn (m + 1)) (hz : z ∈ ball w (ρ₀ / 2)) :
      DifferentiableAt ℂ (fun z ↦ f (π z)) z :=
    hf.differentiableAt_comp (hπd z hz) (eventually_of_mem (isOpen_ball.mem_nhds hz) hπW)
  refine ⟨fun z ↦ f (π z) * Complex.exp (H z - H (π z)), fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact ((hfπ z hz).mul
      ((hH z).sub ((hH _).comp z (hπd z hz))).cexp).differentiableWithinAt
  · have h : y z = G.γ (x z) :=
      (G.mem_iff _ (hxball z hz.2) _ ((hsmall z hz.2).2.trans (by linarith))).1
        (by rw [hxy]; exact hz.1)
    have hπz : π z = z := by
      simp only [hπ, ← h]
      exact hxy z
    simp [hπz]
  · have hz1 : z ∈ ball w 1 := ball_subset_ball (by linarith) hz
    have h1 := abs_le.1 (hHφ z hz1)
    have h2 := abs_le.1 (hHφ _ (hπ1 z hz))
    have h3 := hB _ ⟨hπW z hz, hπ1 z hz⟩
    have h4 : Real.exp ((H z).re - (H (π z)).re) * Real.exp (-φ z)
        ≤ Real.exp (2 * C₀) * Real.exp (-φ (π z)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [norm_mul, Complex.norm_exp, sub_re, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- **Proposition 5.1**, with supremum norms: a holomorphic function on `W` extends to balls of a
fixed radius `ρ` centred on `W`, with uniform weighted bounds. -/
theorem exists_local_extension (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ε / 16 ∧ 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → ContDiff ℝ ∞ φ →
      (∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) → ∀ f : Cn n → ℂ, IsHolomorphicOn T f →
      ∀ w ∈ zeroSet T, ∀ B : ℝ,
        (∀ w' ∈ zeroSet T ∩ ball w 1, ‖f w'‖ * Real.exp (-φ w') ≤ B) →
        ∃ F : Cn n → ℂ, DifferentiableOn ℂ F (ball w ρ) ∧
          (∀ z ∈ zeroSet T ∩ ball w ρ, F z = f z) ∧
          ∀ z ∈ ball w ρ, ‖F z‖ * Real.exp (-φ z) ≤ C * B := by
  set ρ₀ : ℝ := min (ε / 16) (1 / 4)
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have h1 : ρ₀ ≤ ε / 16 := min_le_left _ _
  have h2 : ρ₀ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨C₀, hC₀⟩ := exists_gauge n M
  refine ⟨ρ₀ / 2, Real.exp (2 * C₀), by positivity, by linarith, by linarith,
    (Real.exp_pos _).le, fun T φ hT hflat hφ hφM f hf w hw B hB ↦ ?_⟩
  obtain _ | m := n
  · exact absurd (Subsingleton.elim _ _) (hT.fderiv_ne_zero w hw)
  obtain ⟨G⟩ := nonempty_graphChart hT hflat hw h1
  obtain ⟨H, hH, hHφ⟩ := hC₀ φ hφ hφM w
  exact exists_local_extension_chart G hρ₀ h2 hH hHφ hf hB

end FH

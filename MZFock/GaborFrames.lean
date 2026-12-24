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

The Bargmann transform turns frame inequalities for the time-frequency shifts of the Gaussian into
sampling inequalities in the Fock space, so Theorem 7.1 follows from Theorem 4.1.

## Implementation notes

* NOTEBOOK: Theorem 7.1 needs `τ` large enough, and Theorems 1.3 and 7.1 hold only for `n ≥ n₀`
  (for `n = 0` and `0 ∉ Λ` the family is empty).
* NOTEBOOK: Theorem 1.3 uses `π(λ) h_0 = 2^{1/4} φ_{λ̄}`, so its points are reflected and its
  bounds are those of Theorem 7.1 for `Λ̄` times `√2`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- `∑ |⟨f, φ_λ⟩|² = 2^{-1/2} ∑ |B f(λ)|² / k(λ, λ)`. -/
private theorem tsum_inner_gaussianShift (Λ : Set ℂ) (f : ℝ → ℂ) :
    ∑' w : Λ, ‖∫ t, f t * conj (gaussianShift w t)‖ₑ ^ 2 =
      ENNReal.ofReal ((√2)⁻¹) * sampleSum fockKernel Λ (bargmann f) := by
  rw [sampleSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  have h : ‖∫ t, f t * conj (gaussianShift w t)‖ =
      (2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖(w : ℂ)‖ ^ 2 / 2)) *
        ‖bargmann f w‖ := by
    have hn : ‖Complex.exp (Real.pi * Complex.I * (w : ℂ).re * (w : ℂ).im)‖ = 1 := by
      rw [show (Real.pi * Complex.I * (w : ℂ).re * (w : ℂ).im : ℂ) =
        (Real.pi * (w : ℂ).re * (w : ℂ).im : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [integral_mul_conj_gaussianShift, norm_mul, norm_mul, hn, mul_one,
      Complex.norm_of_nonneg (by positivity)]
  have hc : ((2 : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = (√2)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have he : Real.exp (-(Real.pi * ‖(w : ℂ)‖ ^ 2 / 2)) ^ 2 =
      Real.exp (-(Real.pi * ‖(w : ℂ)‖ ^ 2)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [enorm_sq_div_fockKernel, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h]
  congr 1
  rw [mul_pow, mul_pow, hc, he]
  ring

/-- The frame inequalities for `f` are the sampling inequalities for `B f`, with the constants
multiplied by `2^{-1/2}`. -/
private theorem frameBoundsAt_gaussianShift_iff {f : ℝ → ℂ} (hf : MemLp f 2) (A B : ℝ)
    (Λ : Set ℂ) :
    FrameBoundsAt ((√2)⁻¹ * A) ((√2)⁻¹ * B) gaussianShift Λ f ↔
      ENNReal.ofReal A * fockSq (bargmann f) ≤ sampleSum fockKernel Λ (bargmann f) ∧
        sampleSum fockKernel Λ (bargmann f) ≤ ENNReal.ofReal B * fockSq (bargmann f) := by
  have h0 : ENNReal.ofReal ((√2)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h2 : (0 : ℝ) ≤ (√2)⁻¹ := by positivity
  rw [FrameBoundsAt, tsum_inner_gaussianShift, (memFock_bargmann hf).2,
    ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h2, mul_assoc, mul_assoc,
    ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top,
    ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top]

/-- `Λ` is a sampling set for the Fock space if and only if `{φ_λ : λ ∈ Λ}` is a frame for
`L²(ℝ)`. -/
theorem isFrame_gaussianShift_iff {Λ : Set ℂ} :
    IsFrame gaussianShift Λ ↔ IsSamplingFock Λ := by
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨√2 * A, √2 * B, mul_pos h2 hA, mul_pos h2 hB, fun F hF ↦ ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_bargmann_eq hF
    refine (frameBoundsAt_gaussianShift_iff hf _ _ Λ).1 ?_
    rw [inv_mul_cancel_left₀ h2.ne', inv_mul_cancel_left₀ h2.ne']
    exact h f hf
  · rintro ⟨A, B, hA, hB, h⟩
    exact ⟨(√2)⁻¹ * A, (√2)⁻¹ * B, mul_pos (inv_pos.2 h2) hA, mul_pos (inv_pos.2 h2) hB,
      fun f hf ↦ (frameBoundsAt_gaussianShift_iff hf _ _ Λ).2 (h _ (memFock_bargmann hf).1)⟩

/-- The Bargmann transform of the functions of `Vₙ` are the polynomials of degree at most `n`. -/
theorem exists_bargmann_eq_eval {n : ℕ} {f : ℝ → ℂ} (hf : f ∈ hermiteSpan n) :
    MemLp f 2 ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧ bargmann f = fun z ↦ p.eval z := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, hk, rfl⟩ := hg
    refine ⟨memLp_hermiteFun k, C ((√(Real.pi ^ k / k.factorial) : ℝ) : ℂ) * X ^ k,
      (natDegree_C_mul_X_pow_le _ _).trans hk, ?_⟩
    rw [bargmann_hermiteFun]
    funext z
    simp [monomialFock]
  | zero =>
    refine ⟨MemLp.zero, 0, by simp, ?_⟩
    funext z
    simp [bargmann]
  | add g h _ _ hg hh =>
    obtain ⟨hg, p, hp, hgp⟩ := hg
    obtain ⟨hh, q, hq, hhq⟩ := hh
    refine ⟨hg.add hh, p + q, natDegree_add_le_of_degree_le hp hq, ?_⟩
    have he : g + h = fun t ↦ 1 * g t + 1 * h t := by
      funext t
      simp
    rw [he, bargmann_add_smul hg hh, hgp, hhq]
    funext z
    simp
  | smul a g _ hg =>
    obtain ⟨hg, p, hp, hgp⟩ := hg
    refine ⟨hg.const_smul a, C a * p, (natDegree_C_mul_le a p).trans hp, ?_⟩
    have he : a • g = fun t ↦ a * g t + 0 * g t := by
      funext t
      simp
    rw [he, bargmann_add_smul hg hg, hgp]
    funext z
    simp

/-- **Theorem 7.1**: if `Λ` is a sampling set for the Fock space and `τ` is large enough, the
functions `φ_λ`, `λ ∈ Λ`, `π|λ|² ≤ n + √n τ`, satisfy the frame inequalities in `Vₙ` with bounds
that do not depend on `n`, for `n ≥ n₀`. -/
theorem theorem7_1 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ hermiteSpan n, FrameBoundsAt A B gaussianShift (Λ ∩ fockDisc (n + √n * τ)) f := by
  obtain ⟨As, Bs, hAs, hBs, hS⟩ := hΛ
  obtain ⟨τ₀, hτ₀, h41⟩ := theorem4_1 ⟨As, Bs, hAs, hBs, hS⟩
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨A, B, hA, -, n₀, hMZ⟩ := h41 τ hτ
  obtain ⟨c, hc, hK⟩ := corollary3_1 τ
  have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  refine ⟨(√2)⁻¹ * (c * A), (√2)⁻¹ * Bs, mul_pos h2 (mul_pos hc hA), mul_pos h2 hBs, n₀,
    fun n hn f hf ↦ ?_⟩
  obtain ⟨hf2, p, hp, hfp⟩ := exists_bargmann_eq_eval hf
  obtain ⟨-, hlow, -⟩ := hMZ n hn
  rw [frameBoundsAt_gaussianShift_iff hf2, hfp]
  refine ⟨?_, (sampleSum_mono inter_subset_left).trans (hS _ (memFock_eval p)).2⟩
  have hcomp := sampleSum_le_mul_of_kernel_le (K := fockKernel) (K' := fockKernelN n)
    (Λ := Λ ∩ fockDisc (n + √n * τ)) (f := fun z ↦ p.eval z) hc fun a ha ↦ (hK n a ha.2).1
  have h := (hlow p hp).trans hcomp
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hc,
    ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- The reflection `f ↦ (z ↦ conj (f (conj z)))` is an isometry of the Fock space. -/
private theorem memFock_conj_conj {f : ℂ → ℂ} (hf : MemFock f) :
    MemFock (fun z ↦ conj (f (conj z))) ∧ fockSq (fun z ↦ conj (f (conj z))) = fockSq f := by
  have hd : Differentiable ℂ fun z ↦ conj (f (conj z)) := by
    intro z
    have := (hf.differentiable (conj z)).conj_conj
    rwa [Complex.conj_conj] at this
  have h : fockSq (fun z ↦ conj (f (conj z))) = fockSq f := by
    have hm : Measurable fun z : ℂ ↦
        ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) :=
      (hf.differentiable.continuous.measurable.eNorm.pow_const 2).mul (by fun_prop)
    rw [fockSq, fockSq, ← Complex.conjLIE.measurePreserving.lintegral_comp hm]
    refine lintegral_congr fun z ↦ ?_
    simp only [Complex.conjLIE_apply, RCLike.eNorm_conj, RCLike.norm_conj]
  exact ⟨⟨hd, h ▸ hf.fockSq_lt_top⟩, h⟩

/-- The sampling sum over the reflected set. -/
private theorem sampleSum_image_conj (Λ : Set ℂ) (f : ℂ → ℂ) :
    sampleSum fockKernel ((fun z ↦ conj z) '' Λ) f =
      sampleSum fockKernel Λ fun z ↦ conj (f (conj z)) := by
  rw [sampleSum, sampleSum,
    tsum_image (fun a ↦ ‖f a‖ₑ ^ 2 / ‖fockKernel a a‖ₑ) (starRingEnd ℂ).injective.injOn]
  refine tsum_congr fun w ↦ ?_
  rw [enorm_sq_div_fockKernel, enorm_sq_div_fockKernel fun z ↦ conj (f (conj z))]
  simp only [RCLike.eNorm_conj, RCLike.norm_conj]

/-- The reflection `z ↦ z̄` preserves the sampling sets. -/
theorem IsSamplingFock.image_conj {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    IsSamplingFock ((fun z ↦ conj z) '' Λ) := by
  obtain ⟨A, B, hA, hB, h⟩ := hΛ
  refine ⟨A, B, hA, hB, fun f hf ↦ ?_⟩
  obtain ⟨hg, hgn⟩ := memFock_conj_conj hf
  rw [sampleSum_image_conj, ← hgn]
  exact h _ hg

/-- **Theorem 1.3**: the same for the functions `π(λ) h_0` of the introduction, whose time-frequency
shifts have the opposite sign in the exponent. -/
theorem theorem1_3 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ hermiteSpan n,
        FrameBoundsAt A B (timeFreqShift (hermiteFun 0)) (Λ ∩ fockDisc (n + √n * τ)) f := by
  obtain ⟨τ₀, hτ₀, h71⟩ := theorem7_1 hΛ.image_conj
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨A, B, hA, hB, n₀, h⟩ := h71 τ hτ
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨√2 * A, √2 * B, mul_pos h2 hA, mul_pos h2 hB, n₀, fun n hn f hf ↦ ?_⟩
  set x : ℝ := n + √n * τ
  have hset : (fun z ↦ conj z) '' Λ ∩ fockDisc x = (fun z ↦ conj z) '' (Λ ∩ fockDisc x) := by
    have hd : (fun z ↦ conj z) ⁻¹' fockDisc x = fockDisc x := by
      ext z
      simp [fockDisc]
    rw [← image_inter_preimage, hd]
  have hshift : ∀ w t, timeFreqShift (hermiteFun 0) w t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * gaussianShift (conj w) t := by
    intro w t
    have he : Complex.exp (2 * Real.pi * Complex.I * w.im * t) =
        Complex.exp (-(2 * Real.pi * Complex.I * (conj w).im * t)) := by
      rw [Complex.conj_im]
      push_cast
      ring_nf
    rw [timeFreqShift, gaussianShift, hermiteFun_zero, he, Complex.conj_re, Complex.ofReal_mul]
    ring
  have hsq : ‖(((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal √2 := by
    rw [← ofReal_norm, Complex.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have hsum : ∑' w : ↥(Λ ∩ fockDisc x), ‖∫ t, f t * conj (timeFreqShift (hermiteFun 0) w t)‖ₑ ^ 2 =
      ENNReal.ofReal √2 * ∑' w : ↥((fun z ↦ conj z) '' Λ ∩ fockDisc x),
        ‖∫ t, f t * conj (gaussianShift w t)‖ₑ ^ 2 := by
    rw [hset, tsum_image (fun w ↦ ‖∫ t, f t * conj (gaussianShift w t)‖ₑ ^ 2)
      (starRingEnd ℂ).injective.injOn, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    have hi : ∫ t, f t * conj (timeFreqShift (hermiteFun 0) w t) =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ∫ t, f t * conj (gaussianShift (conj (w : ℂ)) t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [hshift, map_mul, Complex.conj_ofReal]
      ring
    rw [hi, eNorm_mul, mul_pow, hsq]
  obtain ⟨hlow, hup⟩ := h n hn f hf
  rw [FrameBoundsAt, hsum, ENNReal.ofReal_mul h2.le, ENNReal.ofReal_mul h2.le, mul_assoc,
    mul_assoc]
  exact ⟨mul_le_mul_right hlow _, mul_le_mul_right hup _⟩

end MZFock

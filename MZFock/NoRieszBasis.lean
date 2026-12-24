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

## Implementation notes

* For the absence of sets that are both sampling and interpolating the paper quotes Lemma 6.2 of
  Ascensi–Lyubarskii–Seip. We prove it with a Schur type argument: the derivatives at the points of
  `Λ` of a generating function give positive weights `b` with
  `∑_{μ ≠ λ} b μ / |μ - λ|² ≤ C b λ`, while `∑_{μ ≠ λ} |μ - λ|⁻²` diverges because `Λ` is
  relatively dense.
* The weighted inequality is stated for finite sums only. The term `μ = λ` of these sums vanishes by
  the convention `x / 0 = 0`.
* The existence of a weak limit in the proof of Proposition 6.1 comes from
  `exists_subseq_weaklyConverges`, see E-12 in `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### The steps of the proof of the main theorem -/

/-- A constant multiple of an element of the Fock space is in the Fock space. -/
private lemma memFock_const_mul {f : ℂ → ℂ} (hf : MemFock f) (c : ℂ) :
    MemFock fun z ↦ c * f z := by
  refine ⟨hf.differentiable.const_mul c, ?_⟩
  have : fockSq (fun z ↦ c * f z) = ‖c‖ₑ ^ 2 * fockSq f := by
    rw [fockSq, fockSq, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    simp only [eNorm_mul, mul_pow, mul_assoc]
  rw [this]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hf.fockSq_lt_top

/-- Step 1: a sampling set is a set of uniqueness. -/
private lemma eq_zero_of_eqOn_zero {A B : ℝ} {Λ : Set ℂ} (hA : 0 < A) (h : SamplingBounds A B Λ)
    {f : ℂ → ℂ} (hf : MemFock f) (h0 : ∀ w ∈ Λ, f w = 0) (z : ℂ) : f z = 0 := by
  have hs : sampleSum fockKernel Λ f = 0 :=
    tsum_eq_zero_iff.2 fun a ↦ by simp [h0 a a.property]
  have h1 := (h f hf).1
  rw [hs, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h1
  have h2 := enorm_sq_le hf z
  rw [h1.resolve_left (not_le.2 hA), zero_mul, nonpos_iff_eq_zero] at h2
  simpa using h2

/-- Step 2: the dual functions of a set that is sampling and interpolating. -/
private lemma exists_dual {A B : ℝ} {Λ : Set ℂ} (hA : 0 < A) (h : SamplingBounds A B Λ)
    (hI : IsInterpolatingFock Λ) {l : ℂ} (hl : l ∈ Λ) :
    ∃ g : ℂ → ℂ, MemFock g ∧ g l = 1 ∧ (∀ w ∈ Λ, w ≠ l → g w = 0) ∧
      fockSq g ≤ ENNReal.ofReal (A⁻¹ * Real.exp (-(Real.pi * ‖l‖ ^ 2))) := by
  set a : ℂ → ℂ := fun w ↦ if w = l then (Real.exp (-(Real.pi * ‖l‖ ^ 2 / 2)) : ℂ) else 0
    with ha
  have hsum : ∑' w : Λ, ‖a w‖ₑ ^ 2 < ∞ := by
    rw [ha, tsum_enorm_sq_ite_eq hl]
    exact ENNReal.pow_lt_top eNorm_lt_top
  obtain ⟨g, hg, hga⟩ := hI a hsum
  have hgl : g l = 1 := by
    have h1 := hga l hl
    simp only [ha, ↓reduceIte] at h1
    exact (mul_eq_right₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))).1 h1
  have hg0 : ∀ w ∈ Λ, w ≠ l → g w = 0 := by
    intro w hw hne
    have h1 := hga w hw
    simp only [ha, hne, ↓reduceIte] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  refine ⟨g, hg, hgl, hg0, ?_⟩
  have hs : sampleSum fockKernel Λ g = ENNReal.ofReal (Real.exp (-(Real.pi * ‖l‖ ^ 2))) := by
    rw [sampleSum, tsum_eq_single ⟨l, hl⟩]
    · rw [enorm_sq_div_fockKernel, hgl, eNorm_one, one_pow, one_mul]
    · intro w hw
      have : (w : ℂ) ≠ l := fun e ↦ hw (Subtype.ext e)
      simp [hg0 w w.property this]
  have h1 := (h g hg).1
  rw [hs] at h1
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hA.le), ENNReal.ofReal_inv_of_pos hA]
  exact (ENNReal.mul_le_iff_le_inv (by simpa using hA) ENNReal.ofReal_ne_top).1 h1

/-- If `G = (· - l₀) g` with `g ∈ ℱ²` vanishes at `l`, then `G(z) / (z - l)` is in `ℱ²`. -/
private lemma memFock_dslope {g : ℂ → ℂ} (hg : MemFock g) (l₀ l : ℂ)
    (hl : (l - l₀) * g l = 0) : MemFock (dslope (fun z ↦ (z - l₀) * g z) l) := by
  set G : ℂ → ℂ := fun z ↦ (z - l₀) * g z with hG
  have hGd : Differentiable ℂ G := (differentiable_id.sub_const l₀).mul hg.differentiable
  have hd : Differentiable ℂ (dslope G l) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hGd.differentiableOn)
  refine ⟨hd, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall l 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  set D : ℝ := 1 + ‖l - l₀‖ with hD
  have hbound : ∀ z, ‖dslope G l z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal D ^ 2 *
          (‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))) +
        (closedBall l 1).indicator (fun _ ↦ ENNReal.ofReal C ^ 2) z := by
    intro z
    by_cases hz : z ∈ closedBall l 1
    · rw [indicator_of_mem hz]
      refine le_add_left ((mul_le_of_le_one_right' ?_).trans ?_)
      · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      · rw [← ofReal_norm]
        gcongr
        exact hC z hz
    · rw [indicator_of_notMem hz, add_zero, ← mul_assoc, ← mul_pow]
      gcongr
      rw [mem_closedBall, dist_eq_norm, not_le] at hz
      have hne : z ≠ l := by
        rintro rfl
        norm_num at hz
      have hGl : G l = 0 := hl
      have h1 : ‖dslope G l z‖ ≤ D * ‖g z‖ := by
        rw [dslope_of_ne _ hne, slope_def_field, hGl, sub_zero, norm_div,
          div_le_iff₀ (by positivity), hG, norm_mul, mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h2 := norm_sub_le_norm_sub_add_norm_sub z l l₀
        have h3 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg (l - l₀))
        rw [hD]
        linarith
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h1
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_closedBall),
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_indicator_const measurableSet_closedBall]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hg.fockSq_lt_top,
      ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        measure_closedBall_lt_top⟩

/-- The generating function `(· - l₀) g₀` of the dual function `g₀` of `l₀` vanishes on `Λ`. -/
private lemma generating_eq_zero {Λ : Set ℂ} {l₀ : ℂ} {g₀ : ℂ → ℂ}
    (h0 : ∀ w ∈ Λ, w ≠ l₀ → g₀ w = 0) : ∀ w ∈ Λ, (w - l₀) * g₀ w = 0 := by
  intro w hw
  rcases eq_or_ne w l₀ with rfl | hne
  · rw [sub_self, zero_mul]
  · rw [h0 w hw hne, mul_zero]

/-- Step 3: for the generating function `G = (· - l₀) g₀`, the quotient `G / (· - l)` is the
multiple `G'(l) g` of the dual function `g` of `l`, and `G'(l) ≠ 0`. -/
private lemma dslope_generating {A B : ℝ} {Λ : Set ℂ} (hA : 0 < A) (h : SamplingBounds A B Λ)
    {l₀ l : ℂ} (hl : l ∈ Λ) {g₀ g : ℂ → ℂ} (hg₀ : MemFock g₀) (h1 : g₀ l₀ = 1)
    (h0 : ∀ w ∈ Λ, w ≠ l₀ → g₀ w = 0) (hg : MemFock g) (hg1 : g l = 1)
    (hg0 : ∀ w ∈ Λ, w ≠ l → g w = 0) :
    (∀ z, dslope (fun z ↦ (z - l₀) * g₀ z) l z =
        deriv (fun z ↦ (z - l₀) * g₀ z) l * g z) ∧
      deriv (fun z ↦ (z - l₀) * g₀ z) l ≠ 0 := by
  set G : ℂ → ℂ := fun z ↦ (z - l₀) * g₀ z
  have hGΛ : ∀ w ∈ Λ, G w = 0 := generating_eq_zero h0
  have hH : MemFock (dslope G l) := memFock_dslope hg₀ l₀ l (hGΛ l hl)
  have hzero := eq_zero_of_eqOn_zero hA h (hH.sub (memFock_const_mul hg (deriv G l))) <| by
    intro w hw
    rcases eq_or_ne w l with rfl | hne
    · simp [hg1]
    · rw [dslope_of_ne _ hne, slope_def_field, hGΛ w hw, hGΛ l hl, hg0 w hw hne]
      simp
  have heq : ∀ z, dslope G l z = deriv G l * g z := fun z ↦ sub_eq_zero.1 (hzero z)
  refine ⟨heq, fun hd ↦ ?_⟩
  have hGz : ∀ z, G z = 0 := by
    intro z
    have := sub_smul_dslope G l z
    rwa [heq, hd, zero_mul, smul_zero, hGΛ l hl, sub_zero, eq_comm] at this
  have hg₀0 : g₀ = fun _ ↦ 0 := by
    refine Continuous.ext_on (dense_compl_singleton l₀) hg₀.differentiable.continuous
      continuous_const fun z hz ↦ ?_
    exact (mul_eq_zero.1 (hGz z)).resolve_left (sub_ne_zero.2 hz)
  simp [hg₀0] at h1

/-- The derivative of `G(z) / (z - l)` at another zero `μ` of `G`. -/
private lemma deriv_dslope_of_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) {l μ : ℂ}
    (hl : G l = 0) (hμ : G μ = 0) (hne : μ ≠ l) :
    deriv (dslope G l) μ = deriv G μ / (μ - l) := by
  have e : dslope G l =ᶠ[𝓝 μ] fun z ↦ G z / (z - l) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, hl, sub_zero]
  rw [e.deriv_eq, deriv_fun_div (hG μ) (differentiableAt_fun_id.sub_const l) (sub_ne_zero.2 hne),
    hμ, deriv_sub_const, deriv_id'', zero_mul, sub_zero, pow_two,
    mul_div_mul_right _ _ (sub_ne_zero.2 hne)]

/-- The sum of the derivative estimates over the zeros of `g` in a separated set. -/
private lemma sum_deriv_le {δ : ℝ} (hδ : 0 < δ) {Λ : Set ℂ} (hsep : IsSeparatedBy δ Λ) {C : ℝ≥0}
    (hC : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ w : ℂ, f w = 0 →
      ‖deriv f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
        C * ∫⁻ z in ball w (δ / 2),
          ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))))
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (s : Finset ℂ) (hs : ↑s ⊆ Λ)
    (h0 : ∀ w ∈ s, g w = 0) :
    ∑ w ∈ s, ‖deriv g w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
      C * fockSq g := by
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))
  refine (Finset.sum_le_sum fun w hw ↦ hC g hg w (h0 w hw)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  calc ∑ w ∈ s, ∫⁻ z in ball w (δ / 2), F z
      = ∑' w : (s : Set ℂ), ∫⁻ z in ball (w : ℂ) (δ / 2), F z :=
        (Finset.tsum_subtype' s fun w ↦ ∫⁻ z in ball w (δ / 2), F z).symm
    _ ≤ ∑' w : Λ, ∫⁻ z in ball (w : ℂ) (δ / 2), F z :=
        tsum_mono_subtype (fun w ↦ ∫⁻ z in ball w (δ / 2), F z) hs
    _ = ∫⁻ z in ⋃ w ∈ Λ, ball w (δ / 2), F z := tsum_lintegral_ball_eq hδ hsep F
    _ ≤ fockSq g := setLIntegral_le_lintegral _ _

/-- Step 4: the weights `b μ = |G'(μ)|² e^{-π|μ|²}` satisfy a Schur type inequality. -/
private lemma exists_weights {A B δ : ℝ} {Λ : Set ℂ} (hA : 0 < A) (h : SamplingBounds A B Λ)
    (hI : IsInterpolatingFock Λ) (hδ : 0 < δ) (hsep : IsSeparatedBy δ Λ) {l₀ : ℂ}
    (hl₀ : l₀ ∈ Λ) :
    ∃ (b : ℂ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ l ∈ Λ, 0 < b l) ∧
      ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ l ∈ Λ, ∑ μ ∈ s, b μ / ‖μ - l‖ ^ 2 ≤ C * b l := by
  obtain ⟨g₀, hg₀, h1, h0, -⟩ := exists_dual hA h hI hl₀
  set G : ℂ → ℂ := fun z ↦ (z - l₀) * g₀ z
  have hGd : Differentiable ℂ G := (differentiable_id.sub_const l₀).mul hg₀.differentiable
  have hGΛ : ∀ w ∈ Λ, G w = 0 := generating_eq_zero h0
  obtain ⟨C, hC⟩ := enorm_deriv_sq_mul_exp_le (half_pos hδ)
  set b : ℂ → ℝ := fun μ ↦ ‖deriv G μ‖ ^ 2 * Real.exp (-(Real.pi * ‖μ‖ ^ 2)) with hb
  refine ⟨b, C * A⁻¹, by positivity, fun l hl ↦ ?_, fun s hs l hl ↦ ?_⟩
  · obtain ⟨g, hg, hg1, hg0, -⟩ := exists_dual hA h hI hl
    have := (dslope_generating hA h hl hg₀ h1 h0 hg hg1 hg0).2
    exact mul_pos (pow_pos (norm_pos_iff.2 this) 2) (Real.exp_pos _)
  obtain ⟨g, hg, hg1, hg0, hgn⟩ := exists_dual hA h hI hl
  have heq := (dslope_generating hA h hl hg₀ h1 h0 hg hg1 hg0).1
  -- the term `μ = l` vanishes
  rw [← Finset.sum_erase s (a := l) (by simp)]
  have hsub : ∀ μ ∈ s.erase l, μ ∈ Λ ∧ μ ≠ l := fun μ hμ ↦
    ⟨hs (Finset.mem_of_mem_erase hμ), Finset.ne_of_mem_erase hμ⟩
  have hsum : ∑ μ ∈ s.erase l, ‖deriv g μ‖ ^ 2 * Real.exp (-(Real.pi * ‖μ‖ ^ 2)) ≤
      C * (A⁻¹ * Real.exp (-(Real.pi * ‖l‖ ^ 2))) := by
    have h2 := sum_deriv_le hδ hsep hC hg.differentiable (s.erase l)
      (fun μ hμ ↦ (hsub μ hμ).1) fun μ hμ ↦ hg0 μ (hsub μ hμ).1 (hsub μ hμ).2
    have h3 := h2.trans (mul_le_mul_right hgn (C : ℝ≥0∞))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h3
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_eq_of_le ?_ h3)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hterm : ∀ μ ∈ s.erase l, b μ / ‖μ - l‖ ^ 2 =
      ‖deriv G l‖ ^ 2 * (‖deriv g μ‖ ^ 2 * Real.exp (-(Real.pi * ‖μ‖ ^ 2))) := by
    intro μ hμ
    have h2 := deriv_dslope_of_zero hGd (hGΛ l hl) (hGΛ μ (hsub μ hμ).1) (hsub μ hμ).2
    rw [funext heq, deriv_const_mul _ (hg.differentiable μ)] at h2
    have h3 := congrArg (fun x ↦ ‖x‖ ^ 2) h2
    simp only [norm_mul, norm_div, mul_pow, div_pow] at h3
    rw [← mul_assoc, h3, hb]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq ?_
  rw [hb]
  ring

/-- Step 5: Schur's argument. -/
private lemma sum_sum_inv_sq_le {b : ℂ → ℝ} {C : ℝ} {s : Finset ℂ} (hb : ∀ l ∈ s, 0 < b l)
    (h : ∀ l ∈ s, ∑ μ ∈ s, b μ / ‖μ - l‖ ^ 2 ≤ C * b l) :
    ∑ l ∈ s, ∑ μ ∈ s, (‖μ - l‖ ^ 2)⁻¹ ≤ C * s.card := by
  set S := ∑ l ∈ s, ∑ μ ∈ s, b μ / b l * (‖μ - l‖ ^ 2)⁻¹ with hS
  have hsymm : ∑ l ∈ s, ∑ μ ∈ s, b l / b μ * (‖μ - l‖ ^ 2)⁻¹ = S := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
  have h1 : ∑ l ∈ s, ∑ μ ∈ s, 2 * (‖μ - l‖ ^ 2)⁻¹ ≤
      ∑ l ∈ s, ∑ μ ∈ s, (b μ / b l * (‖μ - l‖ ^ 2)⁻¹ + b l / b μ * (‖μ - l‖ ^ 2)⁻¹) := by
    refine Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun μ hμ ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := hb l hl
    have := hb μ hμ
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b l - b μ)]
  have h2 : S ≤ C * s.card := by
    have : ∀ l ∈ s, ∑ μ ∈ s, b μ / b l * (‖μ - l‖ ^ 2)⁻¹ ≤ C := by
      intro l hl
      have e : ∑ μ ∈ s, b μ / b l * (‖μ - l‖ ^ 2)⁻¹ = (∑ μ ∈ s, b μ / ‖μ - l‖ ^ 2) / b l := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e, div_le_iff₀ (hb l hl)]
      exact h l hl
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  rw [hsymm, ← hS] at h1
  linarith

/-- The kernel `k(·, z)` belongs to the Fock space, and `‖k(·, z)‖² = e^{π|z|²}`. -/
private lemma memFock_fockKernel (z : ℂ) :
    MemFock (fun w ↦ fockKernel w z) ∧
      fockSq (fun w ↦ fockKernel w z) = ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2)) := by
  have e : (fun w ↦ fockKernel w z) = ofL2 (kernelVec z) :=
    funext fun w ↦ (inner_kernelVec w z).symm
  have hn : ‖kernelVec z‖ ^ 2 = Real.exp (Real.pi * ‖z‖ ^ 2) := by
    have h1 : ((‖kernelVec z‖ ^ 2 : ℝ) : ℂ) = (Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) := by
      rw [Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (kernelVec z)).symm.trans ?_
      rw [inner_kernelVec, fockKernel, mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    exact_mod_cast h1
  refine ⟨memFock_iff_exists_ofL2.2 ⟨_, e⟩, ?_⟩
  rw [e, fockSq_ofL2, hn]

/-- `|k(w, z)|² e^{-π|w|²} = e^{π|z|²} e^{-π|w - z|²}`. -/
private lemma enorm_fockKernel_sq_mul (w z : ℂ) :
    ‖fockKernel w z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(Real.pi * ‖w - z‖ ^ 2))) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), fockKernel, Complex.norm_exp, ← Real.exp_natCast_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  push_cast
  ring

/-- The Gaussian integral outside a disc. -/
private lemma lintegral_gaussian_tail_le {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ∫⁻ w in (closedBall z r)ᶜ, ENNReal.ofReal (Real.exp (-(Real.pi * ‖w - z‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-(Real.pi * r ^ 2))) := by
  set x := Real.pi * r ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have e : fockDisc x = closedBall 0 r := by
    rw [fockDisc_eq_closedBall hx0, hx, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      Real.sqrt_sq hr]
  have htr : ∫⁻ w in (closedBall z r)ᶜ, ENNReal.ofReal (Real.exp (-(Real.pi * ‖w - z‖ ^ 2))) =
      ∫⁻ u in (fockDisc x)ᶜ, ENNReal.ofReal (Real.exp (-(Real.pi * ‖u‖ ^ 2))) := by
    rw [e, ← lintegral_indicator measurableSet_closedBall.compl,
      ← lintegral_indicator measurableSet_closedBall.compl]
    conv_rhs => rw [← lintegral_sub_right_eq_self _ z]
    refine lintegral_congr fun w ↦ ?_
    simp only [indicator, mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero]
  have h1 := lemma2_2 (n := 0) (p := 1) (by simp) hx0
  have h2 : fockSq (fun w ↦ (1 : ℂ[X]).eval w) = 1 := by
    rw [fockSq_eval (n := 0) (by simp)]
    simp
  have h3 : incGamma 0 x = Real.exp (-x) := by
    simp only [incGamma, pow_zero, one_mul]
    exact integral_exp_neg_Ioi x
  rw [h2, h3] at h1
  rw [htr]
  simpa using h1

/-- Step 6: a sampling and separated set is relatively dense. -/
private lemma exists_relatively_dense {A B δ : ℝ} {Λ : Set ℂ} (hA : 0 < A)
    (h : SamplingBounds A B Λ) (hδ : 0 < δ) (hsep : IsSeparatedBy δ Λ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ δ ≤ R₀ ∧ ∀ z : ℂ, ∃ μ ∈ Λ, ‖μ - z‖ ≤ R₀ := by
  set ρ := δ / 2
  have hρ0 : 0 < ρ := half_pos hδ
  set c := tailConst ρ with hc
  have hc0 : 0 ≤ c := by
    rw [hc, tailConst]
    positivity
  set r := max (max 1 δ) (c / (Real.pi * A)) + 1 with hr
  have hr1 : max 1 δ + 1 ≤ r := by
    rw [hr]
    linarith [le_max_left (max 1 δ) (c / (Real.pi * A))]
  have h1r : 1 ≤ max 1 δ := le_max_left _ _
  have hδr : δ ≤ max 1 δ := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hsmall : c * Real.exp (-(Real.pi * r ^ 2)) < A := by
    have h1 : c / (Real.pi * A) < r := (le_max_right _ _).trans_lt (lt_add_one _)
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : Real.pi * r ≤ Real.exp (Real.pi * r ^ 2) := by
      have h3 : Real.pi * r ≤ Real.pi * r ^ 2 := by
        have : r ≤ r ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
      linarith [Real.add_one_le_exp (Real.pi * r ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    exact h1.trans_le (by
      rw [show r * (Real.pi * A) = A * (Real.pi * r) by ring]
      exact mul_le_mul_of_nonneg_left h2 hA.le)
  refine ⟨r + ρ, by linarith, by linarith, fun z ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  set E := ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2)) with hE
  set F : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-(Real.pi * ‖w - z‖ ^ 2)))
  have hterm : ∀ w : Λ, ‖fockKernel w z‖ₑ ^ 2 / ‖fockKernel w w‖ₑ ≤
      E * (ENNReal.ofReal c * ∫⁻ u in ball (w : ℂ) ρ, F u) := by
    intro w
    have hd : Differentiable ℂ fun u ↦ fockKernel u z := (memFock_fockKernel z).1.differentiable
    rw [enorm_sq_div_fockKernel (fun u ↦ fockKernel u z)]
    refine (enorm_sq_mul_exp_le hd hρ0 w).trans_eq ?_
    simp only [enorm_fockKernel_sq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  have hsub : (⋃ w ∈ Λ, ball w ρ) ⊆ (closedBall z r)ᶜ := by
    refine iUnion₂_subset fun w hw u hu hu' ↦ ?_
    rw [mem_ball] at hu
    rw [mem_closedBall] at hu'
    have h1 := hcon w hw
    rw [← dist_eq_norm] at h1
    linarith [dist_triangle_left w z u]
  have hsum : sampleSum fockKernel Λ (fun u ↦ fockKernel u z) ≤
      E * ENNReal.ofReal (c * Real.exp (-(Real.pi * r ^ 2))) := by
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_lintegral_ball_eq hδ hsep F,
      ENNReal.ofReal_mul hc0]
    gcongr
    exact (lintegral_mono_set hsub).trans (lintegral_gaussian_tail_le hr0.le z)
  have h1 := (h _ (memFock_fockKernel z).1).1
  rw [(memFock_fockKernel z).2, ← hE, mul_comm] at h1
  have h2 := (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1
    (h1.trans hsum)
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2) (not_le.2 hsmall)

/-- The integral of `|ζ - l|⁻²` over an annulus of ratio two is at least `3π/4`. -/
private lemma le_lintegral_annulus (l : ℂ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (3 * Real.pi / 4) ≤
      ∫⁻ z in closedBall l (2 * r) \ closedBall l r, ENNReal.ofReal (‖z - l‖ ^ 2)⁻¹ := by
  have hsub : closedBall l r ⊆ closedBall l (2 * r) := closedBall_subset_closedBall (by linarith)
  have hvol : volume (closedBall l (2 * r) \ closedBall l r) =
      ENNReal.ofReal (3 * Real.pi * r ^ 2) := by
    rw [measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      Complex.volume_closedBall, Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    ring_nf
  calc ENNReal.ofReal (3 * Real.pi / 4)
      = ∫⁻ _ in closedBall l (2 * r) \ closedBall l r, ENNReal.ofReal ((2 * r) ^ 2)⁻¹ := by
        rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall)
          fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
        obtain ⟨h1, h2⟩ := hz
        rw [mem_closedBall, dist_eq_norm] at h1 h2
        have : 0 < ‖z - l‖ := hr.trans (not_le.1 h2)
        gcongr

/-- Step 7: in a relatively dense set the sums `∑ |μ - l|⁻²` diverge logarithmically. -/
private lemma le_sum_inv_sq {Λ : Set ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hdense : ∀ z : ℂ, ∃ μ ∈ Λ, ‖μ - z‖ ≤ R₀) (l : ℂ) (m : ℕ) (s : Finset ℂ)
    (hs : ∀ μ ∈ Λ, ‖μ - l‖ ≤ 2 ^ (m + 2) * R₀ → μ ∈ s) :
    (m : ℝ) / (3 * R₀ ^ 2) ≤ ∑ μ ∈ s, (‖μ - l‖ ^ 2)⁻¹ := by
  set D : ℕ → Set ℂ := fun k ↦
    closedBall l (2 * (2 ^ (k + 1) * R₀)) \ closedBall l (2 ^ (k + 1) * R₀)
  have hDm : ∀ k, MeasurableSet (D k) := fun k ↦
    measurableSet_closedBall.diff measurableSet_closedBall
  have hmono : ∀ i j : ℕ, i < j → 2 * (2 ^ (i + 1) * R₀) ≤ 2 ^ (j + 1) * R₀ := by
    intro i j hij
    rw [← mul_assoc, ← pow_succ']
    gcongr
    · norm_num
    · omega
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    refine (pairwise_disjoint_on D).2 fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦ hj.2 ?_
    exact closedBall_subset_closedBall (hmono i j hij) hi.1
  set U := ⋃ k ∈ Finset.range m, D k with hU
  set w : ℂ → ℝ≥0∞ := fun μ ↦ ENNReal.ofReal (9 / 4 * (‖μ - l‖ ^ 2)⁻¹)
  have hpt : ∀ z ∈ U, ENNReal.ofReal (‖z - l‖ ^ 2)⁻¹ ≤
      ∑ μ ∈ s, (closedBall μ R₀).indicator (fun _ ↦ w μ) z := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
    obtain ⟨h1, h2⟩ := hzk
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    rw [not_le] at h2
    have h3 : 2 * R₀ ≤ 2 ^ (k + 1) * R₀ := by
      gcongr
      exact le_self_pow₀ one_le_two (by omega)
    have h4 : 2 * (2 ^ (k + 1) * R₀) + R₀ ≤ 2 ^ (m + 2) * R₀ := by
      have h5 : (2 : ℝ) ^ (k + 2) ≤ 2 ^ (m + 1) :=
        pow_le_pow_right₀ one_le_two (by have := Finset.mem_range.1 hk; omega)
      have h6 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ one_le_two
      rw [show 2 * (2 ^ (k + 1) * R₀) = 2 ^ (k + 2) * R₀ by ring,
        show (2 : ℝ) ^ (m + 2) * R₀ = 2 ^ (m + 1) * R₀ + 2 ^ (m + 1) * R₀ by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right h5 hR₀.le) (le_mul_of_one_le_left hR₀.le h6)
    obtain ⟨μ, hμ, hμz⟩ := hdense z
    have h7 := norm_sub_le_norm_sub_add_norm_sub μ z l
    have h8 := norm_sub_le_norm_sub_add_norm_sub z μ l
    rw [norm_sub_rev z μ] at h8
    have hμs : μ ∈ s := hs μ hμ (by linarith)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hμs)
    rw [indicator_of_mem (mem_closedBall.2 (by rwa [dist_comm, dist_eq_norm]))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hμl : 0 < ‖μ - l‖ := by linarith
    have hle : ‖μ - l‖ ≤ 3 / 2 * ‖z - l‖ := by linarith
    have hzl : 0 < ‖z - l‖ := by linarith
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ hμl.le hle 2]
  have hlow : ENNReal.ofReal (m * (3 * Real.pi / 4)) ≤
      ∫⁻ z in U, ENNReal.ofReal (‖z - l‖ ^ 2)⁻¹ := by
    rw [hU, lintegral_biUnion_finset (hdisj.set_pairwise _) fun k _ ↦ hDm k,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ ↦
      le_lintegral_annulus l (r := 2 ^ (k + 1) * R₀) (by positivity))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hup : ∫⁻ z in U, ENNReal.ofReal (‖z - l‖ ^ 2)⁻¹ ≤
      ENNReal.ofReal ((∑ μ ∈ s, 9 / 4 * (‖μ - l‖ ^ 2)⁻¹) * (R₀ ^ 2 * Real.pi)) := by
    refine (setLIntegral_mono' (Finset.measurableSet_biUnion _ fun k _ ↦ hDm k) hpt).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_closedBall,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [lintegral_indicator_const measurableSet_closedBall, Complex.volume_closedBall,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hR₀.le, ← NNReal.coe_real_pi,
      ENNReal.ofReal_coe_nnreal]
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)
  rw [← Finset.mul_sum] at h
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 3 * Real.pi / 4)
  refine h.trans_eq ?_
  ring

/-- A relatively dense set has at least `R² / (4 R₀²)` points in the disc of radius `R ≥ 2 R₀`. -/
private lemma sq_le_four_mul_card {R R₀ : ℝ} {Λ : Set ℂ} (h0 : 0 ≤ R₀) (hR : 2 * R₀ ≤ R)
    (hdense : ∀ z : ℂ, ∃ μ ∈ Λ, ‖μ - z‖ ≤ R₀) (t : Finset ℂ)
    (ht : (t : Set ℂ) = Λ ∩ closedBall 0 R) : R ^ 2 ≤ 4 * R₀ ^ 2 * t.card := by
  have h : R₀ ≤ R := by linarith
  have hcov : closedBall (0 : ℂ) (R - R₀) ⊆ ⋃ μ ∈ t, closedBall μ R₀ := by
    intro z hz
    obtain ⟨μ, hμ, hμz⟩ := hdense z
    rw [mem_closedBall, dist_zero_right] at hz
    refine mem_iUnion₂.2 ⟨μ, ?_, by rwa [mem_closedBall, dist_comm, dist_eq_norm]⟩
    rw [← Finset.mem_coe, ht]
    refine ⟨hμ, mem_closedBall.2 ?_⟩
    rw [dist_zero_right]
    have := norm_le_norm_sub_add μ z
    linarith
  have h1 := (measure_mono (μ := volume) hcov).trans (measure_biUnion_finset_le t _)
  simp only [Complex.volume_closedBall, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left (by simp [NNReal.pi_ne_zero]) ENNReal.coe_ne_top,
    ← ENNReal.ofReal_pow (sub_nonneg.2 h), ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : R / 2 ≤ R - R₀ := by linarith
  have h4 := pow_le_pow_left₀ (by linarith) h3 2
  linarith

/-- The Schur inequality and the divergence of `∑ |μ - l|⁻²` give an inequality between the numbers
of points in the discs of radius `R` and `2R`. -/
private lemma card_mul_le_of_weights {R R₀ C : ℝ} {Λ : Set ℂ} (hR₀ : 0 < R₀)
    (hdense : ∀ z : ℂ, ∃ μ ∈ Λ, ‖μ - z‖ ≤ R₀) {b : ℂ → ℝ} (hb : ∀ l ∈ Λ, 0 < b l)
    (hS : ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ l ∈ Λ, ∑ μ ∈ s, b μ / ‖μ - l‖ ^ 2 ≤ C * b l)
    {m : ℕ} (hR : 2 ^ (m + 2) * R₀ ≤ R) (s t : Finset ℂ)
    (hs : (s : Set ℂ) = Λ ∩ closedBall 0 (2 * R)) (ht : (t : Set ℂ) = Λ ∩ closedBall 0 R) :
    (t.card : ℝ) * (m / (3 * R₀ ^ 2)) ≤ C * s.card := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hsΛ : ↑s ⊆ Λ := hs ▸ inter_subset_left
  have hts : t ⊆ s := by
    rw [← Finset.coe_subset, hs, ht]
    exact inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))
  have hschur := sum_sum_inv_sq_le (s := s) (b := b) (C := C) (fun l hl ↦ hb l (hsΛ hl))
    fun l hl ↦ hS s hsΛ l (hsΛ hl)
  refine le_trans ?_ (hschur.trans' (Finset.sum_le_sum_of_subset_of_nonneg hts
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl ↦ le_sum_inv_sq hR₀ hdense l m s fun μ hμ hμl ↦ ?_
  rw [← Finset.mem_coe, ht, mem_inter_iff, mem_closedBall, dist_zero_right] at hl
  rw [← Finset.mem_coe, hs]
  refine ⟨hμ, mem_closedBall.2 ?_⟩
  rw [dist_zero_right]
  have := norm_le_norm_sub_add μ l
  linarith

/-- Step 8: a separated and relatively dense set carries no Schur weights. -/
private lemma false_of_weights {δ R₀ C : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hsep : IsSeparatedBy δ Λ)
    (h1 : 1 ≤ R₀) (hdense : ∀ z : ℂ, ∃ μ ∈ Λ, ‖μ - z‖ ≤ R₀) {b : ℂ → ℝ} (hC : 0 ≤ C)
    (hb : ∀ l ∈ Λ, 0 < b l)
    (hS : ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ l ∈ Λ, ∑ μ ∈ s, b μ / ‖μ - l‖ ^ 2 ≤ C * b l) : False := by
  have hR₀ : 0 < R₀ := one_pos.trans_le h1
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (300 * C * R₀ ^ 4 / δ ^ 2))
  have hm1 : 1 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  set R := max (2 ^ (m + 2) * R₀) δ
  have hTR : 2 ^ (m + 2) * R₀ ≤ R := le_max_left _ _
  have hδR : δ ≤ R := le_max_right _ _
  have hR0 : 0 < R := hδ.trans_le hδR
  have h8 : 8 * R₀ ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hR₀.le) hTR
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m + 2) := pow_le_pow_right₀ one_le_two (by omega)
  have hfin (r : ℝ) : (Λ ∩ closedBall 0 r).Finite := encard_ne_top_iff.1 fun he ↦ by
    have := hsep.encard_inter_closedBall_le hδ 0 r
    simp [he] at this
  set s := (hfin (2 * R)).toFinset with hs
  set t := (hfin R).toFinset
  have hlow := card_mul_le_of_weights hR₀ hdense hb hS hTR s t (Finite.coe_toFinset _)
    (Finite.coe_toFinset _)
  have hcov := sq_le_four_mul_card hR₀.le (by linarith) hdense t (Finite.coe_toFinset _)
  -- the number of points of a separated set in a disc
  have hcard : (s.card : ℝ) ≤ (4 * R / δ + 1) ^ 2 := by
    have := hsep.encard_inter_closedBall_le hδ 0 (2 * R)
    rw [(hfin (2 * R)).encard_eq_coe_toFinset_card, ← hs, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    refine this.trans_eq ?_
    ring
  have hs25 : (s.card : ℝ) ≤ 25 * R ^ 2 / δ ^ 2 := by
    have h2 : 4 * R / δ + 1 ≤ 5 * R / δ := by
      rw [div_add_one hδ.ne']
      gcongr
      linarith
    refine hcard.trans ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_)
    ring
  have ht4 : R ^ 2 / (4 * R₀ ^ 2) ≤ t.card := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hfinal : R ^ 2 / (4 * R₀ ^ 2) * (m / (3 * R₀ ^ 2)) ≤ C * (25 * R ^ 2 / δ ^ 2) :=
    (mul_le_mul_of_nonneg_right ht4 (by positivity)).trans
      (hlow.trans (mul_le_mul_of_nonneg_left hs25 hC))
  have hm300 : (m : ℝ) ≤ 300 * C * R₀ ^ 4 / δ ^ 2 := by
    have e1 : R ^ 2 / (4 * R₀ ^ 2) * (m / (3 * R₀ ^ 2)) = R ^ 2 / (12 * R₀ ^ 4) * m := by
      ring
    have e2 : C * (25 * R ^ 2 / δ ^ 2) =
        R ^ 2 / (12 * R₀ ^ 4) * (300 * C * R₀ ^ 4 / δ ^ 2) := by
      field_simp
      ring
    rw [e1, e2] at hfinal
    exact le_of_mul_le_mul_left hfinal (by positivity)
  exact absurd ((le_max_right _ _).trans_lt hm) (not_lt.2 hm300)

/-- The Fock space has no set that is at the same time sampling and interpolating. -/
theorem not_isSamplingFock_and_isInterpolatingFock (Λ : Set ℂ) :
    ¬ (IsSamplingFock Λ ∧ IsInterpolatingFock Λ) := by
  rintro ⟨⟨A, B, hA, -, h⟩, hI⟩
  obtain ⟨δ, hδ, hsep⟩ := hI.exists_isSeparatedBy
  obtain ⟨l₀, hl₀⟩ : Λ.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    have h1 := eq_zero_of_eqOn_zero hA h (memFock_eval 1) (by simp [he]) 0
    simp at h1
  obtain ⟨b, C, hC, hb, hS⟩ := exists_weights hA h hI hδ hsep hl₀
  obtain ⟨R₀, h1, -, hdense⟩ := exists_relatively_dense hA h hδ hsep
  exact false_of_weights hδ hsep h1 hdense hC hb hS

/-- A set of `n + 1` points with the lower Marcinkiewicz–Zygmund inequality for `𝒫ₙ` satisfies the
lower Riesz inequality with the same constant. -/
theorem lowerRiesz_of_lowerMZ {A : ℝ} {n : ℕ} {Λ : Set ℂ} (h : LowerMZ A n Λ)
    (hn : Λ.encard = (n + 1 : ℕ)) : LowerRiesz A (fockKernelN n) Λ := by
  intro s hs a
  rcases le_or_gt A 0 with hA | hA
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA (by positivity))]
    exact zero_le
  have hfin : Λ.Finite := finite_of_encard_eq_coe hn
  obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hn
  have hK (w : ℂ) : fockKernelN n w w ≠ 0 := norm_pos_iff.1 (norm_fockKernelN_self_pos n w)
  set v : ℂ → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun w ↦ ((√‖fockKernelN n w w‖)⁻¹ : ℂ) • kernelVecN n w with hv
  have hframe : ∀ x, A * ‖x‖ ^ 2 ≤ ∑ w ∈ t, ‖inner ℂ (v w) x‖ ^ 2 := by
    intro x
    have h1 := h (polyOfVec x) (natDegree_polyOfVec_le x)
    rw [fockSq_polyOfVec, ← ENNReal.ofReal_mul hA.le, sampleSum_coe_finset t fun w _ ↦ hK w,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [hv, inner_smul_left, eval_polyOfVec, norm_mul, RCLike.norm_conj, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (norm_nonneg _), div_eq_inv_mul]
  set a' : ℂ → ℂ := fun w ↦ if w ∈ s then a w else 0 with ha'
  have hst : s ⊆ t := by exact_mod_cast hs
  have h2 := le_norm_sum_sq_of_card_eq_finrank (v := v) (A := A) (s := t)
    (by simpa using hn) hframe a'
  have e1 : ∑ w ∈ t, ‖a' w‖ ^ 2 = ∑ w ∈ s, ‖a w‖ ^ 2 := by
    rw [← Finset.sum_subset hst fun w _ hw ↦ by simp [ha', hw]]
    exact Finset.sum_congr rfl fun w hw ↦ by simp [ha', hw]
  have e2 : ∑ w ∈ t, a' w • v w = ∑ w ∈ s, a w • v w := by
    rw [← Finset.sum_subset hst fun w _ hw ↦ by simp [ha', hw]]
    exact Finset.sum_congr rfl fun w hw ↦ by simp [ha', hw]
  rw [e1, e2] at h2
  have e3 : (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) w z) =
      fun z ↦ (polyOfVec (∑ w ∈ s, a w • v w)).eval z := by
    funext z
    rw [eval_polyOfVec, inner_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hv, inner_smul_right, inner_smul_right, inner_kernelVecN, normKernel, div_eq_inv_mul]
  rw [e3, fockSq_polyOfVec]
  exact ENNReal.ofReal_le_ofReal h2

/-- A Marcinkiewicz–Zygmund family has at least `n + 2` points for all large `n`. -/
theorem IsMZFamily.eventually_lt_encard {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) :
    ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℕ∞) < (Λ n).encard := by
  obtain ⟨A, B, hA, -, n₀, h⟩ := id hΛ
  by_contra hc
  have hfreq : ∃ᶠ n in atTop, n₀ ≤ n ∧ (Λ n).encard = (n + 1 : ℕ) := by
    refine ((not_eventually.1 hc).and_eventually (eventually_ge_atTop n₀)).mono
      fun n hn ↦ ⟨hn.2, ?_⟩
    exact le_antisymm (not_lt.1 hn.1) (succ_le_encard_of_lowerMZ hA (h n hn.2).2.1)
  obtain ⟨φ₁, hφ₁, hP⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ₂, L, hφ₂, hL⟩ := exists_subseq_weaklyConverges (Λ ∘ φ₁)
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hsamp : IsSamplingFock L := theorem5_1 hΛ hφ hL
  set Λ' : ℕ → Set ℂ := fun n ↦ if n₀ ≤ n ∧ (Λ n).encard = (n + 1 : ℕ) then Λ n else ∅
  have huni : IsUniformInterpolating Λ' := by
    refine ⟨A⁻¹, inv_pos.2 hA, n₀, fun n hn ↦ ?_⟩
    by_cases hc : n₀ ≤ n ∧ (Λ n).encard = (n + 1 : ℕ)
    · have e : Λ' n = Λ n := ite_eq_left hc
      rw [e]
      exact ⟨(h n hn).1, (lowerRiesz_iff_interpolation hA).1
        (lowerRiesz_of_lowerMZ (h n hn).2.1 hc.2)⟩
    · have e : Λ' n = ∅ := ite_eq_right hc
      rw [e]
      exact ⟨finite_empty, fun a ↦ ⟨0, by simp, by simp, by simp [fockSq]⟩⟩
  have e : Λ' ∘ (φ₁ ∘ φ₂) = Λ ∘ (φ₁ ∘ φ₂) := funext fun j ↦ ite_eq_left (hP (φ₂ j))
  have hL' : WeaklyConverges (Λ' ∘ (φ₁ ∘ φ₂)) L := by
    rw [e]
    exact hL
  exact not_isSamplingFock_and_isInterpolatingFock L ⟨hsamp, theorem6_2 huni hφ hL'⟩

/-- **Proposition 6.1**: there is no Marcinkiewicz–Zygmund family `(Λₙ)` with `#Λₙ = n + 1`. -/
theorem proposition6_1 : ¬ ∃ Λ : ℕ → Set ℂ, IsMZFamily Λ ∧ ∀ n, (Λ n).encard = (n + 1 : ℕ) := by
  rintro ⟨Λ, hΛ, hcard⟩
  obtain ⟨n, hn⟩ := hΛ.eventually_lt_encard.exists
  exact hn.ne' (hcard n)

end MZFock

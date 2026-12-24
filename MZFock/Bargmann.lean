/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.FockHilbert
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The Bargmann transform (Section 7)

The Bargmann transform is an isometry from `L²(ℝ)` onto the Fock space which maps the Hermite
functions to the normalized monomials.

## Implementation notes

* Isometry: Plancherel on `L¹ ∩ L²` in the imaginary part, then Tonelli, as in the document.
* Hermite functions: the polynomials `q_k` with `Dᵏ e^{-2πt²} = q_k e^{-2πt²}` are defined by their
  recursion (`gaussPoly`) instead of being obtained from Mathlib's Hermite polynomials.
* NOTEBOOK: `B φ_z` is a multiple of the reproducing kernel; the paper omits the factor
  `2^{-1/4} e^{-iπxy} e^{-π|z|²/2}`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology FourierTransform

namespace MZFock

/-- The inner products with the time-frequency shifts of the Gaussian are values of the Bargmann
transform: `⟨f, φ_z⟩ = 2^{-1/4} e^{iπxy} e^{-π|z|²/2} B f(z)`. -/
theorem integral_mul_conj_gaussianShift (f : ℝ → ℂ) (z : ℂ) :
    ∫ t, f t * conj (gaussianShift z t) =
      ((2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℝ) *
        Complex.exp (Real.pi * Complex.I * z.re * z.im) * bargmann f z := by
  have hpt : ∀ t : ℝ, f t * conj (gaussianShift z t) =
      (Real.exp (-(Real.pi * z.re ^ 2)) : ℂ) *
        (f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2)) := by
    intro t
    have hz : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    have h : conj (gaussianShift z t) = (Real.exp (-(Real.pi * z.re ^ 2)) : ℂ) *
        Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) := by
      rw [gaussianShift, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      conv_rhs => rw [hz]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      push_cast
      ring
    rw [h]
    ring
  have h2 : (((2 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hexp : Complex.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) *
      Complex.exp (Real.pi * Complex.I * z.re * z.im) * Complex.exp (-(Real.pi * z ^ 2 / 2)) =
        Complex.exp (-(Real.pi * z.re ^ 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hn : (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
      push_cast
      ring
    have hz : z ^ 2 = ((z.re : ℂ) + z.im * Complex.I) ^ 2 := by rw [Complex.re_add_im]
    rw [hn, hz]
    linear_combination (-(Real.pi : ℂ) * (z.im : ℂ) ^ 2 / 2) * Complex.I_sq
  simp_rw [hpt]
  rw [integral_const_mul, bargmann, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
  push_cast
  rw [← hexp]
  linear_combination (-(Complex.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) *
    Complex.exp (Real.pi * Complex.I * z.re * z.im) * Complex.exp (-(Real.pi * z ^ 2 / 2)) *
    ∫ t : ℝ, f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2))) * h2

/-- The time-frequency shifts of the Gaussian are in `L²(ℝ)`. -/
theorem memLp_gaussianShift (z : ℂ) : MemLp (gaussianShift z) 2 := by
  have h : Integrable fun t : ℝ ↦ Real.exp (-(2 * Real.pi) * (t - z.re) ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right z.re
  refine (memLp_two_iff_integrable_sq_norm (by unfold gaussianShift; fun_prop)).2
    (h.congr (.of_forall fun t ↦ ?_))
  have hn : ‖gaussianShift z t‖ = Real.exp (-(Real.pi * (t - z.re) ^ 2)) := by
    rw [gaussianShift, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
      show (-(2 * Real.pi * Complex.I * z.im * t) : ℂ) = (-(2 * Real.pi * z.im * t) : ℝ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [hn, sq (Real.exp _), ← Real.exp_add]
  ring_nf

/-- A Gaussian with a linear term in the exponent is in `L²(ℝ)`. -/
private theorem memLp_exp_abs (c : ℝ) :
    MemLp (fun t : ℝ ↦ Real.exp (c * |t| - Real.pi * t ^ 2)) 2 := by
  have hπ := Real.pi_pos
  have h0 : MemLp (fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * t ^ 2)) 2 := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (integrable_exp_neg_mul_sq hπ).congr (.of_forall fun t ↦ ?_)
    simp only [sq (Real.exp _), ← Real.exp_add]
    ring_nf
  refine (h0.const_mul (Real.exp (c ^ 2 / (2 * Real.pi)))).mono (by fun_prop)
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : 0 ≤ (Real.pi * |t| - c) ^ 2 / (2 * Real.pi) := by positivity
  have h' : (Real.pi * |t| - c) ^ 2 / (2 * Real.pi) =
      Real.pi / 2 * |t| ^ 2 - c * |t| + c ^ 2 / (2 * Real.pi) := by
    field_simp
    ring
  rw [sq_abs] at h'
  linarith

/-- The integrand of the Bargmann transform is bounded by a product with a Gaussian. -/
private theorem norm_cexp_bargmann_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2)‖ ≤
      Real.exp (2 * Real.pi * R * |t| - Real.pi * t ^ 2) := by
  have hre : (2 * Real.pi * z * t - Real.pi * t ^ 2 : ℂ).re =
      2 * Real.pi * (z.re * t) - Real.pi * t ^ 2 := by
    simp [← Complex.ofReal_pow, mul_assoc]
  rw [Complex.norm_exp, hre, Real.exp_le_exp]
  have h : z.re * t ≤ R * |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg t)
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- The integral in the Bargmann transform of an `L²` function converges. -/
private theorem integrable_bargmann {f : ℝ → ℂ} (hf : MemLp f 2) (z : ℂ) :
    Integrable fun t : ℝ ↦ f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) := by
  refine hf.integrable_mul ((memLp_exp_abs (2 * Real.pi * ‖z‖)).mono (by fun_prop)
    (.of_forall fun t ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_cexp_bargmann_le le_rfl t

/-- The integral in the Bargmann transform of an `L²` function is entire. -/
private theorem differentiable_integral_bargmann {f : ℝ → ℂ} (hf : MemLp f 2) :
    Differentiable ℂ fun z : ℂ ↦
      ∫ t : ℝ, f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) := by
  intro z₀
  set R := ‖z₀‖ + 1
  have hfm := hf.aestronglyMeasurable
  have hbound : Integrable fun t : ℝ ↦
      ‖f t‖ * (2 * Real.pi * Real.exp ((2 * Real.pi * R + 1) * |t| - Real.pi * t ^ 2)) :=
    hf.norm.integrable_mul ((memLp_exp_abs _).const_mul _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z (t : ℝ) ↦ f t * (Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) *
      (2 * Real.pi * t)))
    (Metric.ball_mem_nhds z₀ one_pos) (.of_forall fun z ↦ (integrable_bargmann hf z).1)
    (integrable_bargmann hf z₀) (hfm.mul (by fun_prop)) (.of_forall fun t z hz ↦ ?_) hbound
    (.of_forall fun t z _ ↦ ?_)).2.differentiableAt
  · have hzR : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [mem_ball_iff_norm] at hz
      linarith
    have ht : ‖(2 * Real.pi * t : ℂ)‖ ≤ 2 * Real.pi * Real.exp |t| := by
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr
      linarith [Real.add_one_le_exp |t|]
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_mul (norm_cexp_bargmann_le hzR t) ht (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  · have h : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * w * t - Real.pi * t ^ 2)
        (2 * Real.pi * t : ℂ) z := by
      simpa using (((hasDerivAt_id z).const_mul (2 * Real.pi : ℂ)).mul_const (t : ℂ)).sub_const
        (Real.pi * t ^ 2 : ℂ)
    exact h.cexp.const_mul (f t)

/-- The Bargmann transform of an `L²` function is entire. -/
private theorem differentiable_bargmann {f : ℝ → ℂ} (hf : MemLp f 2) :
    Differentiable ℂ (bargmann f) := by
  unfold bargmann
  exact ((differentiable_integral_bargmann hf).const_mul _).mul (by fun_prop)

/-- The density of the Fock norm of `B f` is `√2 |⟨f, φ_z⟩|²`. -/
private theorem enorm_bargmann_sq_mul (f : ℝ → ℂ) (z : ℂ) :
    ‖bargmann f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) =
      ENNReal.ofReal √2 * ‖∫ t, f t * conj (gaussianShift z t)‖ₑ ^ 2 := by
  have h2 : √2 * ((2 : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
    norm_num
  have hn : ‖Complex.exp (Real.pi * Complex.I * z.re * z.im)‖ = 1 := by
    rw [show (Real.pi * Complex.I * z.re * z.im : ℂ) = (Real.pi * z.re * z.im : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have he : Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [integral_mul_conj_gaussianShift, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    norm_mul, norm_mul, hn, mul_one, Complex.norm_of_nonneg (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, he]
  linear_combination (-(Real.exp (-(Real.pi * ‖z‖ ^ 2)) * ‖bargmann f z‖ ^ 2)) * h2

/-- Plancherel on `L¹ ∩ L²`, with the integral of the square of the extended norm. -/
private theorem lintegral_enorm_fourier_sq {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = ∫⁻ t, ‖g t‖ₑ ^ 2 := by
  have key : ∀ u : ℝ → ℂ, AEStronglyMeasurable u volume →
      eLpNorm u 2 volume ^ 2 = ∫⁻ t, ‖u t‖ₑ ^ 2 := by
    intro u hu
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
    simp
  rw [← key _ hg.continuous_fourier.aestronglyMeasurable, ← key _ hg₂.aestronglyMeasurable,
    hg.eLpNorm_fourier_two_eq hg₂]

/-- For a fixed real part `x` of `z`, the integral of `|⟨f, φ_z⟩|²` in the imaginary part. -/
private theorem lintegral_inner_gaussianShift {f : ℝ → ℂ} (hf : MemLp f 2) (x : ℝ) :
    ∫⁻ y : ℝ, ‖∫ t, f t * conj (gaussianShift ⟨x, y⟩ t)‖ₑ ^ 2 =
      ∫⁻ t, ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(2 * Real.pi) * (t - x) ^ 2)) := by
  set w : ℝ → ℂ := fun t ↦ (Real.exp (-(Real.pi * (t - x) ^ 2)) : ℂ) with hwdef
  set g : ℝ → ℂ := fun t ↦ f t * w t with hgdef
  have hw : MemLp w 2 := by
    refine (memLp_gaussianShift ⟨x, 0⟩).congr_norm (by fun_prop) (.of_forall fun t ↦ ?_)
    simp [w, gaussianShift]
  have hg : Integrable g := hf.integrable_mul hw
  have hg₂ : MemLp g 2 := by
    refine hf.mono (hf.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun t ↦ ?_)
    rw [hgdef, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [hwdef, Complex.norm_of_nonneg (by positivity), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hF : ∀ y : ℝ, ∫ t, f t * conj (gaussianShift ⟨x, y⟩ t) = 𝓕 g (-y) := by
    intro y
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [gaussianShift, hgdef, hwdef, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      map_neg, map_ofNat, Complex.conj_I, smul_eq_mul]
    push_cast
    ring_nf
  simp_rw [hF]
  rw [lintegral_neg_eq_self (fun ξ ↦ ‖𝓕 g ξ‖ₑ ^ 2), lintegral_enorm_fourier_sq hg hg₂]
  refine lintegral_congr fun t ↦ ?_
  have he : ‖w t‖ₑ ^ 2 = ENNReal.ofReal (Real.exp (-(2 * Real.pi) * (t - x) ^ 2)) := by
    rw [← ofReal_norm, hwdef, Complex.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), sq, ← Real.exp_add]
    ring_nf
  simp only [hgdef, eNorm_mul, mul_pow, he]

/-- The integral `∫ e^{-2π(t-x)²} dx = 2^{-1/2}`, multiplied by `√2`. -/
private theorem sqrt_two_mul_lintegral_gaussian (t : ℝ) :
    ENNReal.ofReal √2 *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(2 * Real.pi) * (t - x) ^ 2)) = 1 := by
  have hb : 0 < 2 * Real.pi := by positivity
  rw [lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal (Real.exp (-(2 * Real.pi) * x ^ 2))),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (.of_forall fun _ ↦ by positivity), integral_gaussian,
    ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_mul zero_le_two]
  have h : 2 * (Real.pi / (2 * Real.pi)) = 1 := by field_simp
  rw [h, Real.sqrt_one, ENNReal.ofReal_one]

/-- The Bargmann transform is an isometry from `L²(ℝ)` to the Fock space. -/
theorem memFock_bargmann {f : ℝ → ℂ} (hf : MemLp f 2) :
    MemFock (bargmann f) ∧ fockSq (bargmann f) = lineSq f := by
  have hd := differentiable_bargmann hf
  have h : fockSq (bargmann f) = lineSq f := by
    have hm : Measurable fun z : ℂ ↦
        ‖bargmann f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) :=
      (hd.continuous.measurable.eNorm.pow_const 2).mul (by fun_prop)
    have hfm := hf.aestronglyMeasurable
    have hprod : AEMeasurable (Function.uncurry fun x t : ℝ ↦
        ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(2 * Real.pi) * (t - x) ^ 2)))
        (volume.prod volume) :=
      (hfm.eNorm.comp_snd.pow_const 2).mul (by fun_prop)
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hm' : AEMeasurable (fun q : ℝ × ℝ ↦
        ‖bargmann f (Complex.measurableEquivRealProd.symm q)‖ₑ ^ 2 * ENNReal.ofReal
          (Real.exp (-(Real.pi * ‖Complex.measurableEquivRealProd.symm q‖ ^ 2))))
        (volume.prod volume) :=
      (hm.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable
    rw [fockSq, ← hmp.lintegral_comp hm, Measure.volume_eq_prod, lintegral_prod _ hm']
    have hx : ∀ x : ℝ, ∫⁻ y : ℝ, ‖bargmann f (Complex.measurableEquivRealProd.symm (x, y))‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(Real.pi *
            ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2))) =
        ENNReal.ofReal √2 *
          ∫⁻ t, ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(2 * Real.pi) * (t - x) ^ 2)) := by
      intro x
      have he : ∀ y : ℝ, Complex.measurableEquivRealProd.symm (x, y) = ⟨x, y⟩ := fun _ ↦ rfl
      simp_rw [he, enorm_bargmann_sq_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inner_gaussianShift hf]
    rw [lintegral_congr hx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap hprod, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop), mul_left_comm, sqrt_two_mul_lintegral_gaussian,
      mul_one]
  refine ⟨⟨hd, h ▸ ?_⟩, h⟩
  have := ENNReal.pow_lt_top (n := 2) hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast] at this
  simpa [lineSq] using this

/-- The Bargmann transform is linear on `L²(ℝ)`. -/
theorem bargmann_add_smul {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (a b : ℂ) :
    bargmann (fun t ↦ a * f t + b * g t) = fun z ↦ a * bargmann f z + b * bargmann g z := by
  funext z
  have h : ∫ t : ℝ, (a * f t + b * g t) *
        Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) =
      a * (∫ t : ℝ, f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2)) +
        b * ∫ t : ℝ, g t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_bargmann hf z).const_mul a) ((integrable_bargmann hg z).const_mul b)]
    exact integral_congr_ae (.of_forall fun t ↦ by ring)
  simp only [bargmann, h]
  ring

/-- The constant `(π / 2π)^{1/2}` of the Gaussian integrals. -/
private theorem cpow_half_pi_div :
    (Real.pi / -(-(2 * Real.pi)) : ℂ) ^ (1 / 2 : ℂ) = (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  have h1 : (Real.pi / -(-(2 * Real.pi)) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h1, Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
    Complex.ofReal_cpow (by positivity)]
  norm_num

/-- The Bargmann transform of `φ_z` is a multiple of the kernel `k_z`:
`B φ_z(w) = 2^{-1/4} e^{-iπxy} e^{-π|z|²/2} e^{π z̄ w}`. (The paper omits the factor.) -/
theorem bargmann_gaussianShift (z w : ℂ) :
    bargmann (gaussianShift z) w =
      ((2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℝ) *
        Complex.exp (-(Real.pi * Complex.I * z.re * z.im)) * fockKernel w z := by
  have hz : conj z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  have hpt : ∀ t : ℝ, gaussianShift z t * Complex.exp (2 * Real.pi * w * t - Real.pi * t ^ 2) =
      Complex.exp (-(2 * Real.pi) * t ^ 2 + 2 * Real.pi * (conj z + w) * t +
        -(Real.pi * z.re ^ 2)) := by
    intro t
    rw [gaussianShift, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hz]
    congr 1
    push_cast
    ring
  have hb : (-(2 * Real.pi) : ℂ).re < 0 := by
    simp [Real.pi_pos]
  have h2 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos]
    norm_num
  have hexp : Complex.exp (-(Real.pi * z.re ^ 2) -
        (2 * Real.pi * (conj z + w)) ^ 2 / (4 * -(2 * Real.pi))) *
        Complex.exp (-(Real.pi * w ^ 2 / 2)) =
      Complex.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) *
        Complex.exp (-(Real.pi * Complex.I * z.re * z.im)) * fockKernel w z := by
    rw [fockKernel, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hn : (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
      push_cast
      ring
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hn, hz]
    field_simp
    linear_combination (4 * (z.im : ℂ) ^ 2) * Complex.I_sq
  unfold bargmann
  simp_rw [hpt]
  rw [integral_cexp_quadratic hb, cpow_half_pi_div, Complex.ofReal_mul, Complex.ofReal_exp, ← h2]
  push_cast
  linear_combination ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) * hexp

/-- The Bargmann transform only depends on the class in `L²(ℝ)`. -/
private theorem bargmann_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    bargmann f = bargmann g := by
  funext z
  unfold bargmann
  rw [integral_congr_ae (h.mono fun t ht ↦ by rw [ht])]

/-- The coefficients of the Bargmann transform of a class of `L²(ℝ)` exist. -/
private theorem exists_ofL2_eq_bargmann (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ c, bargmann f = ofL2 c :=
  memFock_iff_exists_ofL2.1 (memFock_bargmann (Lp.memLp f)).1

/-- The coefficients of the Bargmann transform. -/
private noncomputable def bargmannCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  (exists_ofL2_eq_bargmann f).choose

private theorem ofL2_bargmannCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ofL2 (bargmannCoeff f) = bargmann f :=
  (exists_ofL2_eq_bargmann f).choose_spec.symm

private theorem bargmannCoeff_add_smul (f g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℂ) :
    bargmannCoeff (a • f + b • g) = a • bargmannCoeff f + b • bargmannCoeff g := by
  apply ofL2_injective
  have h : ⇑(a • f + b • g) =ᵐ[volume] fun t ↦ a * f t + b * g t := by
    filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
      with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  funext z
  rw [ofL2_bargmannCoeff, bargmann_congr_ae h,
    bargmann_add_smul (Lp.memLp f) (Lp.memLp g), ofL2_add, ofL2_smul, ofL2_smul,
    ofL2_bargmannCoeff, ofL2_bargmannCoeff]

private theorem norm_bargmannCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖bargmannCoeff f‖ = ‖f‖ := by
  have h : ENNReal.ofReal (‖bargmannCoeff f‖ ^ 2) = ‖f‖ₑ ^ 2 := by
    rw [← fockSq_ofL2, ofL2_bargmannCoeff, (memFock_bargmann (Lp.memLp f)).2, Lp.eNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
    simp [lineSq]
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  have h' : ‖bargmannCoeff f‖ₑ = ‖f‖ₑ :=
    ENNReal.rpow_left_injective (two_ne_zero' ℝ) (by simpa only [ENNReal.rpow_two] using h)
  rw [← toReal_eNorm, h', toReal_eNorm]

/-- The Bargmann transform as a linear isometry from `L²(ℝ)` to `ℓ²`. -/
private noncomputable def bargmannL2 :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun := bargmannCoeff
  map_add' f g := by simpa using bargmannCoeff_add_smul f g 1 1
  map_smul' a f := by simpa using bargmannCoeff_add_smul f 0 a 0
  norm_map' := norm_bargmannCoeff

private theorem ofL2_bargmannL2 {f : ℝ → ℂ} (hf : MemLp f 2) :
    ofL2 (bargmannL2 (hf.toLp f)) = bargmann f :=
  (ofL2_bargmannCoeff _).trans (bargmann_congr_ae hf.coeFn_toLp)

/-- Property (i): the Bargmann transform maps `L²(ℝ)` onto the Fock space. -/
theorem exists_bargmann_eq {F : ℂ → ℂ} (hF : MemFock F) :
    ∃ f : ℝ → ℂ, MemLp f 2 ∧ bargmann f = F := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hF
  have hclosed : IsClosed (LinearMap.range bargmannL2.toLinearMap : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    bargmannL2.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace (LinearMap.range bargmannL2.toLinearMap) := hclosed.completeSpace_coe
  have htop : LinearMap.range bargmannL2.toLinearMap = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro d hd
    apply ofL2_injective
    funext z
    set α : ℂ := ((2 : ℝ) ^ (-(1 / 4) : ℝ) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℝ) *
      Complex.exp (-(Real.pi * Complex.I * z.re * z.im)) with hα
    have hα0 : α ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)
    have hz : bargmannL2 ((memLp_gaussianShift z).toLp _) = α • kernelVec z := by
      apply ofL2_injective
      funext w
      rw [ofL2_bargmannL2, bargmann_gaussianShift, ofL2_smul, ← hα, ofL2, inner_kernelVec]
    have h0 := Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self bargmannL2.toLinearMap ((memLp_gaussianShift z).toLp _)) hd
    rw [LinearIsometry.coe_toLinearMap, hz, inner_smul_left] at h0
    have h1 : ofL2 d z = 0 :=
      (mul_eq_zero.1 h0).resolve_left ((_root_.map_ne_zero _).2 hα0)
    rw [h1, ofL2, inner_zero_right]
  have hc : c ∈ LinearMap.range bargmannL2.toLinearMap := htop ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := hc
  refine ⟨f, Lp.memLp f, ?_⟩
  rw [← hf]
  exact (ofL2_bargmannCoeff f).symm

/-- The polynomials `q_k` with `(d/dt)ᵏ e^{-2πt²} = q_k(t) e^{-2πt²}`. -/
private noncomputable def gaussPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => derivative (gaussPoly k) - C (4 * Real.pi) * X * gaussPoly k

private theorem hasDerivAt_gaussPoly (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (gaussPoly k).eval s * Real.exp (-(2 * Real.pi * s ^ 2)))
      ((gaussPoly (k + 1)).eval t * Real.exp (-(2 * Real.pi * t ^ 2))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi * s ^ 2)) (-(4 * Real.pi * t)) t := by
    refine ((hasDerivAt_pow 2 t).const_mul (2 * Real.pi)).fun_neg.congr_deriv ?_
    push_cast
    ring
  refine (((gaussPoly k).hasDerivAt t).mul h.exp).congr_deriv ?_
  simp only [gaussPoly, eval_sub, eval_mul, eval_C, eval_X]
  ring

private theorem iteratedDeriv_gaussian (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (-(2 * Real.pi * s ^ 2))) =
      fun t ↦ (gaussPoly k).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) := by
  induction k with
  | zero => simp [gaussPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t ↦ (hasDerivAt_gaussPoly k t).deriv

/-- The Hermite function `h_k` is a polynomial times `e^{-πt²}`. -/
private theorem hermiteFun_eq (k : ℕ) (t : ℝ) :
    hermiteFun k t =
      ((-1) ^ k * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi) ^ k * √(Real.pi ^ k / k.factorial) *
        ((gaussPoly k).eval t * Real.exp (-(Real.pi * t ^ 2))) : ℝ) := by
  have h : Real.exp (Real.pi * t ^ 2) * Real.exp (-(2 * Real.pi * t ^ 2)) =
      Real.exp (-(Real.pi * t ^ 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hermiteFun, iteratedDeriv_gaussian, ← h]
  congr 1
  ring

/-- A polynomial grows at most exponentially. -/
private theorem abs_eval_le_exp (p : ℝ[X]) (t : ℝ) :
    |p.eval t| ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) *
      Real.exp (p.natDegree * |t|) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |t| ^ i ≤ Real.exp |t| ^ i := by
        gcongr
        linarith [Real.add_one_le_exp |t|]
    _ = Real.exp (i * |t|) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (p.natDegree * |t|) := by
        gcongr
        exact Finset.mem_range_succ_iff.1 hi

/-- A polynomial times a Gaussian is in `L²(ℝ)`. -/
private theorem memLp_eval_mul_exp (p : ℝ[X]) :
    MemLp (fun t : ℝ ↦ p.eval t * Real.exp (-(Real.pi * t ^ 2))) 2 := by
  refine ((memLp_exp_abs p.natDegree).const_mul
    (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|)).mono
    (by fun_prop) (.of_forall fun t ↦ ?_)
  have h : Real.exp (p.natDegree * |t| - Real.pi * t ^ 2) =
      Real.exp (p.natDegree * |t|) * Real.exp (-(Real.pi * t ^ 2)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [h, ← mul_assoc, norm_mul, norm_mul (_ * _), Real.norm_eq_abs (p.eval t)]
  exact mul_le_mul_of_nonneg_right ((abs_eval_le_exp p t).trans (Real.le_norm_self _))
    (norm_nonneg _)

/-- The Hermite functions are in `L²(ℝ)`. -/
theorem memLp_hermiteFun (k : ℕ) : MemLp (hermiteFun k) 2 := by
  refine (((memLp_eval_mul_exp (gaussPoly k)).const_mul
    ((-1) ^ k * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi) ^ k *
      √(Real.pi ^ k / k.factorial))).ofReal (K := ℂ)).ae_eq (.of_forall fun t ↦ ?_)
  rw [hermiteFun_eq]
  rfl

private theorem integrable_gaussPoly_mul_cexp (p : ℝ[X]) (z : ℂ) :
    Integrable fun t : ℝ ↦ ((p.eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * z * t) := by
  have h : MemLp (fun t : ℝ ↦ Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2)) 2 := by
    refine (memLp_exp_abs (2 * Real.pi * ‖z‖)).mono (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_cexp_bargmann_le le_rfl t
  refine (((memLp_eval_mul_exp p).ofReal (K := ℂ)).integrable_mul h).congr
    (.of_forall fun t ↦ ?_)
  have he : Complex.exp (-(Real.pi * t ^ 2)) *
      Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) =
        Complex.exp (-(2 * Real.pi * t ^ 2)) * Complex.exp (2 * Real.pi * z * t) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  change ((p.eval t * Real.exp (-(Real.pi * t ^ 2)) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) = _
  push_cast
  linear_combination ((p.eval t : ℝ) : ℂ) * he

/-- The case `k = 0` of the integrations by parts: a Gaussian integral. -/
private theorem integral_gaussian_mul_cexp (z : ℂ) :
    ∫ t : ℝ, (((gaussPoly 0).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * z * t) =
      (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * Complex.exp (Real.pi * z ^ 2 / 2) := by
  have hb : (-(2 * Real.pi) : ℂ).re < 0 := by
    simp [Real.pi_pos]
  have hpt : ∀ t : ℝ, (((gaussPoly 0).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * z * t) =
        Complex.exp (-(2 * Real.pi) * t ^ 2 + 2 * Real.pi * z * t + 0) := by
    intro t
    simp only [gaussPoly, eval_one, one_mul, add_zero, Complex.ofReal_exp]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp_rw [hpt]
  rw [integral_cexp_quadratic hb, cpow_half_pi_div]
  congr 2
  field_simp
  ring

/-- The `k` integrations by parts. -/
private theorem integral_gaussPoly_mul_cexp (z : ℂ) (k : ℕ) :
    ∫ t : ℝ, (((gaussPoly k).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * z * t) =
      (-(2 * Real.pi * z)) ^ k *
        ((((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * Complex.exp (Real.pi * z ^ 2 / 2)) := by
  induction k with
  | zero => rw [integral_gaussian_mul_cexp, pow_zero, one_mul]
  | succ k ih =>
    have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * z * s))
        (Complex.exp (2 * Real.pi * z * t) * (2 * Real.pi * z)) t := by
      intro t
      have h := ((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * z : ℂ)).cexp
      simpa using h
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun s : ℝ ↦ Complex.exp (2 * Real.pi * z * s))
      (v := fun s : ℝ ↦ (((gaussPoly k).eval s * Real.exp (-(2 * Real.pi * s ^ 2)) : ℝ) : ℂ))
      (fun t _ ↦ hu t) (fun t _ ↦ (hasDerivAt_gaussPoly k t).ofReal_comp)
      ((integrable_gaussPoly_mul_cexp (gaussPoly (k + 1)) z).congr
        (.of_forall fun t ↦ mul_comm _ _))
      (((integrable_gaussPoly_mul_cexp (gaussPoly k) z).const_mul (2 * Real.pi * z)).congr
        (.of_forall fun t ↦ by simp only [Pi.mul_apply]; ring))
      ((integrable_gaussPoly_mul_cexp (gaussPoly k) z).congr (.of_forall fun t ↦ mul_comm _ _))
    calc _ = ∫ t : ℝ, Complex.exp (2 * Real.pi * z * t) *
          (((gaussPoly (k + 1)).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) :=
          integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
      _ = -(2 * Real.pi * z) * ∫ t : ℝ,
          (((gaussPoly k).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * z * t) := by
          rw [h, neg_mul, ← integral_const_mul]
          exact congrArg _ (integral_congr_ae (.of_forall fun t ↦ by ring))
      _ = _ := by
          rw [ih]
          ring

/-- Property (iii): the Bargmann transform maps the Hermite function `h_k` to `e_k`. -/
theorem bargmann_hermiteFun (k : ℕ) : bargmann (hermiteFun k) = monomialFock k := by
  funext z
  set c : ℝ := (-1) ^ k * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi) ^ k *
    √(Real.pi ^ k / k.factorial) with hc
  have hpt : ∀ t : ℝ, hermiteFun k t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) =
      (c : ℂ) * ((((gaussPoly k).eval t * Real.exp (-(2 * Real.pi * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * z * t)) := by
    intro t
    have he : Complex.exp (-(Real.pi * t ^ 2)) *
        Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2) =
          Complex.exp (-(2 * Real.pi * t ^ 2)) * Complex.exp (2 * Real.pi * z * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      ring_nf
    rw [hermiteFun_eq, ← hc]
    push_cast
    linear_combination ((c : ℂ) * ((gaussPoly k).eval t : ℝ)) * he
  set a : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) with ha
  set b : ℂ := (((2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) with hb
  set r : ℂ := ((√(Real.pi ^ k / k.factorial) : ℝ) : ℂ) with hr
  have h2 : a * a * b = 1 := by
    rw [ha, hb, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    norm_num
  have hcz : (c : ℂ) * (-(2 * Real.pi * z)) ^ k = a * r * z ^ k := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow]
      simp
    rw [neg_pow (2 * Real.pi * z : ℂ), mul_pow (2 * (Real.pi : ℂ)), hc]
    push_cast
    rw [← ha, ← hr]
    field_simp
    linear_combination (a * r * z ^ k) * hsign
  have he : Complex.exp (Real.pi * z ^ 2 / 2) * Complex.exp (-(Real.pi * z ^ 2 / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold bargmann monomialFock
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussPoly_mul_cexp, ← ha, ← hb, ← hr]
  linear_combination (a * b * (Complex.exp (Real.pi * z ^ 2 / 2) *
      Complex.exp (-(Real.pi * z ^ 2 / 2)))) * hcz +
    (a * a * b * r * z ^ k) * he + (r * z ^ k) * h2

/-- The Hermite functions are orthonormal; in particular `‖h_k‖ = 1`. -/
theorem integral_hermiteFun_mul_conj (j k : ℕ) :
    ∫ t, hermiteFun j t * conj (hermiteFun k t) = if j = k then 1 else 0 := by
  have hsingle : ∀ i : ℕ, bargmannL2 ((memLp_hermiteFun i).toLp _) = lp.single 2 i (1 : ℂ) := by
    intro i
    apply ofL2_injective
    funext z
    rw [ofL2_bargmannL2, bargmann_hermiteFun, ofL2, lp.inner_single_right, kernelVec_apply]
    simp
  have h : inner ℂ ((memLp_hermiteFun k).toLp _) ((memLp_hermiteFun j).toLp _) =
      ∫ t, hermiteFun j t * conj (hermiteFun k t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_hermiteFun j).coeFn_toLp, (memLp_hermiteFun k).coeFn_toLp] with t hj hk
    rw [hj, hk, RCLike.inner_apply]
  rw [← h, ← bargmannL2.inner_map_map, hsingle, hsingle, lp.inner_single_left,
    lp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk, Ne.symm hjk]

/-- The first Hermite function is the normalized Gaussian: `φ = 2^{-1/4} h_0`. -/
theorem hermiteFun_zero (t : ℝ) :
    hermiteFun 0 t = ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * t ^ 2)) : ℝ) := by
  rw [hermiteFun_eq]
  simp [gaussPoly]

end MZFock

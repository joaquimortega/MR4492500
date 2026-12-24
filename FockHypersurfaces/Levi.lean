/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# Calculus of the Levi form and sub-mean value inequalities

See `blueprint/M01_Levi.md`.

## Implementation notes

* The sub-mean value inequality on circles does not use a maximum principle for the radial average.
  Instead the circle mean `m(r)` is differentiated under the integral: `(r m'(r))' = r ∫ Δu ≥ 0`,
  so `m` increases on `[0, 1]`.
* Holomorphic functions of several variables are analytic by
  `DifferentiableOn.analyticOnNhd_of_finiteDimensional` of Tau Ceti.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The Levi form of `Defs` is the diagonal of the Levi form of Tau Ceti. -/
theorem levi_eq_re_leviForm (u : Cn n → ℝ) (z v : Cn n) :
    levi u z v = (TauCeti.leviForm u z v v).re := by
  simp [levi]

/-- The Levi form is additive on `C²` functions. -/
theorem levi_add {u w : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z)
    (v : Cn n) : levi (fun x ↦ u x + w x) z v = levi u z v + levi w z v := by
  rw [levi_eq_re_leviForm, levi_eq_re_leviForm, levi_eq_re_leviForm,
    show (fun x ↦ u x + w x) = u + w from rfl, TauCeti.leviForm_add hu hw]
  simp

/-- The Levi form commutes with multiplication by a real constant. -/
theorem levi_const_mul (a : ℝ) {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (v : Cn n) :
    levi (fun x ↦ a * u x) z v = a * levi u z v := by
  have h0 : iteratedDeriv 2 (fun y : ℝ ↦ a * y) (u z) = 0 := by
    rw [iteratedDeriv_eq_iterate]
    simp
  have hm : ContDiffAt ℝ 2 (fun y : ℝ ↦ a * y) (u z) := contDiffAt_const.mul contDiffAt_id
  rw [levi_eq_re_leviForm, levi_eq_re_leviForm, show (fun x ↦ a * u x) = (fun y ↦ a * y) ∘ u
    from rfl, TauCeti.leviForm_scalar_comp_apply hm hu, h0]
  simp

/-- The Levi form is quadratic in the direction: `levi u z (c • v) = ‖c‖² levi u z v`. -/
theorem levi_smul {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (c : ℂ) (v : Cn n) :
    levi u z (c • v) = ‖c‖ ^ 2 * levi u z v := by
  rw [levi_eq_re_leviForm, levi_eq_re_leviForm]
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul]
  rw [TauCeti.leviForm_apply_self hu]
  simp only [smul_eq_mul, ← mul_assoc]
  rw [Complex.mul_conj']
  norm_cast

private theorem fderiv_fderiv_norm_sub_sq (a z x y : Cn n) :
    fderiv ℝ (fderiv ℝ fun x : Cn n ↦ ‖x - a‖ ^ 2) z x y = 2 * inner ℝ x y := by
  have h1 : fderiv ℝ (fun x : Cn n ↦ ‖x - a‖ ^ 2) = fun x ↦ 2 • innerSL ℝ (x - a) := by
    ext1 x
    exact (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq).fderiv
  have h2 := (((innerSL ℝ (E := Cn n)).hasFDerivAt (x := z - a)).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a)).const_smul (2 : ℕ)
  have h3 : HasFDerivAt (fun x : Cn n ↦ 2 • innerSL ℝ (x - a)) _ z := h2
  rw [h1, h3.fderiv]
  exact two_nsmul _ |>.trans (two_mul _).symm

/-- The Levi form of `‖x - a‖²` is `‖v‖²`. -/
theorem levi_norm_sub_sq (a z v : Cn n) : levi (fun x ↦ ‖x - a‖ ^ 2) z v = ‖v‖ ^ 2 := by
  rw [levi, fderiv_fderiv_norm_sub_sq, fderiv_fderiv_norm_sub_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_smul, norm_I, one_mul]
  ring

/-- Chain rule for the Levi form under composition with a holomorphic map. -/
theorem levi_comp_analyticAt {k : ℕ} {u : Cn n → ℝ} {h : Cn k → Cn n} {x : Cn k}
    (hu : ContDiffAt ℝ 2 u (h x)) (hh : AnalyticAt ℂ h x) (v : Cn k) :
    levi (fun y ↦ u (h y)) x v = levi u (h x) (fderiv ℂ h x v) := by
  rw [levi_eq_re_leviForm, levi_eq_re_leviForm, show (fun y ↦ u (h y)) = u ∘ h from rfl,
    TauCeti.leviForm_comp_apply hu hh.contDiffAt]

/-- The real part of a holomorphic function has vanishing Levi form. -/
theorem levi_re_eq_zero {H : Cn n → ℂ} {z : Cn n} (hH : AnalyticAt ℂ H z) (v : Cn n) :
    levi (fun x ↦ (H x).re) z v = 0 := by
  rw [levi_eq_re_leviForm, TauCeti.leviForm_re_eq_zero hH.contDiffAt]
  simp

/-- `log |F|` has vanishing Levi form where the holomorphic function `F` is not zero. -/
theorem levi_log_norm_eq_zero {F : Cn n → ℂ} {z : Cn n} (hF : AnalyticAt ℂ F z) (h0 : F z ≠ 0)
    (v : Cn n) : levi (fun x ↦ Real.log ‖F x‖) z v = 0 := by
  have : (fun x ↦ Real.log ‖F x‖) = (2⁻¹ : ℝ) • fun x ↦ Real.log (‖F x‖ ^ 2) := by
    ext x
    simp [Real.log_pow]
  rw [levi_eq_re_leviForm, this, TauCeti.leviForm_smul,
    TauCeti.leviForm_log_norm_sq_eq_zero hF.contDiffAt h0]
  simp

private theorem contDiff_half_log {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (fun w : ℂ ↦ Real.log (‖w‖ ^ 2 + δ ^ 2) / 2) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).log fun w ↦ by positivity).div_const _

private theorem re_leviForm_half_log_nonneg {δ : ℝ} (hδ : 0 < δ) (w a : ℂ) :
    0 ≤ (TauCeti.leviForm (fun w : ℂ ↦ Real.log (‖w‖ ^ 2 + δ ^ 2) / 2) w a a).re := by
  have hN : ∀ y : ℂ, ‖y‖ ^ 2 + δ ^ 2 ≠ 0 := fun y ↦ by positivity
  have hsq : ∀ y : ℂ, HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2 + δ ^ 2) (2 • innerSL ℝ y) y := fun y ↦ by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).add_const (δ ^ 2)
  have h1 : fderiv ℝ (fun w : ℂ ↦ Real.log (‖w‖ ^ 2 + δ ^ 2) / 2)
      = fun y ↦ (‖y‖ ^ 2 + δ ^ 2)⁻¹ • innerSL ℝ y := by
    ext1 y
    refine HasFDerivAt.fderiv ?_
    have := ((hsq y).log (hN y)).mul_const (2⁻¹ : ℝ)
    simp only [← div_eq_mul_inv] at this
    refine this.congr_fderiv ?_
    ext h
    simp
    ring
  have hinv := (hasDerivAt_inv (hN w)).comp_hasFDerivAt w (hsq w)
  have h2 := hinv.smul (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt
  have h3 : ∀ h : ℂ, fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ Real.log (‖w‖ ^ 2 + δ ^ 2) / 2)) w h h
      = (‖w‖ ^ 2 + δ ^ 2)⁻¹ * ‖h‖ ^ 2
        - 2 * ((‖w‖ ^ 2 + δ ^ 2)⁻¹) ^ 2 * (inner ℝ w h) ^ 2 := by
    intro h
    have h2' : HasFDerivAt (fun y : ℂ ↦ (‖y‖ ^ 2 + δ ^ 2)⁻¹ • innerSL ℝ y) _ w := h2
    rw [h1, h2'.fderiv]
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, nsmul_eq_mul, inv_pow]
    have hi : ∀ x y : ℂ, (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) x y = inner ℝ x y := fun _ _ ↦ rfl
    simp only [hi, real_inner_self_eq_norm_sq]
    push_cast
    ring
  have h4 : (inner ℝ w a) ^ 2 + (inner ℝ w (I • a)) ^ 2 = ‖w‖ ^ 2 * ‖a‖ ^ 2 := by
    simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply, smul_eq_mul, mul_re, mul_im,
      conj_re, conj_im, I_re, I_im]
    ring
  rw [TauCeti.re_leviForm_apply, h3, h3, norm_smul, norm_I, one_mul]
  have key : (‖w‖ ^ 2 + δ ^ 2)⁻¹ * ‖a‖ ^ 2
        - 2 * ((‖w‖ ^ 2 + δ ^ 2)⁻¹) ^ 2 * (inner ℝ w a) ^ 2
      + ((‖w‖ ^ 2 + δ ^ 2)⁻¹ * ‖a‖ ^ 2
        - 2 * ((‖w‖ ^ 2 + δ ^ 2)⁻¹) ^ 2 * (inner ℝ w (I • a)) ^ 2)
      = 2 * δ ^ 2 * ‖a‖ ^ 2 * ((‖w‖ ^ 2 + δ ^ 2)⁻¹) ^ 2 := by
    have := hN w
    field_simp
    linear_combination (-2) * h4
  rw [key]
  positivity

/-- The smooth regularisations `½ log (|F|² + δ²)` of `log |F|` are plurisubharmonic. -/
theorem levi_half_log_nonneg {F : Cn n → ℂ} {z : Cn n} (hF : AnalyticAt ℂ F z) {δ : ℝ}
    (hδ : 0 < δ) (v : Cn n) : 0 ≤ levi (fun x ↦ Real.log (‖F x‖ ^ 2 + δ ^ 2) / 2) z v := by
  rw [levi_eq_re_leviForm, show (fun x ↦ Real.log (‖F x‖ ^ 2 + δ ^ 2) / 2)
      = (fun w : ℂ ↦ Real.log (‖w‖ ^ 2 + δ ^ 2) / 2) ∘ F from rfl,
    TauCeti.leviForm_comp_apply (contDiff_half_log hδ).contDiffAt hF.contDiffAt]
  exact re_leviForm_half_log_nonneg hδ _ _

/-- The exponential of a function with nonnegative Levi form has nonnegative Levi form. -/
theorem levi_exp_nonneg {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) {v : Cn n}
    (h : 0 ≤ levi u z v) : 0 ≤ levi (fun x ↦ Real.exp (u x)) z v := by
  rw [levi_eq_re_leviForm] at h ⊢
  have := TauCeti.le_re_leviForm_scalar_comp_apply_self (f := u) (x := z) (φ := Real.exp)
    Real.contDiff_exp.contDiffAt hu (by rw [iteratedDeriv_eq_iterate]; simp [Real.exp_nonneg]) v
  rw [Real.deriv_exp] at this
  exact le_trans (mul_nonneg (Real.exp_nonneg _) h) this

/-- At a local maximum the Levi form is `≤ 0`. -/
theorem levi_nonpos_of_isLocalMax {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (h : IsLocalMax u z) (v : Cn n) : levi u z v ≤ 0 := by
  rw [levi_eq_re_leviForm]
  exact TauCeti.re_leviForm_nonpos_of_isLocalMax hu h v

private theorem exists_smooth_eq_one_nhds {U K : Set (Cn n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ ψ : Cn n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ ∀ᶠ x in 𝓝ˢ K, ψ x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hd : Disjoint (interior (cthickening δ K))ᶜ K := by
    refine disjoint_compl_left_iff_subset.2 ?_
    exact (self_subset_thickening hδ K).trans
      (interior_maximal (thickening_subset_cthickening δ K) isOpen_thickening)
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (Cn n)) (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl
    hK.isClosed hd
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    by_contra h
    exact hx (hf0.self_of_nhdsSet x fun h' ↦ h (interior_subset h'))
  exact ⟨f, f.contMDiff.contDiff, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hδU, hf1⟩

/-- The Levi form of `χ` vanishes off the topological support of `χ`. -/
theorem levi_eq_zero_of_notMem_tsupport {χ : Cn n → ℝ} {z v : Cn n} (hz : z ∉ tsupport χ) :
    levi χ z v = 0 := by
  have h : χ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  simp [levi, h.fderiv.fderiv_eq]

/-- The Levi form of a compactly supported function has compact support. -/
theorem hasCompactSupport_levi_apply {χ : Cn n → ℝ} (hχ : HasCompactSupport χ) (v : Cn n) :
    HasCompactSupport fun z ↦ levi χ z v :=
  .intro hχ fun _ ↦ levi_eq_zero_of_notMem_tsupport

private theorem continuous_fderiv_fderiv_apply {f : Cn n → ℝ} (hf : ContDiff ℝ 2 f)
    (a b : Cn n) : Continuous fun z ↦ fderiv ℝ (fderiv ℝ f) z a b :=
  (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

/-- The Levi form of a `C²` function depends continuously on the point. -/
theorem continuous_levi {f : Cn n → ℝ} (hf : ContDiff ℝ 2 f) (v : Cn n) :
    Continuous fun z ↦ levi f z v :=
  ((continuous_fderiv_fderiv_apply hf v v).add
    (continuous_fderiv_fderiv_apply hf (I • v) (I • v))).div_const 4

/-- Two integrations by parts in the direction `a`. -/
private theorem integral_mul_fderiv_fderiv {w χ : Cn n → ℝ} (hw : ContDiff ℝ 2 w)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (a : Cn n) :
    ∫ z, w z * fderiv ℝ (fderiv ℝ χ) z a a = ∫ z, fderiv ℝ (fderiv ℝ w) z a a * χ z := by
  have hD : ∀ f : Cn n → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z a) ∧
      ∀ z, fderiv ℝ (fun y ↦ fderiv ℝ f y a) z a = fderiv ℝ (fderiv ℝ f) z a a := by
    intro f hf
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    refine ⟨h1.clm_apply contDiff_const, fun z ↦ ?_⟩
    rw [fderiv_clm_apply (h1.differentiable one_ne_zero z) (differentiableAt_const _)]
    simp
  obtain ⟨hw1, hw2⟩ := hD w hw
  obtain ⟨hχ1, hχ2⟩ := hD χ hχ
  have hwd := hw.differentiable two_ne_zero
  have hχd := hχ.differentiable two_ne_zero
  have hcχ : HasCompactSupport (fun z ↦ fderiv ℝ χ z a) := hc.fderiv_apply ℝ a
  have hccχ : HasCompactSupport (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ χ y a) z a) :=
    hcχ.fderiv_apply ℝ a
  have A : ∫ z, w z * fderiv ℝ (fun y ↦ fderiv ℝ χ y a) z a
      = -∫ z, fderiv ℝ w z a * fderiv ℝ χ z a :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hw1.continuous.mul hχ1.continuous).integrable_of_hasCompactSupport hcχ.mul_left)
      ((hw.continuous.mul ((hχ1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hccχ.mul_left)
      ((hw.continuous.mul hχ1.continuous).integrable_of_hasCompactSupport hcχ.mul_left)
      (fun z _ ↦ hwd z) (fun z _ ↦ hχ1.differentiable one_ne_zero z)
  have B : ∫ z, fderiv ℝ w z a * fderiv ℝ χ z a
      = -∫ z, fderiv ℝ (fun y ↦ fderiv ℝ w y a) z a * χ z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      ((hw1.continuous.mul hχ1.continuous).integrable_of_hasCompactSupport hcχ.mul_left)
      ((hw1.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun z _ ↦ hw1.differentiable one_ne_zero z) (fun z _ ↦ hχd z)
  rw [B, neg_neg] at A
  simpa only [hw2, hχ2] using A

/-- Integration by parts for the operator `∂ᵥ∂̄ᵥ`. -/
theorem integral_mul_levi {U : Set (Cn n)} (hU : IsOpen U) {u χ : Cn n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hχ : IsTest U χ) (v : Cn n) :
    ∫ z, u z * levi χ z v = ∫ z, levi u z v * χ z := by
  obtain ⟨ψ, hψ, -, hψU, hψ1⟩ := exists_smooth_eq_one_nhds hU hχ.hasCompactSupport
    hχ.tsupport_subset
  have hw : ContDiff ℝ 2 (fun x ↦ ψ x * u x) := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact (hψ.of_le (by norm_cast)).contDiffAt.mul
        (hu.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hx (hψU h))] with y hy
      simp [hy]
  have heq : ∀ x ∈ tsupport χ, (fun y ↦ ψ y * u y) =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [hψ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]
  have h1 : ∀ z, u z * levi χ z v = ψ z * u z * levi χ z v := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · rw [(heq z hz).eq_of_nhds]
    · simp [levi_eq_zero_of_notMem_tsupport hz]
  have h2 : ∀ z, levi u z v * χ z = levi (fun x ↦ ψ x * u x) z v * χ z := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · simp only [levi, (heq z hz).fderiv.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [h1, h2]
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by norm_cast)
  have key := integral_mul_fderiv_fderiv hw hχ2 hχ.hasCompactSupport
  have hint : ∀ a : Cn n,
      Integrable (fun z ↦ ψ z * u z * fderiv ℝ (fderiv ℝ χ) z a a) ∧
      Integrable (fun z ↦ fderiv ℝ (fderiv ℝ fun x ↦ ψ x * u x) z a a * χ z) := by
    intro a
    refine ⟨?_, ?_⟩
    · refine (hw.continuous.mul (continuous_fderiv_fderiv_apply hχ2 a a))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
      exact ((hχ.hasCompactSupport.fderiv ℝ).fderiv ℝ).comp_left
        (g := fun L : Cn n →L[ℝ] Cn n →L[ℝ] ℝ ↦ L a a) rfl
    · exact ((continuous_fderiv_fderiv_apply hw a a).mul hχ2.continuous)
        |>.integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_left
  simp only [levi, mul_div_assoc', div_mul_eq_mul_div, mul_add, add_mul]
  rw [integral_div, integral_div, integral_add (hint v).1 (hint (I • v)).1,
    integral_add (hint v).2 (hint (I • v)).2, key v, key (I • v)]

private theorem fderiv_fderiv_comp_line {u : Cn n → ℝ} {z v : Cn n} {t : ℂ}
    (hu : ContDiffAt ℝ 2 u (z + t • v)) (a b : ℂ) :
    fderiv ℝ (fderiv ℝ fun s : ℂ ↦ u (z + s • v)) t a b
      = fderiv ℝ (fderiv ℝ u) (z + t • v) (a • v) (b • v) := by
  set L : ℂ →L[ℝ] Cn n := (ContinuousLinearMap.id ℝ ℂ).smulRight v with hL
  have hline : ∀ s : ℂ, HasFDerivAt (fun s : ℂ ↦ z + s • v) L s := fun s ↦
    (L.hasFDerivAt.const_add z)
  have hcont : ContinuousAt (fun s : ℂ ↦ z + s • v) t := (hline t).continuousAt
  have hev : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun s : ℂ ↦ u (z + s • v)) s
      = (fderiv ℝ u (z + s • v)).comp L := by
    filter_upwards [hcont.eventually (hu.eventually (by simp))] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp s (hline s)).fderiv
  have h1 : HasFDerivAt (fun s : ℂ ↦ fderiv ℝ u (z + s • v))
      ((fderiv ℝ (fderiv ℝ u) (z + t • v)).comp L) t :=
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp t
      (hline t)
  have h2 := h1.clm_comp (hasFDerivAt_const L t)
  rw [Filter.EventuallyEq.fderiv_eq hev, h2.fderiv]
  simp [hL]

private theorem hasDerivAt_circle_integral {r a b : ℝ} (hr : r ∈ Ioo a b) {G G' : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ioo a b ×ˢ univ))
    (hG' : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Ioo a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ θ, HasDerivAt (fun s ↦ G s θ) (G' s θ) s) :
    HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G s θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, G' r θ) r := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_Ioo r hr
  have hsub : closedBall r (ε / 2) ⊆ Ioo a b :=
    (closedBall_subset_ball (by linarith)).trans hεs
  have hslice : ∀ H : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ioo a b ×ˢ univ) →
      ∀ s ∈ Ioo a b, Continuous (H s) := fun H hH s hs ↦
    hH.comp_continuous (Continuous.prodMk_right s) fun θ ↦ ⟨hs, mem_univ _⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r (ε / 2)).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (hG'.mono (prod_mono hsub (subset_univ _)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (bound := fun _ ↦ C) (ball_mem_nhds r (half_pos hε)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (hslice G hG s hs).aestronglyMeasurable
  · exact (hslice G hG r hr).intervalIntegrable _ _
  · exact (hslice G' hG' r hr).aestronglyMeasurable
  · exact .of_forall fun θ hθ s hs ↦
      hC (s, θ) ⟨ball_subset_closedBall hs, uIoc_subset_uIcc hθ⟩
  · exact .of_forall fun θ _ s hs ↦ hd s (hsub (ball_subset_closedBall hs)) θ

private theorem clm_rotate (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    B (cexp (θ * I)) (cexp (θ * I)) + B (I * cexp (θ * I)) (I * cexp (θ * I))
      = B 1 1 + B I I := by
  have h1 : cexp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    rw [exp_mul_I]
    simp [real_smul, ofReal_cos, ofReal_sin]
  have h2 : I * cexp (θ * I) = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • I := by
    rw [h1]
    simp only [real_smul, mul_add, mul_one, ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * I_mul_I
  rw [h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (B 1 1 + B I I) * Real.cos_sq_add_sin_sq θ

private theorem le_of_circle_means {w : ℂ → ℝ} {ρ : ℝ} (hρ : 1 < ρ) {m1 m2 : ℝ → ℝ}
    (hm : ∀ r ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I))) (m1 r) r)
    (hm1 : ∀ r ∈ Ioo (-ρ) ρ, HasDerivAt m1 (m2 r) r)
    (hflux : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ m1 r + r * m2 r) :
    2 * Real.pi * w 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, w (cexp (θ * I)) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ρ) ρ := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrm : MonotoneOn (fun r ↦ r * m1 r) (Icc 0 1) := by
    have hD : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ r * m1 r) (m1 r + r * m2 r) r :=
      fun r hr ↦ ((hasDerivAt_id' r).mul (hm1 r (hsub hr))).congr_deriv (by rw [one_mul])
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hD r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ hflux r (interior_subset hr))
  have hmono : MonotoneOn
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I))) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := m1) (convex_Icc 0 1)
      (fun r hr ↦ (hm r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hm r (hsub (interior_subset hr))).hasDerivWithinAt) (fun r hr ↦ ?_)
    rw [interior_Icc] at hr
    have h0 := hrm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hr) hr.1.le
    simp only [zero_mul] at h0
    exact nonneg_of_mul_nonneg_right h0 hr.1
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa using h01

private theorem norm_smul_cexp_lt {ρ r θ : ℝ} (hr : r ∈ Ioo (-ρ) ρ) :
    r • cexp (θ * I) ∈ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff, norm_smul, norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_lt]
  exact hr

private theorem hasDerivAt_cexp_mul_I (θ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ cexp (θ * I)) (I * cexp (θ * I)) θ := by
  have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  simpa [mul_comm] using this

/-- The flux identity: `(r m'(r))' = r ∫ Δw ≥ 0` for the circle means `m` of `w`. -/
private theorem circle_flux_nonneg {w : ℂ → ℝ} {ρ r : ℝ} (hr : r ∈ Ioo (-ρ) ρ) (h0 : 0 ≤ r)
    (hw1 : ContDiffOn ℝ 1 (fderiv ℝ w) (ball 0 ρ))
    (hlap : ∀ θ : ℝ, 0 ≤ fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) 1 1
      + fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) I I) :
    0 ≤ (∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
      + r * ∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)) := by
  have hin : ∀ θ : ℝ, r • cexp (θ * I) ∈ ball (0 : ℂ) ρ := fun θ ↦ norm_smul_cexp_lt hr
  have hec : Continuous fun θ : ℝ ↦ cexp (θ * I) := by fun_prop
  have kI : Continuous fun θ : ℝ ↦ I * cexp (θ * I) := continuous_const.mul hec
  have k1 : Continuous fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) :=
    hw1.continuousOn.comp_continuous (by fun_prop) hin
  have k2 : Continuous fun θ : ℝ ↦ fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) :=
    (hw1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous (by fun_prop) hin
  have i1 : Continuous fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)) :=
    k1.clm_apply hec
  have i2 : Continuous fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)) :=
    (k2.clm_apply hec).clm_apply hec
  have i3 : Continuous fun θ : ℝ ↦
      fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I)) :=
    (k2.clm_apply kI).clm_apply kI
  have hθ : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)) (I * cexp (θ * I)))
      (r * fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I))
        - fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) θ := by
    intro θ
    have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)))
        (r • cexp (θ * I)) :=
      ((hw1.contDiffAt (isOpen_ball.mem_nhds (hin θ))).differentiableAt one_ne_zero).hasFDerivAt
    have hA : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ w (r • cexp (θ * I)))
        (fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (r • (I * cexp (θ * I)))) θ :=
      hd.comp_hasDerivAt (f := fun θ : ℝ ↦ r • cexp (θ * I)) θ
        ((hasDerivAt_cexp_mul_I θ).const_smul r)
    refine (hA.clm_apply ((hasDerivAt_cexp_mul_I θ).const_mul I)).congr_deriv ?_
    have hII : I * (I * cexp (θ * I)) = -cexp (θ * I) := by
      rw [← mul_assoc, I_mul_I, neg_one_mul]
    rw [hII, map_neg, map_smul, smul_apply, smul_eq_mul, sub_eq_add_neg]
  have hper : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (r * fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (I * cexp (θ * I)) (I * cexp (θ * I))
        - fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hθ θ)
      (((i3.const_mul r).sub i1).intervalIntegrable _ _)]
    have h2π : cexp ((2 * Real.pi : ℝ) * I) = cexp ((0 : ℝ) * I) := by
      simp [exp_two_pi_mul_I]
    rw [h2π, sub_self]
  rw [intervalIntegral.integral_sub ((i3.const_mul r).intervalIntegrable 0 (2 * Real.pi))
    (i1.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const_mul,
    sub_eq_zero] at hper
  rw [← hper, ← mul_add, ← intervalIntegral.integral_add (i3.intervalIntegrable _ _)
    (i2.intervalIntegrable _ _)]
  refine mul_nonneg h0 (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_)
  rw [add_comm, clm_rotate]
  exact hlap θ

/-- A `C²` function on a neighbourhood of the closed unit disc with nonnegative Laplacian is at
the centre at most its mean on the unit circle. -/
private theorem circle_mean_le {w : ℂ → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hw : ContDiffOn ℝ 2 w (ball 0 ρ))
    (hlap : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I) :
    2 * Real.pi * w 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, w (cexp (θ * I)) := by
  have hw1 : ContDiffOn ℝ 1 (fderiv ℝ w) (ball 0 ρ) :=
    hw.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ)
      (ball 0 ρ) := fun p hp ↦ norm_smul_cexp_lt hp.1
  have hpc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 • cexp (p.2 * I)).continuousOn
  have hec : ContinuousOn (fun p : ℝ × ℝ ↦ cexp (p.2 * I)) (Ioo (-ρ) ρ ×ˢ univ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (p.2 * I)).continuousOn
  have hray : ∀ (θ s : ℝ), HasDerivAt (fun s : ℝ ↦ s • cexp (θ * I)) (cexp (θ * I)) s :=
    fun θ s ↦ by simpa using (hasDerivAt_id s).smul_const (cexp (θ * I))
  have hC0 : ContinuousOn (fun p : ℝ × ℝ ↦ w (p.1 • cexp (p.2 * I)))
      (Ioo (-ρ) ρ ×ˢ univ) := hw.continuousOn.comp hpc hmaps
  have hC1 : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ w (p.1 • cexp (p.2 * I)) (cexp (p.2 * I))) (Ioo (-ρ) ρ ×ˢ univ) :=
    (hw1.continuousOn.comp hpc hmaps).clm_apply hec
  have hC2 : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fderiv ℝ w) (p.1 • cexp (p.2 * I)) (cexp (p.2 * I)) (cexp (p.2 * I)))
      (Ioo (-ρ) ρ ×ˢ univ) :=
    (((hw1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hpc hmaps).clm_apply
      hec).clm_apply hec
  have hm : ∀ r ∈ Ioo (-ρ) ρ, HasDerivAt
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, w (r • cexp (θ * I)))
      (∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) r := by
    intro r hr
    refine hasDerivAt_circle_integral (G := fun r θ ↦ w (r • cexp (θ * I)))
      (G' := fun r θ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I))) hr hC0 hC1
      fun s hs θ ↦ ?_
    have hd : HasFDerivAt w (fderiv ℝ w (s • cexp (θ * I))) (s • cexp (θ * I)) :=
      ((hw.contDiffAt (isOpen_ball.mem_nhds (norm_smul_cexp_lt hs))).differentiableAt
        two_ne_zero).hasFDerivAt
    exact hd.comp_hasDerivAt (f := fun s : ℝ ↦ s • cexp (θ * I)) s (hray θ s)
  have hm1 : ∀ r ∈ Ioo (-ρ) ρ, HasDerivAt
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I))) r := by
    intro r hr
    refine hasDerivAt_circle_integral
      (G := fun r θ ↦ fderiv ℝ w (r • cexp (θ * I)) (cexp (θ * I)))
      (G' := fun r θ ↦
        fderiv ℝ (fderiv ℝ w) (r • cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I)))
      hr hC1 hC2 fun s hs θ ↦ ?_
    have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (s • cexp (θ * I)))
        (s • cexp (θ * I)) :=
      ((hw1.contDiffAt (isOpen_ball.mem_nhds (norm_smul_cexp_lt hs))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hA : HasDerivAt (fun s : ℝ ↦ fderiv ℝ w (s • cexp (θ * I)))
        (fderiv ℝ (fderiv ℝ w) (s • cexp (θ * I)) (cexp (θ * I))) s :=
      hd.comp_hasDerivAt (f := fun s : ℝ ↦ s • cexp (θ * I)) s (hray θ s)
    simpa using hA.clm_apply (hasDerivAt_const s (cexp (θ * I)))
  exact le_of_circle_means hρ hm hm1 fun r hr ↦ by
    have hr' : r ∈ Ioo (-ρ) ρ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine circle_flux_nonneg hr' hr.1 hw1 fun θ ↦ hlap _ ?_
    rw [norm_smul, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.1]
    exact hr.2

/-- Sub-mean value inequality on the circle `z + e^{iθ} v`. -/
theorem le_circle_integral {U : Set (Cn n)} (hU : IsOpen U) {u : Cn n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {z v : Cn n} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ levi u (z + t • v) v) :
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + cexp (θ * I) • v) := by
  set V : Set ℂ := (fun t : ℂ ↦ z + t • v) ⁻¹' U
  have hVo : IsOpen V := hU.preimage (by fun_prop)
  have hzV : closedBall (0 : ℂ) 1 ⊆ V := fun t ht ↦ hz t (mem_closedBall_zero_iff.1 ht)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hVo hzV
  rw [thickening_closedBall hδ zero_le_one] at hδV
  set w : ℂ → ℝ := fun t ↦ u (z + t • v) with hw
  have hwV : ContDiffOn ℝ 2 w V :=
    hu.comp (by fun_prop : ContDiff ℝ 2 fun t : ℂ ↦ z + t • v).contDiffOn (fun t ht ↦ ht)
  have hwρ : ContDiffOn ℝ 2 w (ball 0 (δ + 1)) := hwV.mono hδV
  have hlap : ∀ t : ℂ, ‖t‖ ≤ 1 →
      0 ≤ fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I := by
    intro t ht
    have hD := fderiv_fderiv_comp_line (u := u) (z := z) (v := v) (t := t)
      (hu.contDiffAt (hU.mem_nhds (hz t ht)))
    rw [hw, hD, hD, one_smul]
    have := h t ht
    rw [levi] at this
    linarith
  have key := circle_mean_le (by linarith : (1 : ℝ) < δ + 1) hwρ hlap
  have hw0 : w 0 = u z := by simp [hw]
  rw [hw0] at key
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact key

/-- `k` is a circled averaging kernel in the ball of radius `R`: continuous, nonnegative, with
compact support in `B(0, R)`, and invariant under `ζ ↦ e^{iθ} ζ`. -/
structure IsCircledKernel (R : ℝ) (k : Cn n → ℝ) : Prop where
  continuous : Continuous k
  nonneg : ∀ ζ, 0 ≤ k ζ
  hasCompactSupport : HasCompactSupport k
  tsupport_subset : tsupport k ⊆ ball 0 R
  circled : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ

/-- A smooth circled cut-off function: `k = 1` on `B(0, r₁)`, `0 ≤ k ≤ 1`, supported in
`B(0, r₂)`. -/
structure IsCutoff (r₁ r₂ : ℝ) (k : Cn n → ℝ) : Prop where
  isTest : IsTest (ball 0 r₂) k
  mem_Icc : ∀ ζ, k ζ ∈ Icc (0 : ℝ) 1
  eq_one : ∀ ζ ∈ closedBall (0 : Cn n) r₁, k ζ = 1
  circled : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ

/-- Smooth circled cut-off functions exist for any radii `0 < r₁ < r₂`. -/
theorem exists_isCutoff (n : ℕ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ k : Cn n → ℝ, IsCutoff r₁ r₂ k := by
  have h₁' : r₁ < (r₁ + r₂) / 2 := by linarith
  have h₂' : (r₁ + r₂) / 2 < r₂ := by linarith
  generalize (r₁ + r₂) / 2 = r at h₁' h₂'
  have hd : 0 < r ^ 2 - r₁ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h₁' h₁.le two_ne_zero)
  set k : Cn n → ℝ := fun ζ ↦ Real.smoothTransition ((r ^ 2 - ‖ζ‖ ^ 2) / (r ^ 2 - r₁ ^ 2))
  have hsupp : Function.support k ⊆ closedBall 0 r := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    refine hζ (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le))
    nlinarith [not_le.1 hlt]
  have hts : tsupport k ⊆ closedBall 0 r := closure_minimal hsupp isClosed_closedBall
  refine ⟨k, ⟨?_, ?_, hts.trans (closedBall_subset_ball h₂')⟩, fun ζ ↦ ?_, fun ζ hζ ↦ ?_,
    fun c hc ζ ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [mem_closedBall_zero_iff] at hζ
    refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
    nlinarith [norm_nonneg ζ]
  · simp [k, norm_smul, hc]

/-- A circled cut-off function is a circled averaging kernel. -/
theorem IsCutoff.isCircledKernel {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    IsCircledKernel r₂ k := by
  exact ⟨hk.isTest.contDiff.continuous, fun ζ ↦ (hk.mem_Icc ζ).1, hk.isTest.hasCompactSupport,
    hk.isTest.tsupport_subset, hk.circled⟩

/-- A circled cut-off function has positive integral. -/
theorem IsCutoff.integral_pos {r₁ r₂ : ℝ} (h₁ : 0 < r₁) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    0 < ∫ ζ, k ζ := by
  have h0 : k 0 = 1 := hk.eq_one 0 (by simpa using h₁.le)
  exact hk.isTest.contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hk.isTest.hasCompactSupport (fun ζ ↦ (hk.mem_Icc ζ).1) (x := 0) (by rw [h0]; exact one_ne_zero)

private theorem continuous_kernel_mul {X : Type*} [TopologicalSpace X] {k : Cn n → ℝ}
    (hk : Continuous k) {V : Set (Cn n)} (hV : IsOpen V) (hs : tsupport k ⊆ V)
    {f : X × Cn n → ℝ} (hf : ContinuousOn f (univ ×ˢ V)) :
    Continuous fun q : X × Cn n ↦ k q.2 * f q := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  by_cases hq : q.2 ∈ V
  · exact (hk.comp continuous_snd).continuousAt.mul
      (hf.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hq⟩))
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hq (hs h)
    filter_upwards [continuous_snd.continuousAt.eventually h0] with y hy
    simp [hy]

private theorem integral_comp_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (g : Cn n → ℝ) :
    ∫ ζ, g (c • ζ) = ∫ ζ, g ζ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  let e : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { (LinearEquiv.smulOfNeZero ℂ (Cn n) c hc0).restrictScalars ℝ with
      norm_map' := fun x ↦ show ‖c • x‖ = ‖x‖ by rw [norm_smul, hc, one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

/-- Sub-mean value inequality for circled averages of plurisubharmonic functions. -/
theorem mul_integral_le_of_levi_nonneg {R : ℝ} {k : Cn n → ℝ} (hk : IsCircledKernel R k)
    {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffOn ℝ 2 u (ball z R))
    (h : ∀ x ∈ ball z R, ∀ v, 0 ≤ levi u x v) :
    u z * ∫ ζ, k ζ ≤ ∫ ζ, k ζ * u (z + ζ) := by
  have hmem : ∀ ζ ∈ ball (0 : Cn n) R, ∀ c : ℂ, ‖c‖ ≤ 1 → z + c • ζ ∈ ball z R := by
    intro ζ hζ c hc
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hζ
  set G : ℝ → Cn n → ℝ := fun θ ζ ↦ k ζ * u (z + cexp (θ * I) • ζ) with hG
  have hGc : Continuous fun q : ℝ × Cn n ↦ G q.1 q.2 := by
    refine continuous_kernel_mul hk.continuous isOpen_ball hk.tsupport_subset
      (f := fun q : ℝ × Cn n ↦ u (z + cexp (q.1 * I) • q.2)) ?_
    refine hu.continuousOn.comp (by fun_prop : Continuous fun q : ℝ × Cn n ↦
      z + cexp (q.1 * I) • q.2).continuousOn fun q hq ↦ ?_
    exact hmem _ hq.2 _ (norm_exp_ofReal_mul_I _).le
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := uIcc 0 (2 * Real.pi) ×ˢ tsupport k)
      (hGc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hk.hasCompactSupport))
      (measurableSet_uIoc.prod .univ) fun q hq ↦ ?_
    have : q.2 ∉ tsupport k := fun h ↦ hq.2 ⟨uIoc_subset_uIcc hq.1.1, h⟩
    simp [Function.uncurry, hG, image_eq_zero_of_notMem_tsupport this]
  have hpt : ∀ ζ, k ζ * u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G θ ζ := by
    intro ζ
    simp only [hG, intervalIntegral.integral_const_mul]
    rw [mul_left_comm]
    by_cases hζ : ζ ∈ ball (0 : Cn n) R
    · exact mul_le_mul_of_nonneg_left (le_circle_integral isOpen_ball hu (hmem ζ hζ)
        fun t ht ↦ h _ (hmem ζ hζ t ht) ζ) (hk.nonneg ζ)
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hζ (hk.tsupport_subset h)]
  have hrot : ∀ θ : ℝ, ∫ ζ, G θ ζ = ∫ ζ, k ζ * u (z + ζ) := by
    intro θ
    have hc : ‖cexp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I _
    rw [← integral_comp_smul_of_norm_eq_one hc fun ζ ↦ k ζ * u (z + ζ)]
    exact integral_congr_ae (.of_forall fun ζ ↦ by simp only [hG, hk.circled _ hc])
  have hleft : Integrable fun ζ ↦ k ζ * u z :=
    (hk.continuous.integrable_of_hasCompactSupport hk.hasCompactSupport).mul_const _
  have hright : Integrable fun ζ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G θ ζ := by
    refine Integrable.const_mul ?_ _
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [uIoc_of_le Real.two_pi_pos.le] at hint
    exact hint.integral_prod_right
  have := integral_mono hleft hright hpt
  rw [integral_mul_const, integral_const_mul, ← intervalIntegral_integral_swap hint] at this
  simp only [hrot, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  rw [mul_comm]
  refine this.trans_eq ?_
  field_simp

private theorem exp_weight_eq {δ p : ℝ} (hδ : 0 < δ) (a b c M : ℝ) :
    Real.exp (p * (Real.log (a ^ 2 + δ ^ 2) / 2 + (-1) * b + M * c))
      = (√(a ^ 2 + δ ^ 2) * Real.exp (-b)) ^ p * Real.exp (p * M * c) := by
  have h : 0 < a ^ 2 + δ ^ 2 := by positivity
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt h.le, Real.log_exp, ← Real.exp_add]
  ring_nf

/-- The regularised weighted function is plurisubharmonic in the direction `v`. -/
private theorem psh_weight {F : Cn n → ℂ} {φ : Cn n → ℝ} {x v : Cn n} {M p δ : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (hF : AnalyticAt ℂ F x) (hφ : ContDiffAt ℝ 2 φ x)
    (hφM : levi φ x v ≤ M * ‖v‖ ^ 2) (z : Cn n) :
    ContDiffAt ℝ 2 (fun y ↦
        Real.exp (p * (Real.log (‖F y‖ ^ 2 + δ ^ 2) / 2 + (-1) * φ y + M * ‖y - z‖ ^ 2))) x ∧
      0 ≤ levi (fun y ↦
        Real.exp (p * (Real.log (‖F y‖ ^ 2 + δ ^ 2) / 2 + (-1) * φ y + M * ‖y - z‖ ^ 2))) x v := by
  have h1 : ContDiffAt ℝ 2 (fun y ↦ Real.log (‖F y‖ ^ 2 + δ ^ 2) / 2) x :=
    (((((hF.contDiffAt (n := 2)).restrict_scalars ℝ).norm_sq ℝ).add contDiffAt_const).log
      (by positivity)).div_const _
  have h2 : ContDiffAt ℝ 2 (fun y ↦ (-1) * φ y) x := contDiffAt_const.mul hφ
  have hq : ContDiffAt ℝ 2 (fun y : Cn n ↦ ‖y - z‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have h3 : ContDiffAt ℝ 2 (fun y : Cn n ↦ M * ‖y - z‖ ^ 2) x := contDiffAt_const.mul hq
  have h4 := (h1.add h2).add h3
  have h5 : ContDiffAt ℝ 2 (fun y ↦
      p * (Real.log (‖F y‖ ^ 2 + δ ^ 2) / 2 + (-1) * φ y + M * ‖y - z‖ ^ 2)) x :=
    contDiffAt_const.mul h4
  refine ⟨h5.exp, levi_exp_nonneg h5 ?_⟩
  rw [levi_const_mul p h4, levi_add (h1.add h2) h3, levi_add h1 h2, levi_const_mul _ hφ,
    levi_const_mul _ hq, levi_norm_sub_sq]
  have := levi_half_log_nonneg hF hδ v
  exact mul_nonneg hp (by linarith)

/-- Weighted sub-mean value inequality: `|F|^p e^{-pφ}` is, up to a constant depending only on the
upper bound of the Levi form of `φ`, smaller at `z` than on average. -/
theorem weighted_submean {R M p : ℝ} (hM : 0 ≤ M) (hp : 0 < p) {k : Cn n → ℝ}
    (hk : IsCircledKernel R k) {F : Cn n → ℂ} {φ : Cn n → ℝ} {z : Cn n}
    (hF : DifferentiableOn ℂ F (ball z R)) (hφ : ContDiffOn ℝ 2 φ (ball z R))
    (hφM : ∀ x ∈ ball z R, ∀ v, levi φ x v ≤ M * ‖v‖ ^ 2) :
    (‖F z‖ * Real.exp (-φ z)) ^ p * ∫ ζ, k ζ ≤
      Real.exp (p * M * R ^ 2) *
        ∫ ζ, k ζ * (‖F (z + ζ)‖ * Real.exp (-φ (z + ζ))) ^ p := by
  set G : ℝ → Cn n → ℝ := fun δ x ↦ √(‖F x‖ ^ 2 + δ ^ 2) * Real.exp (-φ x) with hG
  have hG0 : ∀ x, G 0 x = ‖F x‖ * Real.exp (-φ x) := fun x ↦ by
    simp [hG, Real.sqrt_sq (norm_nonneg _)]
  have hf : ContinuousOn (fun q : ℝ × Cn n ↦ G q.1 (z + q.2) ^ p) (univ ×ˢ ball 0 R) := by
    have hmaps : MapsTo (fun q : ℝ × Cn n ↦ z + q.2) (univ ×ˢ ball 0 R) (ball z R) :=
      fun q hq ↦ by simpa [mem_ball_iff_norm] using hq.2
    have hsh : ContinuousOn (fun q : ℝ × Cn n ↦ z + q.2) (univ ×ˢ ball 0 R) :=
      (continuous_const.add continuous_snd).continuousOn
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ .inr hp.le
    refine ContinuousOn.mul ?_ ?_
    · exact ((((hF.continuousOn.comp hsh hmaps).norm.pow 2).add
        (continuous_fst.pow 2).continuousOn).sqrt)
    · exact (hφ.continuousOn.comp hsh hmaps).neg.rexp
  have hc : Continuous fun q : ℝ × Cn n ↦ k q.2 * G q.1 (z + q.2) ^ p :=
    continuous_kernel_mul hk.continuous isOpen_ball hk.tsupport_subset hf
  have hci : ∀ δ, Integrable fun ζ ↦ k ζ * G δ (z + ζ) ^ p := fun δ ↦
    (hc.comp (Continuous.prodMk_right δ)).integrable_of_hasCompactSupport
      hk.hasCompactSupport.mul_right
  have hlim : Continuous fun δ ↦ ∫ ζ, k ζ * G δ (z + ζ) ^ p := by
    have h := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun δ ζ ↦ k ζ * G δ (z + ζ) ^ p) hc hk.hasCompactSupport
    refine h.congr fun δ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hζ]
  have hmain : ∀ δ : ℝ, 0 < δ → G δ z ^ p * ∫ ζ, k ζ ≤
      Real.exp (p * M * R ^ 2) * ∫ ζ, k ζ * G δ (z + ζ) ^ p := by
    intro δ hδ
    set w : Cn n → ℝ := fun x ↦
      Real.exp (p * (Real.log (‖F x‖ ^ 2 + δ ^ 2) / 2 + (-1) * φ x + M * ‖x - z‖ ^ 2)) with hw
    have hwG : ∀ x, w x = G δ x ^ p * Real.exp (p * M * ‖x - z‖ ^ 2) := fun x ↦ by
      rw [hw, hG]
      exact exp_weight_eq hδ _ _ _ _
    have hpsh : ∀ x ∈ ball z R, ContDiffAt ℝ 2 w x ∧ ∀ v, 0 ≤ levi w x v := fun x hx ↦ by
      have hFa := hF.analyticOnNhd_of_finiteDimensional isOpen_ball x hx
      have hφa := hφ.contDiffAt (isOpen_ball.mem_nhds hx)
      exact ⟨(psh_weight hp.le hδ hFa hφa (hφM x hx 0) z).1,
        fun v ↦ (psh_weight hp.le hδ hFa hφa (hφM x hx v) z).2⟩
    have h := mul_integral_le_of_levi_nonneg hk (u := w) (z := z)
      (fun x hx ↦ (hpsh x hx).1.contDiffWithinAt) fun x hx v ↦ (hpsh x hx).2 v
    have hwz : w z = G δ z ^ p := by simp [hwG]
    rw [hwz] at h
    refine h.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ζ ↦ ?_) ((hci δ).const_mul _)
      (.of_forall fun ζ ↦ ?_)
    · exact mul_nonneg (hk.nonneg ζ) (Real.exp_nonneg _)
    by_cases hζ : ζ ∈ tsupport k
    · have hζR : ‖ζ‖ ≤ R := (mem_ball_zero_iff.1 (hk.tsupport_subset hζ)).le
      have hexp : Real.exp (p * M * ‖ζ‖ ^ 2) ≤ Real.exp (p * M * R ^ 2) := by
        gcongr
      simp only [hwG, add_sub_cancel_left]
      rw [mul_left_comm (Real.exp _), mul_comm (Real.exp (p * M * R ^ 2))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
        (Real.rpow_nonneg (by positivity) _)) (hk.nonneg ζ)
    · simp [image_eq_zero_of_notMem_tsupport hζ]
  have hL : Continuous fun δ ↦ G δ z ^ p * ∫ ζ, k ζ := by
    refine (Continuous.rpow_const ?_ fun _ ↦ .inr hp.le).mul continuous_const
    fun_prop
  have := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hL.tendsto 0 |>.mono_left
    nhdsWithin_le_nhds) ((continuous_const.mul hlim).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hmain)
  simpa only [Pi.mul_apply, hG0] using this

/-- Weighted maximum principle on the circle `z + e^{iθ} v`. -/
theorem weighted_le_of_circle {U : Set (Cn n)} (hU : IsOpen U) {M : ℝ} {F : Cn n → ℂ}
    {φ : Cn n → ℝ} {z v : Cn n} (hz : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • v ∈ U)
    (hF : DifferentiableOn ℂ F U) (hφ : ContDiffOn ℝ 2 φ U)
    (hφM : ∀ x ∈ U, ∀ v, levi φ x v ≤ M * ‖v‖ ^ 2) {B : ℝ}
    (hB : ∀ t : ℂ, ‖t‖ = 1 → ‖F (z + t • v)‖ * Real.exp (-φ (z + t • v)) ≤ B) :
    ‖F z‖ * Real.exp (-φ z) ≤ Real.exp (M * ‖v‖ ^ 2) * B := by
  set e : ℝ → ℂ := fun θ ↦ cexp (θ * I) with he
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ ↦ norm_exp_ofReal_mul_I θ
  have hmem : ∀ θ, z + e θ • v ∈ U := fun θ ↦ hz _ (hen θ).le
  set G : ℝ → Cn n → ℝ := fun δ x ↦ √(‖F x‖ ^ 2 + δ ^ 2) * Real.exp (-φ x) with hG
  have hG0 : ∀ x, G 0 x = ‖F x‖ * Real.exp (-φ x) := fun x ↦ by
    simp [hG, Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous fun q : ℝ × ℝ ↦ G q.1 (z + e q.2 • v) := by
    have hsh : Continuous fun q : ℝ × ℝ ↦ z + e q.2 • v := by
      rw [he]
      fun_prop
    refine Continuous.mul ?_ ?_
    · exact (((hF.continuousOn.comp_continuous hsh fun q ↦ hmem q.2).norm.pow 2).add
        (continuous_fst.pow 2)).sqrt
    · exact (hφ.continuousOn.comp_continuous hsh fun q ↦ hmem q.2).neg.rexp
  have hmain : ∀ δ : ℝ, 0 < δ → G δ z ≤ Real.exp (M * ‖v‖ ^ 2) *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G δ (z + e θ • v)) := by
    intro δ hδ
    set w : Cn n → ℝ := fun x ↦
      Real.exp (1 * (Real.log (‖F x‖ ^ 2 + δ ^ 2) / 2 + (-1) * φ x + M * ‖x - z‖ ^ 2)) with hw
    have hwG : ∀ x, w x = G δ x * Real.exp (M * ‖x - z‖ ^ 2) := fun x ↦ by
      rw [hw, hG]
      exact (exp_weight_eq hδ _ _ _ _).trans (by rw [Real.rpow_one, one_mul])
    have hpsh : ∀ x ∈ U, ∀ v, ContDiffAt ℝ 2 w x ∧ 0 ≤ levi w x v := fun x hx v ↦
      psh_weight zero_le_one hδ (hF.analyticOnNhd_of_finiteDimensional hU x hx)
        (hφ.contDiffAt (hU.mem_nhds hx)) (hφM x hx v) z
    have h := le_circle_integral hU (u := w) (z := z) (v := v)
      (fun x hx ↦ (hpsh x hx 0).1.contDiffWithinAt) hz fun t ht ↦ (hpsh _ (hz t ht) v).2
    have hwz : w z = G δ z := by simp [hwG]
    have hwc : ∀ θ : ℝ, w (z + cexp (θ * I) • v)
        = G δ (z + e θ • v) * Real.exp (M * ‖v‖ ^ 2) := fun θ ↦ by
      rw [hwG, add_sub_cancel_left, norm_smul, norm_exp_ofReal_mul_I, one_mul]
    simp only [hwz, hwc, intervalIntegral.integral_mul_const] at h
    exact h.trans_eq (by ring)
  have hlim : Continuous fun δ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G δ (z + e θ • v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
  have hL : Continuous fun δ ↦ G δ z := by
    rw [hG]
    fun_prop
  have h0 := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hL.tendsto 0 |>.mono_left
    nhdsWithin_le_nhds) ((continuous_const.mul (continuous_const.mul hlim)).tendsto 0
    |>.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hmain)
  simp only [Pi.mul_apply] at h0
  rw [hG0] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  have hB' : ∫ θ in (0 : ℝ)..2 * Real.pi, G 0 (z + e θ • v)
      ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, B := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hc.comp (Continuous.prodMk_right 0)).intervalIntegrable _ _) intervalIntegrable_const
      fun θ _ ↦ ?_
    rw [hG0]
    exact hB _ (hen θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hB'
  rwa [inv_mul_le_iff₀ Real.two_pi_pos]

end FH

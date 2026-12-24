/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander

/-!
# Local holomorphic gauges for a weight with bounded Levi form

See `blueprint/M07_Gauge.md` (Lemma 5.2 of the paper and [Lin-01, Lemma 6]).

## Implementation notes

The primitive `m(z) = ∫₀¹ (∂̄φ)(tz)(z) dt` of the blueprint has `2 Re m = φ - φ(0)`, so only
`F = conj m` is needed: if `∂̄a = ∂̄F` then `H = φ(0) + 2 (F - a)` is entire and
`φ - Re H = 2 Re a`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The bound of the Levi form on the diagonal bounds the associated Hermitian form. -/
private theorem abs_polar_le {M : ℝ} {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hM : ∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) (y v w : Cn n) :
    |fderiv ℝ (fderiv ℝ φ) y v w + fderiv ℝ (fderiv ℝ φ) y (I • v) (I • w)| ≤
      4 * M * ‖v‖ * ‖w‖ := by
  set B := fderiv ℝ (fderiv ℝ φ) y with hB
  have hs : IsSymmSndFDerivAt ℝ φ y :=
    (contDiff_infty.1 hφ 2).contDiffAt.isSymmSndFDerivAt (by simp)
  set Q : Cn n → Cn n → ℝ := fun v w ↦ B v w + B (I • v) (I • w) with hQ
  have hQd (v : Cn n) : |Q v v| ≤ 4 * M * ‖v‖ ^ 2 := by
    have h : Q v v = 4 * levi φ y v := by simp only [hQ, levi, ← hB]; ring
    rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM y v) (by norm_num)
  have hpol (v w : Cn n) : |Q v w| ≤ 2 * M * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have h : 4 * Q v w = Q (v + w) (v + w) - Q (v - w) (v - w) := by
      have h1 : B w v = B v w := hs w v
      have h2 : B (I • w) (I • v) = B (I • v) (I • w) := hs _ _
      simp only [hQ, smul_add, smul_sub, map_add, map_sub, add_apply, sub_apply, h1, h2]
      ring
    have h1 := abs_sub (Q (v + w) (v + w)) (Q (v - w) (v - w))
    rw [← h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h2 := parallelogram_law_with_norm ℝ v w
    have h3 := hQd (v + w)
    have h4 := hQd (v - w)
    have h5 : 4 * M * ‖v + w‖ ^ 2 + 4 * M * ‖v - w‖ ^ 2 = 8 * M * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      linear_combination (4 * M) * h2
    linarith
  change |Q v w| ≤ _
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hQ]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hQ]
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hpol (‖w‖ • v) (‖v‖ • w)
  have hsm : Q (‖w‖ • v) (‖v‖ • w) = ‖w‖ * ‖v‖ * Q v w := by
    simp only [hQ, smul_comm I (‖w‖ : ℝ), smul_comm I (‖v‖ : ℝ), map_smul, smul_apply,
      smul_eq_mul]
    ring
  rw [hsm, abs_mul, abs_of_pos (mul_pos hw' hv'), norm_smul, norm_smul, norm_norm,
    norm_norm] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos hw' hv')
  ring

/-- The integrand of the primitive, `t ↦ conj ((∂̄φ)(tz)(z))`. -/
private def primitiveIntegrand (φ : Cn n → ℝ) (z : Cn n) (t : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ((fderiv ℝ φ (t • z) z : ℂ) - I * (fderiv ℝ φ (t • z) (I • z) : ℂ))

private theorem contDiff_primitiveIntegrand {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (Function.uncurry (primitiveIntegrand φ)) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ fun p : Cn n × ℝ ↦ fderiv ℝ φ (p.2 • p.1) :=
    hD.comp (contDiff_snd.smul contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : Cn n × ℝ ↦ (fderiv ℝ φ (p.2 • p.1) p.1 : ℂ) :=
    ofRealCLM.contDiff.comp (h1.clm_apply contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun p : Cn n × ℝ ↦ (fderiv ℝ φ (p.2 • p.1) (I • p.1) : ℂ) :=
    ofRealCLM.contDiff.comp (h1.clm_apply (contDiff_fst.const_smul I))
  exact contDiff_const.mul (h2.sub (contDiff_const.mul h3))

/-- The linear growth of the `∂̄` of the primitive. -/
private theorem norm_dbar_primitive_le {M : ℝ} {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hM : ∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) (z v : Cn n) :
    ‖conjWirtingerDeriv (fun z ↦ ∫ t in (0 : ℝ)..1, primitiveIntegrand φ z t) z v‖ ≤
      M * ‖z‖ * ‖v‖ := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  set G : Cn n → ℝ → ℂ := primitiveIntegrand φ
  have hGs : ContDiff ℝ ∞ (Function.uncurry G) := contDiff_primitiveIntegrand hφ
  set F : Cn n → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, G z t
  change ‖conjWirtingerDeriv F z v‖ ≤ M * ‖z‖ * ‖v‖
  set B : ℝ → Cn n →L[ℝ] Cn n →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fderiv ℝ φ) (t • z)
  set G' : ℝ → Cn n →L[ℝ] ℂ := fun t ↦ fderiv ℝ (fun x ↦ G x t) z with hG'
  have hG'c : Continuous G' := by
    have h : G' = fun t ↦ (fderiv ℝ (Function.uncurry G) (z, t)).comp
        (ContinuousLinearMap.inl ℝ (Cn n) ℝ) := by
      funext t
      exact (((hGs.differentiable (by simp) (z, t)).hasFDerivAt).comp z
        (hasFDerivAt_prodMk_left z t)).fderiv
    rw [h]
    exact ((hGs.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hFd : HasFDerivAt F (∫ t in (0 : ℝ)..1, G' t) z :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (u := univ) univ_mem
      (hGs.of_le (by exact_mod_cast le_top)).contDiffOn
  have happ (w : Cn n) : (∫ t in (0 : ℝ)..1, G' t) w = ∫ t in (0 : ℝ)..1, G' t w :=
    ContinuousLinearMap.intervalIntegral_apply (hG'c.intervalIntegrable 0 1) w
  have hG'v (t : ℝ) (w : Cn n) : G' t w = (2 : ℂ)⁻¹ *
      (((fderiv ℝ φ (t • z) w + t * B t w z : ℝ) : ℂ) -
        I * ((fderiv ℝ φ (t • z) (I • w) + t * B t w (I • z) : ℝ) : ℂ)) := by
    have h1 : HasFDerivAt (fun x ↦ fderiv ℝ φ (t • x))
        ((B t).comp (t • ContinuousLinearMap.id ℝ (Cn n))) z :=
      (hD.differentiable (by simp) (t • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul t)
    have h2 := ofRealCLM.hasFDerivAt.comp z (h1.clm_apply (hasFDerivAt_id z))
    have h3 := ofRealCLM.hasFDerivAt.comp z
      (h1.clm_apply ((hasFDerivAt_id z).const_smul I))
    have h : HasFDerivAt (fun x ↦ G x t) _ z := (h2.sub (h3.const_mul I)).const_mul (2 : ℂ)⁻¹
    rw [hG']
    dsimp only
    rw [h.fderiv]
    simp
    ring
  have hdbar : conjWirtingerDeriv F z v =
      ∫ t in (0 : ℝ)..1, (2 : ℂ)⁻¹ * (G' t v + I * G' t (I • v)) := by
    have h1 (w : Cn n) : IntervalIntegrable (fun t ↦ G' t w) volume 0 1 :=
      (hG'c.clm_apply continuous_const).intervalIntegrable 0 1
    rw [conjWirtingerDeriv_apply, hFd.fderiv, happ, happ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h1 _) ((h1 _).const_mul I),
      intervalIntegral.integral_const_mul, smul_eq_mul, smul_eq_mul]
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖(2 : ℂ)⁻¹ * (G' t v + I * G' t (I • v))‖ ≤ 2 * M * ‖z‖ * ‖v‖ * t := by
    set Q₁ := B t v z + B t (I • v) (I • z) with hQ₁
    set Q₂ := B t (I • v) z + B t (I • I • v) (I • z) with hQ₂
    have heq : (2 : ℂ)⁻¹ * (G' t v + I * G' t (I • v)) =
        ((t / 4 : ℝ) : ℂ) * (Q₁ + I * Q₂) := by
      have hII : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
      simp only [hG'v, hQ₁, hQ₂, hII, map_neg, neg_apply]
      push_cast
      linear_combination (-(1 / 4 : ℂ) * ((fderiv ℝ φ (t • z) v : ℂ) + t * (B t v z : ℂ)) *
        0 - (1 / 4 : ℂ) * ((t : ℂ) * (B t (I • v) (I • z) : ℂ) - (fderiv ℝ φ (t • z) v : ℂ)))
        * I_mul_I
    have h1 : |Q₁| ≤ 4 * M * ‖v‖ * ‖z‖ := abs_polar_le hφ hM _ v z
    have h2 : |Q₂| ≤ 4 * M * ‖v‖ * ‖z‖ := by
      have h : |Q₂| ≤ 4 * M * ‖I • v‖ * ‖z‖ := abs_polar_le hφ hM _ (I • v) z
      rwa [norm_smul, norm_I, one_mul] at h
    have h3 : ‖(Q₁ : ℂ) + I * Q₂‖ ≤ |Q₁| + |Q₂| :=
      (norm_add_le _ _).trans (by simp)
    have ht4 : 0 ≤ t / 4 := by linarith [ht.1]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht4]
    refine (mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) ht4).trans_eq ?_
    ring
  rw [hdbar]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall hb)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- A smooth function `F` with `2 Re F = φ - φ 0` whose `∂̄` grows at most linearly. -/
private theorem exists_primitive {M : ℝ} {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hM : ∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) :
    ∃ F : Cn n → ℂ, ContDiff ℝ ∞ F ∧ (∀ z, 2 * (F z).re = φ z - φ 0) ∧
      ∀ z v, ‖conjWirtingerDeriv F z v‖ ≤ M * ‖z‖ * ‖v‖ := by
  set G : Cn n → ℝ → ℂ := primitiveIntegrand φ with hG
  have hGs : ContDiff ℝ ∞ (Function.uncurry G) := contDiff_primitiveIntegrand hφ
  set F : Cn n → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, G z t
  have hFs : ContDiff ℝ ∞ F := contDiffOn_univ.1
    (ContDiffOn.parametric_intervalIntegral isOpen_univ (n := ⊤) hGs.contDiffOn)
  have hGc (z : Cn n) : Continuous (G z) :=
    hGs.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨F, hFs, fun z ↦ ?_, fun z v ↦ ?_⟩
  · have hre : (F z).re = ∫ t in (0 : ℝ)..1, (G z t).re :=
      (reCLM.intervalIntegral_comp_comm ((hGc z).intervalIntegrable 0 1)).symm
    have hder (t : ℝ) : HasDerivAt (fun s : ℝ ↦ φ (s • z) / 2) ((G z t).re) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
        simpa using (hasDerivAt_id t).smul_const z
      have h2 := ((hφ.differentiable (by simp) (t • z)).hasFDerivAt.comp_hasDerivAt t h1)
      refine (h2.div_const 2).congr_deriv ?_
      simp [hG, primitiveIntegrand, div_eq_inv_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ ↦ hder t) ((continuous_re.comp (hGc z)).intervalIntegrable 0 1)
    rw [one_smul, zero_smul] at h
    rw [hre, h]
    ring
  · exact norm_dbar_primitive_le hφ hM z v

/-- `‖z‖² e^{-‖z‖²}` is integrable. -/
private theorem integrable_sq_mul_gaussian (n : ℕ) :
    Integrable fun z : Cn n ↦ ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  have h : Integrable fun z : Cn n ↦ Real.exp (-(1 / 2) * ‖z‖ ^ 2) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Cn n)
      (b := (1 / 2 : ℂ)) (by norm_num) 0 0).norm
    refine h.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    simp [← ofReal_pow]
  refine (h.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ 2 ≤ 2 * Real.exp (‖z‖ ^ 2 / 2) := by
    have := Real.add_one_le_exp (‖z‖ ^ 2 / 2)
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- An entire function `H` such that `φ - Re H = 2 Re a` with `a` of bounded Gaussian norm. -/
private theorem exists_entire_approx {M : ℝ} (hM0 : 0 ≤ M) {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφM : ∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) :
    ∃ (H a : Cn n → ℂ), Differentiable ℂ H ∧ Continuous a ∧
      (∀ x, φ x - (H x).re = 2 * (a x).re) ∧
      Integrable (fun z ↦ ‖a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ∧
      ∫ z, ‖a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
        ∫ z : Cn n, M ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
  set K := ∫ z : Cn n, M ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))
  obtain ⟨F, hFs, hFre, hFb⟩ := exists_primitive hφ hφM
  -- solve `∂̄a = ∂̄F` in `L²(e^{-‖z‖²})`
  have hβ := isClosedForm_dbar hFs
  have hβb (z : Cn n) : ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
      M ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
    have h : ‖conjWirtingerDeriv F z‖ ≤ M * ‖z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hFb z)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at h'
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
  have hKi : Integrable fun z : Cn n ↦ M ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) :=
    (integrable_sq_mul_gaussian n).const_mul _
  have hψ : ContDiff ℝ ∞ fun z : Cn n ↦ ‖z‖ ^ 2 := contDiff_id.norm_sq ℝ
  have hβi : Integrable fun z ↦ ‖conjWirtingerDeriv F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    refine hKi.mono' ((hβ.contDiff.continuous.norm.pow 2).mul
      hψ.continuous.neg.rexp).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hβb z
  obtain ⟨a, has, hda, hai, hab⟩ := hormander hψ one_pos (fun z v ↦ by
    have h := levi_norm_sub_sq (0 : Cn n) z v
    simp only [sub_zero] at h
    rw [h, one_mul]) hβ hβi
  have haK : ∫ z, ‖a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ K := by
    rw [inv_one, one_mul] at hab
    exact hab.trans (integral_mono hβi hKi hβb)
  set H : Cn n → ℂ := fun z ↦ φ 0 + 2 * (F z - a z) with hHdef
  have hH : Differentiable ℂ H := (differentiable_const _).add <|
    (differentiable_sub_of_conjWirtingerDeriv_eq (hFs.differentiable (by simp))
      (has.differentiable (by simp)) fun z ↦ (hda z).symm).const_mul 2
  refine ⟨H, a, hH, has.continuous, fun x ↦ ?_, hai, haK⟩
  have := hFre x
  simp only [hHdef, add_re, ofReal_re, mul_re, sub_re, sub_im, re_ofNat, im_ofNat,
    zero_mul, sub_zero]
  linarith

/-- The integral on `B(0, 2)` of `|2 Re a|`. -/
private theorem integral_abs_re_ball_le {a : Cn n → ℂ} (ha : Continuous a)
    (hai : Integrable fun z ↦ ‖a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) {q : Cn n → ℝ}
    (hqa : ∀ x, q x = 2 * (a x).re) :
    ∫ x in ball (0 : Cn n) 2, |q x| ≤ (∫ z, ‖a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) +
      ∫ z in ball (0 : Cn n) 2, Real.exp (‖z‖ ^ 2) := by
  have hqc : Continuous q := by
    rw [funext hqa]
    exact continuous_const.mul (continuous_re.comp ha)
  have hψ : Continuous fun z : Cn n ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
  have hEi : IntegrableOn (fun x : Cn n ↦ Real.exp (‖x‖ ^ 2)) (ball 0 2) :=
    (hψ.rexp.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hqi : IntegrableOn (fun x ↦ |q x|) (ball (0 : Cn n) 2) :=
    (hqc.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have h1 : ∫ x in ball (0 : Cn n) 2, |q x| ≤
      ∫ x in ball (0 : Cn n) 2, (‖a x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) + Real.exp (‖x‖ ^ 2)) := by
    refine integral_mono hqi (hai.integrableOn.add hEi) fun x ↦ ?_
    have h1 : |q x| ≤ 2 * ‖a x‖ := by
      rw [hqa, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) zero_le_two
    refine h1.trans ?_
    have h3 : Real.exp (-‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 := mul_nonneg (Real.exp_pos (-‖x‖ ^ 2)).le
      (sq_nonneg (‖a x‖ - Real.exp (‖x‖ ^ 2)))
    have h5 : Real.exp (-‖x‖ ^ 2) * (‖a x‖ - Real.exp (‖x‖ ^ 2)) ^ 2 =
        ‖a x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) - 2 * ‖a x‖ + Real.exp (‖x‖ ^ 2) := by
      linear_combination (Real.exp (‖x‖ ^ 2) - 2 * ‖a x‖) * h3
    linarith
  rw [integral_add hai.integrableOn hEi] at h1
  refine h1.trans (add_le_add (setIntegral_le_integral hai (.of_forall fun x ↦ ?_)) le_rfl)
  positivity

/-- The sub-mean value inequality for `±q + M ‖x - z‖²`, where `q = φ - Re H`. -/
private theorem mul_integral_le_of_gauge {M : ℝ} (hM0 : 0 ≤ M) {φ : Cn n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφM : ∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) {H : Cn n → ℂ}
    (hH : Differentiable ℂ H) {k : Cn n → ℝ} (hk : IsCutoff (1 / 2) 1 k) {z : Cn n}
    (hz : z ∈ ball (0 : Cn n) 1) (s : ℝ) (hs : |s| = 1) :
    s * (φ z - (H z).re) * ∫ ζ, k ζ ≤
      (∫ x in ball (0 : Cn n) 2, |φ x - (H x).re|) + M * ∫ ζ, k ζ := by
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hkc : Continuous k := hk.isCircledKernel.continuous
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hk.isTest.hasCompactSupport
  set q : Cn n → ℝ := fun x ↦ φ x - (H x).re with hq
  change s * q z * ∫ ζ, k ζ ≤ (∫ x in ball (0 : Cn n) 2, |q x|) + M * ∫ ζ, k ζ
  have hqc : Continuous q := hφ.continuous.sub (continuous_re.comp hH.continuous)
  set w : Cn n → ℝ := fun x ↦ s * φ x + -s * (H x).re + M * ‖x - z‖ ^ 2 with hw
  have hHan (x : Cn n) : AnalyticAt ℂ H x :=
    hH.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ x (mem_univ _)
  have hre : ContDiff ℝ 2 fun x ↦ (H x).re := reCLM.contDiff.comp
    ((hH.contDiff_of_finiteDimensional (n := 2)).restrict_scalars ℝ)
  have hsq : ContDiff ℝ 2 fun x ↦ ‖x - z‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have h1 : ContDiff ℝ 2 fun x ↦ s * φ x := contDiff_const.mul (hφ.of_le h2)
  have h3 : ContDiff ℝ 2 fun x ↦ -s * (H x).re := contDiff_const.mul hre
  have h4 : ContDiff ℝ 2 fun x ↦ M * ‖x - z‖ ^ 2 := contDiff_const.mul hsq
  have hlev (x v : Cn n) : 0 ≤ levi w x v := by
    rw [hw, levi_add (h1.add h3).contDiffAt h4.contDiffAt,
      levi_add h1.contDiffAt h3.contDiffAt, levi_const_mul _ (hφ.of_le h2).contDiffAt,
      levi_const_mul _ hre.contDiffAt, levi_const_mul _ hsq.contDiffAt,
      levi_re_eq_zero (hHan x), levi_norm_sub_sq, mul_zero, add_zero]
    have : |s * levi φ x v| ≤ M * ‖v‖ ^ 2 := by rw [abs_mul, hs, one_mul]; exact hφM x v
    linarith [neg_le_of_abs_le this]
  have h := mul_integral_le_of_levi_nonneg hk.isCircledKernel (u := w) (z := z)
    ((h1.add h3).add h4).contDiffOn fun x _ v ↦ hlev x v
  have hwz : w z = s * q z := by simp [hw, hq]; ring
  rw [hwz] at h
  set I₂ : Cn n → ℝ := (ball (0 : Cn n) 2).indicator fun x ↦ |q x| with hI₂
  have hI₂i : Integrable I₂ := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    exact (hqc.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hpt (ζ : Cn n) : k ζ * w (z + ζ) ≤ I₂ (z + ζ) + M * k ζ := by
    by_cases hζ : k ζ = 0
    · rw [hζ, zero_mul, mul_zero, add_zero]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    have hζ1 : ‖ζ‖ < 1 := by
      simpa using hk.isTest.tsupport_subset (subset_tsupport _ hζ)
    have hmem : z + ζ ∈ ball (0 : Cn n) 2 := by
      rw [mem_ball_zero_iff] at hz ⊢
      linarith [norm_add_le z ζ]
    rw [hI₂, indicator_of_mem hmem]
    have hwv : w (z + ζ) = s * q (z + ζ) + M * ‖ζ‖ ^ 2 := by
      simp [hw, hq]; ring
    have h5 : s * q (z + ζ) ≤ |q (z + ζ)| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, hs, one_mul]
    have h6 : M * ‖ζ‖ ^ 2 ≤ M :=
      mul_le_of_le_one_right hM0 (pow_le_one₀ (norm_nonneg _) hζ1.le)
    have hk1 := hk.mem_Icc ζ
    calc k ζ * w (z + ζ) ≤ k ζ * (|q (z + ζ)| + M) :=
          mul_le_mul_of_nonneg_left (by linarith) hk1.1
      _ = k ζ * |q (z + ζ)| + M * k ζ := by ring
      _ ≤ |q (z + ζ)| + M * k ζ := by
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hk1.2
  have hli : Integrable fun ζ ↦ k ζ * w (z + ζ) :=
    (hkc.mul (((h1.add h3).add h4).continuous.comp
      (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      hk.isTest.hasCompactSupport.mul_right
  have hsum := integral_mono hli ((hI₂i.comp_add_left z).add (hki.const_mul M)) hpt
  simp only [Pi.add_apply] at hsum
  rw [integral_add (hI₂i.comp_add_left z) (hki.const_mul M), integral_add_left_eq_self I₂ z,
    integral_const_mul, hI₂, integral_indicator measurableSet_ball] at hsum
  linarith

/-- The gauge on the unit ball centred at the origin. -/
private theorem exists_gauge_zero (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, ContDiff ℝ ∞ φ → (∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) →
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ ∀ z ∈ ball (0 : Cn n) 1, |φ z - (H z).re| ≤ C := by
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hk0 : 0 < ∫ ζ, k ζ := hk.integral_pos (by norm_num)
  set K := ∫ z : Cn n, M ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))
  set E := ∫ z in ball (0 : Cn n) 2, Real.exp (‖z‖ ^ 2)
  refine ⟨(K + E) / (∫ ζ, k ζ) + M, fun φ hφ hφM ↦ ?_⟩
  obtain ⟨H, a, hH, hac, hqa, hai, haK⟩ := exists_entire_approx hM0 hφ hφM
  refine ⟨H, hH, fun z hz ↦ ?_⟩
  have hqint := (integral_abs_re_ball_le hac hai hqa).trans (add_le_add haK le_rfl)
  have hmean := mul_integral_le_of_gauge hM0 hφ hφM hH hk hz
  change |φ z - (H z).re| ≤ _
  rw [div_add' _ _ _ hk0.ne', le_div_iff₀ hk0]
  rcases abs_cases (φ z - (H z).re) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    have := hmean 1 (by simp)
    rw [one_mul] at this
    exact this.trans (add_le_add hqint le_rfl)
  · rw [h]
    have := hmean (-1) (by simp)
    rw [neg_one_mul] at this
    exact this.trans (add_le_add hqint le_rfl)

/-- A smooth function with bounded Levi form is, on each unit ball, at bounded distance from the
real part of an entire function. -/
theorem exists_gauge (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, ∀ φ : Cn n → ℝ, ContDiff ℝ ∞ φ → (∀ z v, |levi φ z v| ≤ M * ‖v‖ ^ 2) → ∀ z₀,
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ ∀ z ∈ ball z₀ 1, |φ z - (H z).re| ≤ C := by
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  obtain ⟨C, hC⟩ := exists_gauge_zero n hM'0
  refine ⟨C, fun φ hφ hφM z₀ ↦ ?_⟩
  have hlevi (z v : Cn n) : levi (fun x ↦ φ (x + z₀)) z v = levi φ (z + z₀) v := by
    have h : fderiv ℝ (fun x ↦ φ (x + z₀)) = fun x ↦ fderiv ℝ φ (x + z₀) :=
      funext fun x ↦ fderiv_comp_add_right z₀
    simp only [levi, h, fderiv_comp_add_right]
  obtain ⟨H, hH, hb⟩ := hC (fun x ↦ φ (x + z₀)) (hφ.comp (contDiff_id.add contDiff_const))
    fun z v ↦ by
      rw [hlevi]
      exact (hφM _ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine ⟨fun z ↦ H (z - z₀), hH.comp (differentiable_id.sub_const z₀), fun z hz ↦ ?_⟩
  have := hb (z - z₀) (by rwa [mem_ball_zero_iff, ← dist_eq_norm])
  rwa [sub_add_cancel] at this

end FH

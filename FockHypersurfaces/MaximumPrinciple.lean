/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Interpolation
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# The maximum principle and sampling in the uniform norm

See `blueprint/M17_MaximumPrinciple.md`. This replaces Lemmas 6.3–6.7 of the paper.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- A continuous function is integrable against a finite measure with support in a ball. -/
theorem integrable_comp_add_of_ae_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Cn n)} [IsFiniteMeasure μ] {ρ : ℝ} (hμ : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ)
    {f : Cn n → E} (hf : Continuous f) (z : Cn n) : Integrable (fun ζ ↦ f (z + ζ)) μ := by
  have h : IntegrableOn (fun ζ ↦ f (z + ζ)) (closedBall 0 ρ) μ :=
    (hf.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Differentiation under the integral sign for the averages `z ↦ ∫ f(z + ζ) dμ(ζ)`. -/
private theorem hasFDerivAt_integral_comp_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (Cn n)} [IsFiniteMeasure μ] {ρ : ℝ}
    (hμ : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ) {f : Cn n → E} (hf : ContDiff ℝ 1 f) (z : Cn n) :
    HasFDerivAt (fun x ↦ ∫ ζ, f (x + ζ) ∂μ) (∫ ζ, fderiv ℝ f (z + ζ) ∂μ) z := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := (isCompact_closedBall z (1 + ρ)).exists_bound_of_continuousOn hf'.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ D)
    (F' := fun x ζ ↦ fderiv ℝ f (x + ζ)) (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x ↦
      (integrable_comp_add_of_ae_mem_closedBall hμ hf.continuous x).aestronglyMeasurable)
    (integrable_comp_add_of_ae_mem_closedBall hμ hf.continuous z)
    (integrable_comp_add_of_ae_mem_closedBall hμ hf' z).aestronglyMeasurable ?_
    (integrable_const D) (ae_of_all _ fun ζ x _ ↦ ?_)
  · filter_upwards [hμ] with ζ hζ x hx
    refine hD _ ?_
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hx.le hζ)
  · have h1 := (hf.differentiable one_ne_zero (x + ζ)).hasFDerivAt
    simpa [Function.comp_def] using h1.comp x ((hasFDerivAt_id x).add_const ζ)

/-- The average of a smooth function with nonnegative Levi form is `C²` and has nonnegative Levi
form. -/
private theorem contDiff_levi_integral_comp_add {μ : Measure (Cn n)} [IsFiniteMeasure μ] {ρ : ℝ}
    (hμ : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ) {g : Cn n → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : ∀ x v, 0 ≤ levi g x v) :
    ContDiff ℝ 2 (fun z ↦ ∫ ζ, g (z + ζ) ∂μ) ∧
      ∀ z v, 0 ≤ levi (fun z ↦ ∫ ζ, g (z + ζ) ∂μ) z v := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hres : μ.restrict (closedBall 0 ρ) = μ := Measure.restrict_eq_self_of_ae_mem hμ
  refine ⟨?_, fun z v ↦ ?_⟩
  · have h := ContDiff.parametric_integral (μ := μ) (n := 2) (s₀ := closedBall 0 ρ)
      (f := fun z ζ : Cn n ↦ g (z + ζ)) (isCompact_closedBall (0 : Cn n) ρ) Subset.rfl
      (measure_ne_top _ _) (hg.comp (contDiff_fst.add contDiff_snd))
    rwa [hres] at h
  have h1 : fderiv ℝ (fun z ↦ ∫ ζ, g (z + ζ) ∂μ) = fun x ↦ ∫ ζ, fderiv ℝ g (x + ζ) ∂μ :=
    funext fun x ↦ (hasFDerivAt_integral_comp_add hμ (hg.of_le one_le_two) x).fderiv
  have h2 := (hasFDerivAt_integral_comp_add hμ hg1 z).fderiv
  have hc : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1.continuous_fderiv one_ne_zero
  have hi := integrable_comp_add_of_ae_mem_closedBall (f := fderiv ℝ (fderiv ℝ g)) hμ hc z
  have happ (w : Cn n) : (∫ ζ, fderiv ℝ (fderiv ℝ g) (z + ζ) ∂μ) w w =
      ∫ ζ, fderiv ℝ (fderiv ℝ g) (z + ζ) w w ∂μ := by
    rw [ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap w)]
  have hint (w : Cn n) : Integrable (fun ζ ↦ fderiv ℝ (fderiv ℝ g) (z + ζ) w w) μ :=
    (hi.apply_continuousLinearMap w).apply_continuousLinearMap w
  have h3 : levi (fun z ↦ ∫ ζ, g (z + ζ) ∂μ) z v = ∫ ζ, levi g (z + ζ) v ∂μ := by
    simp only [levi]
    rw [h1, h2, happ, happ, integral_div, integral_add (hint _) (hint _)]
  rw [h3]
  exact integral_nonneg fun ζ ↦ h0 _ _

/-- An entire function of one variable with `F 0 ≠ 0` has almost no zeros on the unit circle. -/
private theorem ae_circleMap_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) :
    ∀ᵐ θ : ℝ, F (circleMap 0 1 θ) ≠ 0 := by
  have han : AnalyticOnNhd ℂ F univ := fun x _ ↦ hF.analyticAt x
  have h1 : {t : ℂ | F t = 0}.Countable := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact absurd (h (mem_univ 0)) h0
    have h2 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h)
    have h3 : IsDiscrete {t : ℂ | F t = 0} := by
      refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun x _ ↦ ?_
      have h4 : ∀ᶠ t in 𝓝[≠] x, F t ≠ 0 := by
        filter_upwards [h2 x (mem_univ x)] with t ht
        simpa using ht
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at h4
      obtain ⟨U, hU, hUo, hxU⟩ := h4
      refine ⟨U, hUo, ?_⟩
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨htU, ht⟩ ↦ by_contra fun hne ↦ hU t htU hne ht, ?_⟩
      rintro rfl
      exact ⟨hxU, by assumption⟩
    have : DiscreteTopology {t : ℂ | F t = 0} := h3.to_subtype
    exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have h5 : (circleMap 0 1 ⁻¹' {t : ℂ | F t = 0}).Countable := h1.preimage_circleMap 0 one_ne_zero
  filter_upwards [h5.ae_notMem volume] with θ hθ
  exact hθ

/-- The sub-mean value inequality for `log |T G|` against a circled measure, with `log |G|`
regularised. -/
private theorem log_norm_le_integral_circled {μ : Measure (Cn n)} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hμ : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ)
    (hcirc : ∀ a : ℂ, ‖a‖ = 1 → μ.map (fun ζ ↦ a • ζ) = μ)
    {T G : Cn n → ℂ} (hT : Differentiable ℂ T) (hG : Differentiable ℂ G) {z₀ : Cn n}
    (hne : ∀ᵐ ζ ∂μ, T (z₀ + ζ) ≠ 0) (hTi : Integrable (fun ζ ↦ Real.log ‖T (z₀ + ζ)‖) μ)
    (hQ : T z₀ * G z₀ ≠ 0) {g : Cn n → ℝ} (hg : Continuous g)
    (hGg : ∀ x, G x ≠ 0 → Real.log ‖G x‖ ≤ g x) :
    Real.log ‖T z₀ * G z₀‖ ≤ ∫ ζ, (Real.log ‖T (z₀ + ζ)‖ + g (z₀ + ζ)) ∂μ := by
  set h : Cn n → ℝ := fun ζ ↦ Real.log ‖T (z₀ + ζ)‖ + g (z₀ + ζ) with hh
  have hhi : Integrable h μ := hTi.add (integrable_comp_add_of_ae_mem_closedBall hμ hg z₀)
  have hTc := hT.continuous
  have hhm : Measurable h :=
    (Real.measurable_log.comp (by fun_prop : Continuous fun ζ ↦ ‖T (z₀ + ζ)‖).measurable).add
      (by fun_prop : Continuous fun ζ ↦ g (z₀ + ζ)).measurable
  set e : ℝ → ℂ := circleMap 0 1 with he
  have hen (θ : ℝ) : ‖e θ‖ = 1 := by simp [he]
  have hmp (θ : ℝ) : MeasurePreserving (fun ζ : Cn n ↦ e θ • ζ) μ μ :=
    ⟨measurable_const_smul _, hcirc _ (hen θ)⟩
  have hinv (θ : ℝ) : ∫ ζ, h (e θ • ζ) ∂μ = ∫ ζ, h ζ ∂μ := by
    have := integral_map (hmp θ).measurable.aemeasurable (f := h) (μ := μ)
      hhm.aestronglyMeasurable
    rwa [(hmp θ).map_eq, eq_comm] at this
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hν
  have hprod : Integrable (Function.uncurry fun θ (ζ : Cn n) ↦ h (e θ • ζ)) (ν.prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun θ (ζ : Cn n) ↦ h (e θ • ζ))
        (ν.prod μ) := by
      have : Continuous e := continuous_circleMap 0 1
      exact (hhm.comp (by fun_prop : Continuous fun p : ℝ × Cn n ↦
        e p.1 • p.2).measurable).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun θ ↦
      (hmp θ).integrable_comp_of_integrable hhi, ?_⟩
    have h1 (θ : ℝ) : ∫ ζ, ‖h (e θ • ζ)‖ ∂μ = ∫ ζ, ‖h ζ‖ ∂μ := by
      have := integral_map (hmp θ).measurable.aemeasurable (f := fun ζ ↦ ‖h ζ‖) (μ := μ)
        hhm.norm.aestronglyMeasurable
      rwa [(hmp θ).map_eq, eq_comm] at this
    simp only [Function.uncurry_apply_pair, h1]
    exact integrable_const _
  -- almost everywhere on the circle, `T` does not vanish
  have hae : ∀ᵐ ζ ∂μ, ∀ᵐ θ ∂ν, T (z₀ + e θ • ζ) ≠ 0 := by
    have h1 : ∀ᵐ θ ∂ν, ∀ᵐ ζ ∂μ, T (z₀ + e θ • ζ) ≠ 0 :=
      ae_of_all _ fun θ ↦ (hmp θ).quasiMeasurePreserving.ae hne
    refine (Measure.ae_ae_comm ?_).1 h1
    have : Continuous e := continuous_circleMap 0 1
    exact (isOpen_ne_fun (by fun_prop : Continuous fun p : ℝ × Cn n ↦ T (z₀ + e p.1 • p.2))
      continuous_const).measurableSet
  have hmean : ∀ᵐ ζ ∂μ, 2 * Real.pi * Real.log ‖T z₀ * G z₀‖ ≤ ∫ θ, h (e θ • ζ) ∂ν := by
    filter_upwards [hae, hprod.prod_left_ae] with ζ hζ hζi
    set q : ℂ → ℂ := fun t ↦ T (z₀ + t • ζ) * G (z₀ + t • ζ) with hq
    have hqd : Differentiable ℂ q := by
      have hl : Differentiable ℂ fun t : ℂ ↦ z₀ + t • ζ := by fun_prop
      exact (hT.comp hl).mul (hG.comp hl)
    have hq0 : q 0 ≠ 0 := by simpa [hq] using hQ
    have han : AnalyticOnNhd ℂ q (closedBall 0 |(1 : ℝ)|) := fun x _ ↦ hqd.analyticAt x
    have hJ := han.log_norm_le_circleAverage_log_norm hq0
    have hq00 : q 0 = T z₀ * G z₀ := by simp [hq]
    rw [hq00, Real.circleAverage_def, smul_eq_mul, ← div_eq_inv_mul,
      le_div_iff₀' Real.two_pi_pos, intervalIntegral.integral_of_le Real.two_pi_pos.le] at hJ
    refine hJ.trans (integral_mono_ae ?_ hζi ?_)
    · have hci : CircleIntegrable (fun t ↦ Real.log ‖q t‖) 0 1 :=
        MeromorphicOn.circleIntegrable_log_norm fun x _ ↦ (hqd.analyticAt x).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hci
    filter_upwards [hζ, ae_restrict_of_ae (ae_circleMap_ne_zero hqd hq0)] with θ hθ hqθ
    have hGθ : G (z₀ + e θ • ζ) ≠ 0 := right_ne_zero_of_mul hqθ
    simp only [hq, hh, ← he, norm_mul]
    rw [Real.log_mul (norm_ne_zero_iff.2 hθ) (norm_ne_zero_iff.2 hGθ)]
    exact add_le_add le_rfl (hGg _ hGθ)
  have h1 : ∫ ζ, ∫ θ, h (e θ • ζ) ∂ν ∂μ = 2 * Real.pi * ∫ ζ, h ζ ∂μ := by
    rw [← integral_integral_swap hprod]
    simp only [hinv, integral_const, smul_eq_mul]
    simp [hν, Real.two_pi_pos.le]
  have h2 := integral_mono_ae (integrable_const _) hprod.integral_prod_right hmean
  simp only [Function.uncurry_apply_pair] at h2
  rw [integral_const, probReal_univ, one_smul, h1] at h2
  exact le_of_mul_le_mul_left h2 Real.two_pi_pos

/-- The bound of the average of `log |T| + log √(|G|² + τ²)` near the sphere. -/
private theorem integral_log_add_le {c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) {G : Cn n → ℂ}
    {g : Cn n → ℝ} (hgc : Continuous g) {τ A B R : ℝ} (hτ : 0 < τ) (hA : 0 < A) (hB : 0 ≤ B)
    {z₀ x : Cn n} (hx : ‖x - z₀‖ + ρ ≤ R)
    (hQ : ∀ z ∈ closedBall z₀ R, ‖T z * G z‖ * Real.exp (-φ z) ≤ A)
    (hTB : ∀ z ∈ closedBall z₀ R, ‖T z‖ * Real.exp (-φ z) ≤ B)
    (hg : g = fun x ↦ Real.log (‖G x‖ ^ 2 + τ ^ 2) / 2) :
    ∫ ζ, (Real.log ‖T (x + ζ)‖ + g (x + ζ)) ∂μ ≤ Real.log (A + τ * B) + (φ x + C) := by
  have := h.isProbabilityMeasure
  have hφi := integrable_comp_add_of_ae_mem_closedBall h.ae_mem h.contDiff_weight.continuous x
  have hAB : 0 < A + τ * B := by positivity
  have h1 : ∫ ζ, (Real.log ‖T (x + ζ)‖ + g (x + ζ)) ∂μ ≤
      ∫ ζ, (Real.log (A + τ * B) + φ (x + ζ)) ∂μ := by
    refine integral_mono_ae ((h.integrable x).add
      (integrable_comp_add_of_ae_mem_closedBall h.ae_mem hgc x))
      ((integrable_const _).add hφi) ?_
    filter_upwards [h.ae_mem, h.ae_ne_zero x] with ζ hζ hTne
    have hy : x + ζ ∈ closedBall z₀ R := by
      rw [mem_closedBall_zero_iff] at hζ
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    set y := x + ζ
    have hTp : 0 < ‖T y‖ := norm_pos_iff.2 hTne
    have h2 : g y ≤ Real.log (‖G y‖ + τ) := by
      have h3 : Real.log (‖G y‖ ^ 2 + τ ^ 2) ≤ Real.log ((‖G y‖ + τ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (G y)])
      rw [Real.log_pow, Nat.cast_ofNat] at h3
      simp only [hg]
      linarith
    have hGτ : 0 < ‖G y‖ + τ := by positivity
    have h4 : ‖T y‖ * (‖G y‖ + τ) ≤ (A + τ * B) * Real.exp (φ y) := by
      have h5 := hQ y hy
      have h6 := hTB y hy
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h5 h6
      rw [norm_mul] at h5
      nlinarith
    have h7 := Real.log_le_log (mul_pos hTp hGτ) h4
    rw [Real.log_mul hTp.ne' hGτ.ne', Real.log_mul hAB.ne' (Real.exp_pos _).ne',
      Real.log_exp] at h7
    exact (add_le_add le_rfl h2).trans h7
  rw [integral_add (integrable_const _) hφi, integral_const, probReal_univ, one_smul] at h1
  exact h1.trans (add_le_add le_rfl (h.integral_le x))

/-- The estimate of `norm_le_of_isDominating` with `log |G|` replaced by `log √(|G|² + τ²)`: the
maximum of `Λ + ∫ log √(|G|² + τ²) - φ - (c/2) ‖z - z₀‖²` over `B̄(z₀, R - ρ)` is attained on the
boundary. -/
private theorem log_norm_sub_le_of_isDominating {c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) (hT : Differentiable ℂ T)
    {G : Cn n → ℂ} (hG : Differentiable ℂ G) {τ A B R : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (hB0 : 0 ≤ B) (hRρ : 0 < R - ρ) {z₀ : Cn n} (hQ0 : T z₀ * G z₀ ≠ 0)
    (hQ : ∀ z ∈ closedBall z₀ R, ‖T z * G z‖ * Real.exp (-φ z) ≤ A)
    (hTB : ∀ z ∈ closedBall z₀ R, ‖T z‖ * Real.exp (-φ z) ≤ B) :
    Real.log ‖T z₀ * G z₀‖ - φ z₀ ≤ Real.log (A + τ * B) + (C - c / 2 * (R - ρ) ^ 2) := by
  have := h.isProbabilityMeasure
  have hφ := h.contDiff_weight.continuous
  set g : Cn n → ℝ := fun x ↦ Real.log (‖G x‖ ^ 2 + τ ^ 2) / 2 with hg
  have hpos (x : Cn n) : 0 < ‖G x‖ ^ 2 + τ ^ 2 := by positivity
  have han (x : Cn n) : AnalyticAt ℂ G x :=
    hG.differentiableOn.analyticAt_of_finiteDimensional (s := univ) univ_mem
  have hgd : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 G := hG.contDiff_of_finiteDimensional.restrict_scalars ℝ
    exact (((h1.norm_sq ℂ).add contDiff_const).log fun x ↦ (hpos x).ne').div_const _
  have hg0 (x v : Cn n) : 0 ≤ levi g x v := levi_half_log_nonneg (han x) hτ v
  obtain ⟨hP, hPl⟩ := contDiff_levi_integral_comp_add h.ae_mem hgd hg0
  set P : Cn n → ℝ := fun z ↦ ∫ ζ, g (z + ζ) ∂μ
  set U : Cn n → ℝ := fun z ↦ Λ z + P z + -1 * φ z + -(c / 2) * ‖z - z₀‖ ^ 2 with hU
  have hsum (z : Cn n) : Λ z + P z = ∫ ζ, (Real.log ‖T (z + ζ)‖ + g (z + ζ)) ∂μ := by
    rw [h.eq_integral, integral_add (h.integrable z)
      (integrable_comp_add_of_ae_mem_closedBall h.ae_mem hgd.continuous z)]
  have hUc : Continuous U :=
    (((h.contDiff_log.continuous.add hP.continuous).add (continuous_const.mul hφ)).add
      (by fun_prop))
  have hmax (z : Cn n) : ¬ IsLocalMax U z := by
    intro hm
    obtain ⟨v, hv, hlev⟩ := h.exists_levi z
    have h1 : ContDiffAt ℝ 2 (fun x ↦ Λ x + P x) z :=
      h.contDiff_log.contDiffAt.add hP.contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun x ↦ Λ x + P x + -1 * φ x) z :=
      h1.add (contDiffAt_const.mul h.contDiff_weight.contDiffAt)
    have h3 := levi_nonpos_of_isLocalMax
      (h2.add (contDiffAt_const.mul (contDiff_norm_sub_sq z₀).contDiffAt)) hm v
    rw [levi_add_const_mul_norm_sub_sq h2,
      levi_add h1 (contDiffAt_const.mul h.contDiff_weight.contDiffAt),
      levi_add h.contDiff_log.contDiffAt hP.contDiffAt,
      levi_const_mul (-1) h.contDiff_weight.contDiffAt, hv] at h3
    have := hPl z v
    have := h.pos
    linarith
  obtain ⟨x, hx, hxmax⟩ := (isCompact_closedBall z₀ (R - ρ)).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hRρ.le⟩ hUc.continuousOn
  have hxs : ‖x - z₀‖ = R - ρ := by
    rw [mem_closedBall, dist_eq_norm] at hx
    refine hx.antisymm (not_lt.1 fun hlt ↦ hmax x (hxmax.isLocalMax ?_))
    refine mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rwa [mem_ball, dist_eq_norm]
  have hlow : Real.log ‖T z₀ * G z₀‖ - φ z₀ ≤ U z₀ := by
    have h1 := log_norm_le_integral_circled h.ae_mem h.circled hT hG (h.ae_ne_zero z₀)
      (h.integrable z₀) hQ0 hgd.continuous fun y hy ↦ by
        have h2 : Real.log (‖G y‖ ^ 2) ≤ Real.log (‖G y‖ ^ 2 + τ ^ 2) :=
          Real.log_le_log (pow_pos (norm_pos_iff.2 hy) 2)
            (le_add_of_nonneg_right (sq_nonneg _))
        rw [Real.log_pow, Nat.cast_ofNat] at h2
        simp only [hg]
        linarith
    rw [← hsum] at h1
    simp only [hU, sub_self, norm_zero]
    linarith
  have hup : U x ≤ Real.log (A + τ * B) + (C - c / 2 * (R - ρ) ^ 2) := by
    have h1 := integral_log_add_le h hgd.continuous hτ hA hB0 (z₀ := z₀) (R := R) (x := x)
      (by linarith) hQ hTB hg
    rw [← hsum] at h1
    simp only [hU, hxs]
    linarith
  exact hlow.trans ((hxmax (mem_closedBall_self hRρ.le)).trans hup)

/-- The radius `ρ` in the domination hypothesis is nonnegative. -/
private lemma radius_nonneg_of_isDominating {c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) : 0 ≤ ρ := by
  have := h.isProbabilityMeasure
  obtain ⟨ζ, hζ⟩ := h.ae_mem.exists
  rw [mem_closedBall_zero_iff] at hζ
  exact (norm_nonneg ζ).trans hζ

/-- The maximum principle: if `Q = T G` is bounded by `A e^φ` on `B(z₀, R)` and the averages of
`log |T|` dominate `φ`, then `Q` is small at `z₀` when `R` is large. -/
theorem norm_le_of_isDominating {c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) (hT : Differentiable ℂ T)
    {G : Cn n → ℂ} (hG : Differentiable ℂ G) {A R : ℝ} (hA : 0 < A) (hR : ρ < R)
    {z₀ : Cn n} (hQ : ∀ z ∈ closedBall z₀ R, ‖T z * G z‖ * Real.exp (-φ z) ≤ A) :
    ‖T z₀ * G z₀‖ * Real.exp (-φ z₀) ≤ A * Real.exp (C - c / 2 * (R - ρ) ^ 2) := by
  have hrhs : 0 ≤ A * Real.exp (C - c / 2 * (R - ρ) ^ 2) := by positivity
  by_cases hQ0 : T z₀ * G z₀ = 0
  · simpa [hQ0] using hrhs
  have hφ := h.contDiff_weight.continuous
  have hTc := hT.continuous
  have hRρ : 0 < R - ρ := sub_pos.2 hR
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    (f := fun x ↦ ‖T x‖ * Real.exp (-φ x)) (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB z₀ (mem_closedBall_self ((radius_nonneg_of_isDominating h).trans hR.le)))
  -- the estimate with the regularisation parameter `τ`, then let `τ → 0`
  have key : ∀ τ > 0, Real.log ‖T z₀ * G z₀‖ - φ z₀ ≤
      Real.log (A + τ * B) + (C - c / 2 * (R - ρ) ^ 2) := fun τ hτ ↦
    log_norm_sub_le_of_isDominating h hT hG hτ hA hB0 hRρ hQ0 hQ
      fun y hy ↦ (Real.le_norm_self _).trans (hB y hy)
  have hlim : Tendsto (fun τ ↦ Real.log (A + τ * B) + (C - c / 2 * (R - ρ) ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.log A + (C - c / 2 * (R - ρ) ^ 2))) := by
    have h1 : ContinuousAt (fun τ ↦ Real.log (A + τ * B)) 0 :=
      (by fun_prop : ContinuousAt (fun τ ↦ A + τ * B) 0).log (by simpa using hA.ne')
    have h2 := h1.tendsto
    rw [zero_mul, add_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).add_const _
  have h1 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  have h2 := Real.exp_le_exp.2 h1
  rwa [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (norm_pos_iff.2 hQ0),
    Real.exp_log hA] at h2

/-- The extension of `F|_W` for the weight `φ + N |z - z₀|²`, given by Theorem 1. -/
private theorem exists_small_extension {m M ε N CW : ℝ} {CE : ℝ≥0}
    (hCW : ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ z v,
      leviMass (fun x ↦ Real.log ‖T x‖) z 1 v ≤ ENNReal.ofReal (CW * ‖v‖ ^ 2))
    (hCE : ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight (m + N) (M + N) φ → IsDefining T →
      IsUniformlyFlat ε T →
      (∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z 1 v ≤
        ENNReal.ofReal (1 - 1 / 2) * leviMass φ z 1 v) →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → traceNorm φ ⊤ T f < ⊤ →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          fockNorm φ ⊤ F ≤ CE * traceNorm φ ⊤ T f)
    (hN0 : 0 ≤ N) (hmN0 : 0 < m + N) (hmN : 2 * CW / volume.real (ball (0 : Cn n) 1) ≤ m + N)
    {φ : Cn n → ℝ} {T : Cn n → ℂ} (hφ : IsWeight m M φ) (hT : IsDefining T)
    (hflat : IsUniformlyFlat ε T) {F : Cn n → ℂ} (hFd : Differentiable ℂ F) (z₀ : Cn n) {s : ℝ}
    (hs0 : 0 ≤ s) (hts : traceNorm φ ⊤ T F ≤ ENNReal.ofReal s) :
    ∃ E : Cn n → ℂ, Differentiable ℂ E ∧ (∀ z ∈ zeroSet T, E z = F z) ∧
      ∀ z, ‖E z‖ * Real.exp (-(φ z + N * ‖z - z₀‖ ^ 2)) ≤ CE * s := by
  set V := volume.real (ball (0 : Cn n) 1) with hV
  have hV0 : 0 < V := volume_real_ball_pos one_pos
  set ψ : Cn n → ℝ := fun z ↦ φ z + N * ‖z - z₀‖ ^ 2 with hψ
  have hψw : IsWeight (m + N) (M + N) ψ := hφ.add_mul_norm_sub_sq hmN0 z₀
  have htr : traceNorm ψ ⊤ T F ≤ ENNReal.ofReal s := by
    refine le_trans ?_ hts
    rw [traceNorm_top, traceNorm_top]
    refine iSup₂_mono fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hdens : ∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z 1 v ≤
      ENNReal.ofReal (1 - 1 / 2) * leviMass ψ z 1 v := by
    intro z v
    refine (hCW T hT hflat z v).trans (le_trans ?_
      (mul_le_mul_right (hψw.leviMass_mem z v 1).1 _))
    have hvol : volume (ball z 1) = ENNReal.ofReal V := by
      rw [hV, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        Measure.addHaar_ball_center]
    rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hV0] at hmN
    have := mul_le_mul_of_nonneg_right hmN (sq_nonneg ‖v‖)
    linarith
  obtain ⟨E, hEd, hEF, hEn⟩ := hCE ψ T hψw hT hflat hdens F
    (isHolomorphicOn_of_differentiable hFd) (htr.trans_lt ENNReal.ofReal_lt_top)
  have hEb (z : Cn n) : ‖E z‖ * Real.exp (-ψ z) ≤ CE * s := by
    have h1 : ENNReal.ofReal (‖E z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal (CE * s) := by
      rw [ENNReal.ofReal_mul CE.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (ofReal_le_fockNorm_top ψ E z).trans (hEn.trans (mul_le_mul_right htr _))
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg CE.coe_nonneg hs0)).1 h1
  exact ⟨E, hEd, hEF, hEb⟩

/-- A radius at which the gain of `norm_le_of_isDominating` is smaller than `1 / 8`. -/
private lemma exists_radius_exp_lt {c : ℝ} (hc : 0 < c) (C ρ : ℝ) :
    ∃ R, ρ < R ∧ 8 * Real.exp (C - c / 2 * (R - ρ) ^ 2) < 1 := by
  refine ⟨ρ + √(2 * (|C| + 8) / c), lt_add_of_pos_right _ (Real.sqrt_pos.2 (by positivity)), ?_⟩
  have h1 : c / 2 * (ρ + √(2 * (|C| + 8) / c) - ρ) ^ 2 = |C| + 8 := by
    rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    field_simp
  have h2 : Real.exp (C - c / 2 * (ρ + √(2 * (|C| + 8) / c) - ρ) ^ 2) ≤ Real.exp (-8) :=
    Real.exp_le_exp.2 (by rw [h1]; linarith [le_abs_self C])
  have h3 : 8 * Real.exp (-8) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 8]
  linarith

/-- The contradiction in the proof of `fockNorm_top_le`: `F` cannot agree on `W` with an entire
function which is small on a large ball centred where `F` is large. -/
private lemma not_exists_small_extension {c C ρ R S : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (h : IsDominating c C ρ T φ Λ μ) (hT : IsDefining T)
    {F E : Cn n → ℂ} (hF : Differentiable ℂ F) (hE : Differentiable ℂ E)
    (hEF : ∀ z ∈ zeroSet T, E z = F z) (hS : 0 < S)
    (hFS : ∀ z, ‖F z‖ * Real.exp (-φ z) ≤ S) {z₀ : Cn n}
    (hz₀ : S / 2 < ‖F z₀‖ * Real.exp (-φ z₀)) (hR : ρ < R)
    (hsmall : 8 * Real.exp (C - c / 2 * (R - ρ) ^ 2) < 1)
    (hES : ∀ z ∈ closedBall z₀ R, ‖E z‖ * Real.exp (-φ z) ≤ S / 4) : False := by
  obtain ⟨G, hG, hGQ⟩ := exists_eq_mul hT isOpen_univ (Q := fun z ↦ F z - E z)
    (hF.sub hE).differentiableOn fun z _ hz ↦ by simp [hEF z hz]
  rw [differentiableOn_univ] at hG
  have hQ (z : Cn n) : T z * G z = F z - E z := (hGQ z (mem_univ z)).symm
  have h1 := norm_le_of_isDominating h hT.differentiable hG (A := 2 * S) (by positivity) hR
    (z₀ := z₀) fun z hz ↦ by
      rw [hQ]
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
      rw [add_mul]
      linarith [hFS z, hES z hz]
  have h2 : S / 4 ≤ ‖T z₀ * G z₀‖ * Real.exp (-φ z₀) := by
    rw [hQ]
    have h3 := mul_le_mul_of_nonneg_right (norm_sub_norm_le (F z₀) (E z₀))
      (Real.exp_pos (-φ z₀)).le
    rw [sub_mul] at h3
    linarith [hES z₀ (mem_closedBall_self ((radius_nonneg_of_isDominating h).trans hR.le))]
  have h4 := mul_lt_mul_of_pos_left hsmall hS
  linarith

/-- Sampling in the uniform norm, with a constant depending only on the parameters. -/
theorem fockNorm_top_le (n : ℕ) {m M ε c C ρ : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ K : ℝ≥0, ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ) (μ : Measure (Cn n)), IsWeight m M φ →
      IsDefining T → IsUniformlyFlat ε T → IsDominating c C ρ T φ Λ μ →
      ∀ F : Cn n → ℂ, MemFock φ ∞ F → fockNorm φ ∞ F ≤ K * traceNorm φ ∞ T F := by
  obtain ⟨CW, hCW0, hCW⟩ := leviMass_log_le_of_flat n hε 1
  set V := volume.real (ball (0 : Cn n) 1)
  have hV0 : 0 < V := volume_real_ball_pos one_pos
  set N : ℝ := |m| + 2 * CW / V + 1
  have hN0 : 0 ≤ N := by positivity
  have hmN : 2 * CW / V ≤ m + N := by
    have := neg_abs_le m
    linarith
  have hmN0 : 0 < m + N := by
    have := neg_abs_le m
    have : 0 ≤ 2 * CW / V := by positivity
    linarith
  obtain ⟨CE, hCE⟩ := exists_extension n (m := m + N) (M := M + N) hε one_pos
    (show (0 : ℝ) < 1 / 2 by norm_num) ENNReal.top_ne_zero
  obtain ⟨R, hRρ, hsmall⟩ := exists_radius_exp_lt hc C ρ
  set K : ℝ≥0 := 4 * (CE + 1) * (Real.exp (N * R ^ 2)).toNNReal with hK
  have hKr : (K : ℝ) = 4 * (CE + 1) * Real.exp (N * R ^ 2) := by
    simp [hK, (Real.exp_pos _).le]
  refine ⟨K, fun φ Λ T μ hφ hT hflat hdom F hF ↦ ?_⟩
  obtain ⟨hFd, hFfin⟩ := hF
  set S := (fockNorm φ ⊤ F).toReal
  set s := (traceNorm φ ⊤ T F).toReal
  have hFS : fockNorm φ ⊤ F = ENNReal.ofReal S := (ENNReal.ofReal_toReal hFfin.ne).symm
  have htfin : traceNorm φ ⊤ T F ≠ ⊤ :=
    ((traceNorm_top_le_fockNorm_top φ T F).trans_lt hFfin).ne
  have hts : traceNorm φ ⊤ T F = ENNReal.ofReal s := (ENNReal.ofReal_toReal htfin).symm
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hFle (z : Cn n) : ‖F z‖ * Real.exp (-φ z) ≤ S :=
    (ENNReal.ofReal_le_ofReal_iff hS0).1 (hFS ▸ ofReal_le_fockNorm_top φ F z)
  suffices h : S ≤ K * s by
    rw [hFS, hts, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  by_contra hcon
  rw [not_le] at hcon
  have hSpos : 0 < S := (mul_nonneg K.coe_nonneg hs0).trans_lt hcon
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, S / 2 < ‖F z₀‖ * Real.exp (-φ z₀) := by
    have h1 : ENNReal.ofReal (S / 2) < fockNorm φ ⊤ F := by
      rw [hFS, ENNReal.ofReal_lt_ofReal_iff hSpos]; linarith
    rw [fockNorm_top, lt_iSup_iff] at h1
    obtain ⟨z₀, h2⟩ := h1
    exact ⟨z₀, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h2⟩
  obtain ⟨E, hEd, hEF, hEb⟩ := exists_small_extension hCW hCE hN0 hmN0 hmN hφ hT hflat hFd
    z₀ (s := s) hs0 hts.le
  have hsmallE : CE * s * Real.exp (N * R ^ 2) ≤ S / 4 := by
    have h1 : 0 ≤ s * Real.exp (N * R ^ 2) := by positivity
    rw [hKr] at hcon
    nlinarith
  refine not_exists_small_extension hdom hT hFd hEd hEF hSpos hFle hz₀ hRρ hsmall fun z hz ↦ ?_
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖E z‖ * Real.exp (-φ z) =
      ‖E z‖ * Real.exp (-(φ z + N * ‖z - z₀‖ ^ 2)) * Real.exp (N * ‖z - z₀‖ ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1]
  refine le_trans (mul_le_mul (hEb z) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg CE.coe_nonneg hs0)) hsmallE
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hN0

end FH

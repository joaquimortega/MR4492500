/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi

/-!
# The plurisubharmonic function `log |F|`

See `blueprint/M02_LogNorm.md`.

## Implementation notes

* Integrability of `log |F|` is obtained by Fatou's lemma applied to `k (S - u_δ)`, instead of
  monotone convergence, where `u_δ = ½ log (|F|² + δ²)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

variable {F : Cn n → ℂ}

/-- The smooth regularisation `½ log (|F|² + δ²)` of `log |F|`. -/
private def logReg (F : Cn n → ℂ) (δ : ℝ) (z : Cn n) : ℝ :=
  Real.log (‖F z‖ ^ 2 + δ ^ 2) / 2

private theorem contDiff_logReg (hF : Differentiable ℂ F) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (logReg F δ) :=
  ((((hF.contDiff_of_finiteDimensional (n := 2)).restrict_scalars ℝ).norm_sq ℝ).add
    contDiff_const).log (fun z ↦ by positivity) |>.div_const _

private theorem levi_logReg_nonneg (hF : Differentiable ℂ F) {δ : ℝ} (hδ : 0 < δ)
    (z v : Cn n) : 0 ≤ levi (logReg F δ) z v :=
  levi_half_log_nonneg (hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ z
    (mem_univ _)) hδ v

private theorem log_norm_le_logReg {z : Cn n} (hz : F z ≠ 0) (δ : ℝ) :
    Real.log ‖F z‖ ≤ logReg F δ z := by
  have h : 0 < ‖F z‖ := norm_pos_iff.2 hz
  have h2 := Real.log_le_log (pow_pos h 2) (le_add_of_nonneg_right (sq_nonneg δ))
  rw [Real.log_pow] at h2
  rw [logReg]
  push_cast at h2
  linarith

private theorem logReg_le_logReg_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : Cn n) :
    logReg F δ z ≤ logReg F 1 z := by
  unfold logReg
  gcongr

private theorem tendsto_logReg {z : Cn n} (hz : F z ≠ 0) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m ↦ logReg F (d m) z) atTop (𝓝 (Real.log ‖F z‖)) := by
  have h : 0 < ‖F z‖ := norm_pos_iff.2 hz
  have h1 : Tendsto (fun m ↦ ‖F z‖ ^ 2 + d m ^ 2) atTop (𝓝 (‖F z‖ ^ 2)) := by
    simpa using (hd.pow 2).const_add (‖F z‖ ^ 2)
  have h2 := (h1.log (pow_pos h 2).ne').div_const 2
  rw [Real.log_pow] at h2
  push_cast at h2
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at h2

private theorem tendsto_logReg_of_eq_zero {z : Cn n} (hz : F z = 0) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝[>] 0)) : Tendsto (fun m ↦ logReg F (d m) z) atTop atBot := by
  have h : ∀ m, logReg F (d m) z = Real.log (d m) := fun m ↦ by
    simp [logReg, hz, Real.log_pow]
  simp_rw [h]
  exact Real.tendsto_log_nhdsGT_zero.comp hd

private theorem tendsto_one_div_nhdsGT :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun m ↦ by simp only [mem_Ioi]; positivity⟩

private theorem one_div_succ_le_one (m : ℕ) : 1 / ((m : ℝ) + 1) ≤ 1 :=
  div_le_one_of_le₀ (by simp) (by positivity)

/-- The Fatou argument: `log |F|` is integrable and `F ≠ 0` almost everywhere on every ball
around a point where `F` does not vanish. -/
private theorem ae_ne_zero_and_integrableOn (hF : Differentiable ℂ F) {z : Cn n} (hz : F z ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    (∀ᵐ ζ ∂volume.restrict (ball (0 : Cn n) R), F (z + ζ) ≠ 0) ∧
      IntegrableOn (fun ζ ↦ Real.log ‖F (z + ζ)‖) (ball 0 R) := by
  obtain ⟨k, hk⟩ := exists_isCutoff n hR (show R < 2 * R by linarith)
  have hkc := hk.isCircledKernel
  have hF' : Differentiable ℂ fun ζ ↦ F (z + ζ) := hF.comp (differentiable_id.const_add z)
  set G : Cn n → ℂ := fun ζ ↦ F (z + ζ) with hG
  have hGc : Continuous G := hF'.continuous
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : Cn n) (2 * R)).bddAbove_image
    (contDiff_logReg hF' one_pos).continuous.continuousOn
  set d : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hd0 : ∀ m, 0 < d m := fun m ↦ by positivity
  set g : ℕ → Cn n → ℝ := fun m ζ ↦ k ζ * (S - logReg G (d m) ζ) with hg
  have hg0 : ∀ m ζ, 0 ≤ g m ζ := by
    intro m ζ
    by_cases hζ : ζ ∈ tsupport k
    · refine mul_nonneg (hkc.nonneg ζ) (sub_nonneg.2 ?_)
      refine (logReg_le_logReg_one (hd0 m) (one_div_succ_le_one m) ζ).trans (hS ?_)
      exact mem_image_of_mem _ (ball_subset_closedBall (hkc.tsupport_subset hζ))
    · simp [hg, image_eq_zero_of_notMem_tsupport hζ]
  have hgc : ∀ m, Continuous (g m) := fun m ↦
    hkc.continuous.mul (continuous_const.sub (contDiff_logReg hF' (hd0 m)).continuous)
  have hbound : ∀ m, ∫⁻ ζ, ENNReal.ofReal (g m ζ)
      ≤ ENNReal.ofReal ((S - Real.log ‖G 0‖) * ∫ ζ, k ζ) := by
    intro m
    have hki : Integrable k :=
      hkc.continuous.integrable_of_hasCompactSupport hkc.hasCompactSupport
    have hgi : Integrable (g m) :=
      (hgc m).integrable_of_hasCompactSupport hkc.hasCompactSupport.mul_right
    have hui : Integrable fun ζ ↦ k ζ * logReg G (d m) ζ :=
      (hkc.continuous.mul (contDiff_logReg hF' (hd0 m)).continuous)
        |>.integrable_of_hasCompactSupport hkc.hasCompactSupport.mul_right
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall (hg0 m))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub := mul_integral_le_of_levi_nonneg hkc (u := logReg G (d m)) (z := 0)
      (contDiff_logReg hF' (hd0 m)).contDiffOn fun x _ v ↦ levi_logReg_nonneg hF' (hd0 m) x v
    simp only [zero_add] at hsub
    have hlow : Real.log ‖G 0‖ ≤ logReg G (d m) 0 :=
      log_norm_le_logReg (by simpa [hG] using hz) _
    have hsplit : ∫ ζ, g m ζ = S * (∫ ζ, k ζ) - ∫ ζ, k ζ * logReg G (d m) ζ := by
      rw [← integral_const_mul, ← integral_sub (hki.const_mul S) hui]
      exact integral_congr_ae (.of_forall fun ζ ↦ by simp only [hg]; ring)
    have := mul_le_mul_of_nonneg_right hlow (integral_nonneg (μ := volume) hkc.nonneg)
    rw [hsplit, sub_mul]
    linarith
  set h : Cn n → ℝ≥0∞ := fun ζ ↦ liminf (fun m ↦ ENNReal.ofReal (g m ζ)) atTop
  have hhm : Measurable h :=
    .liminf fun m ↦ (hgc m).measurable.ennreal_ofReal
  have hfin : ∫⁻ ζ, h ζ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := (S - Real.log ‖G 0‖) * ∫ ζ, k ζ)) ?_
    refine (lintegral_liminf_le fun m ↦ (hgc m).measurable.ennreal_ofReal).trans ?_
    exact liminf_le_of_frequently_le' (.of_forall hbound)
  have hk1 : ∀ ζ ∈ ball (0 : Cn n) R, ∀ m, g m ζ = S - logReg G (d m) ζ := fun ζ hζ m ↦ by
    simp only [hg, hk.eq_one ζ (ball_subset_closedBall hζ), one_mul]
  have hae : ∀ᵐ ζ ∂volume.restrict (ball (0 : Cn n) R), G ζ ≠ 0 ∧
      ENNReal.ofReal (S - Real.log ‖G ζ‖) = h ζ := by
    filter_upwards [ae_restrict_of_ae (ae_lt_top hhm hfin), ae_restrict_mem measurableSet_ball]
      with ζ hζfin hζ
    have hne : G ζ ≠ 0 := by
      intro h0
      refine hζfin.ne (Tendsto.liminf_eq ?_)
      refine ENNReal.tendsto_ofReal_atTop.comp ?_
      simp_rw [hk1 ζ hζ, sub_eq_add_neg]
      exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
        (tendsto_logReg_of_eq_zero h0 tendsto_one_div_nhdsGT))
    refine ⟨hne, (Tendsto.liminf_eq ?_).symm⟩
    refine ENNReal.tendsto_ofReal ?_
    simp_rw [hk1 ζ hζ]
    exact (tendsto_logReg hne tendsto_one_div_add_atTop_nhds_zero_nat).const_sub S
  refine ⟨hae.mono fun ζ hζ ↦ hζ.1, ?_⟩
  have hnn : ∀ᵐ ζ ∂volume.restrict (ball (0 : Cn n) R), 0 ≤ S - Real.log ‖G ζ‖ := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with ζ hζ hζR
    have h1 := log_norm_le_logReg (F := G) hζ.1 1
    have h2 : logReg G 1 ζ ≤ S := hS (mem_image_of_mem _
      (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hζR)))
    linarith
  have hmeas : Measurable fun ζ ↦ S - Real.log ‖G ζ‖ :=
    measurable_const.sub (Real.measurable_log.comp hGc.norm.measurable)
  have hint : IntegrableOn (fun ζ ↦ S - Real.log ‖G ζ‖) (ball 0 R) := by
    refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    rw [lintegral_congr_ae (hae.mono fun ζ hζ ↦ hζ.2)]
    exact (setLIntegral_le_lintegral _ _).trans_lt hfin.lt_top
  have hS' : IntegrableOn (fun _ : Cn n ↦ S) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  exact (hS'.sub hint).congr (.of_forall fun ζ ↦ by simp [hG])

private theorem integrableOn_ball_and_volume (hF : Differentiable ℂ F) {z : Cn n} (hz : F z ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ Real.log ‖F x‖) (ball z R) ∧ volume (zeroSet F ∩ ball z R) = 0 := by
  obtain ⟨hae, hint⟩ := ae_ne_zero_and_integrableOn hF hz hR
  have hmp := measurePreserving_add_left (volume : Measure (Cn n)) z
  have hpre : (fun ζ ↦ z + ζ) ⁻¹' ball z R = ball 0 R := by
    rw [preimage_add_ball, sub_self]
  refine ⟨(hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft z)).1 ?_, ?_⟩
  · rwa [hpre]
  · have hm : MeasurableSet (zeroSet F ∩ ball z R) :=
      (isClosed_eq hF.continuous continuous_const).measurableSet.inter measurableSet_ball
    rw [← hmp.measure_preimage hm.nullMeasurableSet, preimage_inter, hpre]
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae
    refine measure_mono_null (fun ζ hζ ↦ ?_) hae
    exact fun h ↦ h hζ.2 hζ.1

/-- `log |F|` is locally integrable if the entire function `F` is not identically zero. -/
theorem locallyIntegrable_log_norm (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) :
    LocallyIntegrable (fun z ↦ Real.log ‖F z‖) := by
  obtain ⟨z, hz⟩ := h0
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 z
  exact (integrableOn_ball_and_volume hF hz hR).1.mono_set hKR

/-- The zero set of an entire function which is not identically zero is a null set. -/
theorem volume_zeroSet (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) :
    volume (zeroSet F) = 0 := by
  obtain ⟨z, hz⟩ := h0
  have h : zeroSet F = ⋃ m : ℕ, zeroSet F ∩ ball z (m + 1) := by
    rw [← inter_iUnion, eq_comm, inter_eq_left]
    refine fun x _ ↦ mem_iUnion.2 ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x z)
    exact ⟨m, mem_ball.2 (by linarith)⟩
  rw [h, measure_iUnion_null_iff]
  exact fun m ↦ (integrableOn_ball_and_volume hF hz (by positivity)).2

/-- Dominated convergence for the regularisations against a compactly supported weight. -/
private theorem tendsto_integral_logReg_mul (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0)
    {g : Cn n → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun m : ℕ ↦ ∫ z, logReg F (1 / ((m : ℝ) + 1)) z * g z) atTop
      (𝓝 (∫ z, Real.log ‖F z‖ * g z)) := by
  have hne : ∀ᵐ z, F z ≠ 0 := by
    rw [ae_iff]
    simpa [zeroSet] using volume_zeroSet hF h0
  have hbi : Integrable fun z ↦ (|Real.log ‖F z‖| + |logReg F 1 z|) * ‖g z‖ := by
    have h1 : LocallyIntegrable fun z ↦ |Real.log ‖F z‖| + |logReg F 1 z| := by
      refine locallyIntegrable_iff.2 fun K hK ↦ ?_
      exact (((locallyIntegrable_log_norm hF h0).integrableOn_isCompact hK).norm).add
        ((contDiff_logReg hF one_pos).continuous.norm.continuousOn.integrableOn_compact hK)
    exact h1.integrable_smul_right_of_hasCompactSupport hg.norm hgc.norm
  refine tendsto_integral_of_dominated_convergence _ (fun m ↦ ?_) hbi (fun m ↦ ?_) ?_
  · exact ((contDiff_logReg hF (by positivity)).continuous.mul hg).aestronglyMeasurable
  · filter_upwards [hne] with z hz
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
    · have := log_norm_le_logReg hz (1 / ((m : ℝ) + 1))
      linarith [neg_abs_le (Real.log ‖F z‖), abs_nonneg (logReg F 1 z)]
    · have := logReg_le_logReg_one (F := F) (δ := 1 / ((m : ℝ) + 1)) (by positivity)
        (one_div_succ_le_one m) z
      linarith [le_abs_self (logReg F 1 z), abs_nonneg (Real.log ‖F z‖)]
  · filter_upwards [hne] with z hz
    exact (tendsto_logReg hz tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _

/-- `√-1 ∂∂̄ log |F| ≥ 0` in the sense of currents. -/
theorem integral_log_norm_mul_levi_nonneg (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0)
    {χ : Cn n → ℝ} (hχ : IsTest univ χ) (hχ0 : ∀ z, 0 ≤ χ z) (v : Cn n) :
    0 ≤ ∫ z, Real.log ‖F z‖ * levi χ z v := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by norm_cast)
  refine ge_of_tendsto' (tendsto_integral_logReg_mul hF h0 (continuous_levi hχ2 v)
    (hasCompactSupport_levi_apply hχ.hasCompactSupport v)) fun m ↦ ?_
  have hd : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  rw [integral_mul_levi isOpen_univ (contDiff_logReg hF hd).contDiffOn hχ]
  exact integral_nonneg fun z ↦ mul_nonneg (levi_logReg_nonneg hF hd z v) (hχ0 z)

/-- `log |F|` is pluriharmonic where `F ≠ 0`. -/
theorem integral_log_norm_mul_levi_eq_zero {U : Set (Cn n)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (h0 : ∀ z ∈ U, F z ≠ 0) {χ : Cn n → ℝ} (hχ : IsTest U χ)
    (v : Cn n) : ∫ z, Real.log ‖F z‖ * levi χ z v = 0 := by
  have ha := hF.analyticOnNhd_of_finiteDimensional hU
  have hu : ContDiffOn ℝ 2 (fun z ↦ Real.log ‖F z‖) U := fun z hz ↦
    ((((ha z hz).contDiffAt (n := 2)).restrict_scalars ℝ).norm ℝ (h0 z hz)
      |>.log (norm_ne_zero_iff.2 (h0 z hz))).contDiffWithinAt
  rw [integral_mul_levi hU hu hχ]
  refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ U
  · simp [levi_log_norm_eq_zero (ha z hz) (h0 z hz)]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ.tsupport_subset h)]

/-- Sub-mean value inequality for `log |F|` and a circled kernel, at a point with `F z ≠ 0`. -/
theorem log_norm_mul_integral_le (hF : Differentiable ℂ F) {z : Cn n} (hz : F z ≠ 0) {R : ℝ}
    {k : Cn n → ℝ} (hk : IsCircledKernel R k) :
    Real.log ‖F z‖ * ∫ ζ, k ζ ≤ ∫ ζ, k ζ * Real.log ‖F (z + ζ)‖ := by
  have hF' : Differentiable ℂ fun ζ ↦ F (z + ζ) := hF.comp (differentiable_id.const_add z)
  set G : Cn n → ℂ := fun ζ ↦ F (z + ζ) with hG
  have hG0 : G 0 ≠ 0 := by simpa [hG] using hz
  have h := tendsto_integral_logReg_mul hF' ⟨0, hG0⟩ hk.continuous hk.hasCompactSupport
  have hcomm : ∫ ζ, k ζ * Real.log ‖F (z + ζ)‖ = ∫ ζ, Real.log ‖G ζ‖ * k ζ := by
    simp_rw [mul_comm (k _), hG]
  rw [hcomm]
  refine ge_of_tendsto' h fun m ↦ ?_
  have hd : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hsub := mul_integral_le_of_levi_nonneg hk (u := logReg G (1 / ((m : ℝ) + 1))) (z := 0)
    (contDiff_logReg hF' hd).contDiffOn fun x _ v ↦ levi_logReg_nonneg hF' hd x v
  simp only [zero_add] at hsub
  have hlow : Real.log ‖F z‖ ≤ logReg G (1 / ((m : ℝ) + 1)) 0 := by
    simpa [hG] using log_norm_le_logReg (F := G) hG0 (1 / ((m : ℝ) + 1))
  refine (mul_le_mul_of_nonneg_right hlow (integral_nonneg hk.nonneg)).trans (hsub.trans_eq ?_)
  simp_rw [mul_comm (k _)]

end FH

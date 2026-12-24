/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.FlatMass
public import FockHypersurfaces.Norms

/-!
# Smooth weights adapted to the density hypotheses

See `blueprint/M13_RegularPair.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A smooth weight `φ` and a smooth function `L` such that `φ - L` is a strictly plurisubharmonic
weight and `log |T| - L` is a singularity along `W = {T = 0}`: it is `≤ 0`, and `≥ -C` at distance
`≥ η` from `W`. -/
structure IsRegularPair (c M C η : ℝ) (T : Cn n → ℂ) (φ L : Cn n → ℝ) : Prop where
  contDiff_weight : ContDiff ℝ ∞ φ
  contDiff_log : ContDiff ℝ ∞ L
  pos : 0 < c
  weight_mem : ∀ z v, levi φ z v ∈ Icc 0 (M * ‖v‖ ^ 2)
  log_mem : ∀ z v, levi L z v ∈ Icc 0 (M * ‖v‖ ^ 2)
  le_sub : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v - levi L z v
  norm_le : ∀ z, ‖T z‖ ≤ Real.exp (L z)
  le_norm : ∀ z, (∀ w ∈ zeroSet T, η ≤ dist z w) → Real.exp (L z) ≤ C * ‖T z‖

/-- A weight stays a weight if the upper bound is increased. -/
private lemma IsWeight.mono_upper {m M M' : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (h : M ≤ M') :
    IsWeight m M' φ :=
  ⟨hφ.continuous, hφ.pos, hφ.le_integral, fun χ hχ h0 v ↦
    (hφ.integral_le χ hχ h0 v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (integral_nonneg h0)⟩

private lemma exists_inner_radius (d : ℕ) {V r a : ℝ} (hV : 0 < V) (hr : 0 < r) (M : ℝ)
    (ha : 0 < a) : ∃ r₁ ∈ Ioo 0 r, M * (r ^ d * V - r₁ ^ d * V) < a * (r₁ ^ d * V) := by
  have hcont : Continuous fun t : ℝ ↦ a * (t ^ d * V) - M * (r ^ d * V - t ^ d * V) := by
    fun_prop
  have hpos : 0 < a * (r ^ d * V) - M * (r ^ d * V - r ^ d * V) := by
    rw [sub_self, mul_zero, sub_zero]; positivity
  have hev := (hcont.continuousWithinAt (s := Iio r) (x := r)).tendsto.eventually_const_lt hpos
  obtain ⟨t, ht, ht'⟩ := (hev.and (Ioo_mem_nhdsLT hr)).exists
  exact ⟨t, ht', by linarith⟩

private lemma exists_outer_radius (d : ℕ) {V r a : ℝ} (hV : 0 < V) (hr : 0 < r) (M : ℝ)
    (ha : 0 < a) : ∃ r₂, r < r₂ ∧ M * (r₂ ^ d * V - r ^ d * V) < a * (r ^ d * V) ∧
      r₂ ^ d * V < 2 * (r ^ d * V) := by
  have h1 : Continuous fun t : ℝ ↦ M * (t ^ d * V - r ^ d * V) := by fun_prop
  have h2 : Continuous fun t : ℝ ↦ t ^ d * V := by fun_prop
  have hrd : 0 < r ^ d * V := by positivity
  have hev1 := (h1.continuousWithinAt (s := Ioi r) (x := r)).tendsto.eventually_lt_const
    (u := a * (r ^ d * V)) (by simp only [sub_self, mul_zero]; positivity)
  have hev2 := (h2.continuousWithinAt (s := Ioi r) (x := r)).tendsto.eventually_lt_const
    (u := 2 * (r ^ d * V)) (by linarith)
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  exact ⟨t, ht, ht1, ht2⟩

private lemma levi_inv_mul {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) (K : ℝ) (z v : Cn n) :
    levi (fun x ↦ K⁻¹ * g x) z v = levi g z v / K := by
  rw [levi_const_mul _ (contDiff_infty.1 hg 2).contDiffAt, inv_mul_eq_div]

/-- The normalised average of a weight with a cut-off is uniformly close to the weight. -/
private lemma IsWeight.abs_inv_mul_avg_sub_le {m M r₁ r₂ : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (hM : 0 ≤ M) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (hK : 0 < ∫ ζ, k ζ) (z : Cn n) :
    |(∫ ζ, k ζ)⁻¹ * avg k φ z - φ z| ≤ M * r₂ ^ 2 :=
  abs_inv_mul_sub_le hK (hφ.abs_avg_sub_le hM hk z)

/-- The estimates for the averages used in `exists_isRegularPair`. -/
private lemma regular_estimates {m M r r₁ c Δb : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ}
    (hφ : IsWeight m M φ) (hM : 0 ≤ M) (hT : IsDefining T) (hr₁ : 0 < r₁) (hr₁r : r₁ < r)
    {k : Cn n → ℝ} (hk : IsCutoff r₁ r k) (hc : 0 ≤ c) (hc1 : c ≤ 1) (z v : Cn n)
    (hdens : leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤ ENNReal.ofReal (1 - c) * leviMass φ z r v)
    (hΔ : M * (volume.real (ball (0 : Cn n) r) - volume.real (ball (0 : Cn n) r₁)) ≤ Δb)
    (hΔb : Δb ≤ c * m / 2 * ∫ ζ, k ζ) :
    0 ≤ levi (avg k fun x ↦ Real.log ‖T x‖) z v ∧
    levi (avg k φ) z v ≤ M * ‖v‖ ^ 2 * (∫ ζ, k ζ) ∧
    c * m / 2 * ‖v‖ ^ 2 * (∫ ζ, k ζ) ≤
      levi (avg k φ) z v - levi (avg k fun x ↦ Real.log ‖T x‖) z v := by
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have h0 := hT.exists_ne_zero
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hT.differentiable h0
  have hktest := hk.isTest.to_univ
  have hm := hφ.pos
  set K := ∫ ζ, k ζ with hKdef
  have ha := hφ.levi_avg_mem hktest (fun ζ ↦ (hk.mem_Icc ζ).1) z v
  rw [← hKdef] at ha
  have hb : 0 ≤ levi (avg k u) z v := by
    rw [levi_avg hktest hui]
    exact integral_log_norm_mul_levi_nonneg hT.differentiable h0
      (hk.isTest.comp_sub_univ z) (fun _ ↦ (hk.mem_Icc _).1) v
  refine ⟨hb, ha.2, ?_⟩
  have hΔ0 : 0 ≤ volume.real (ball (0 : Cn n) r) - volume.real (ball (0 : Cn n) r₁) :=
    sub_nonneg.2 (measureReal_mono (ball_subset_ball hr₁r.le) measure_ball_lt_top.ne)
  set Δ := volume.real (ball (0 : Cn n) r) - volume.real (ball (0 : Cn n) r₁)
  have hK0 : 0 ≤ K := integral_nonneg fun ζ ↦ (hk.mem_Icc ζ).1
  have ha0 : 0 ≤ levi (avg k φ) z v := le_trans (by positivity) ha.1
  set X := levi (avg k φ) z v + M * ‖v‖ ^ 2 * Δ with hX
  have hX0 : 0 ≤ X := by positivity
  have hb' : levi (avg k u) z v ≤ (1 - c) * X := by
    have h1c : 0 ≤ 1 - c := by linarith
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h1c hX0), ENNReal.ofReal_mul h1c]
    exact (ofReal_levi_avg_log_le hT.differentiable h0 hk z v).trans
      (hdens.trans (mul_le_mul_right (hφ.leviMass_le_add hr₁ hr₁r hk z v) _))
  have h1 : c * (m * ‖v‖ ^ 2 * K) ≤ c * levi (avg k φ) z v := mul_le_mul_of_nonneg_left ha.1 hc
  have h2 : M * Δ * ‖v‖ ^ 2 ≤ c * m / 2 * K * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hΔ.trans hΔb) (sq_nonneg _)
  have h3 : 0 ≤ c * (M * ‖v‖ ^ 2 * Δ) := by positivity
  rw [hX] at hb'
  linarith

/-- The density hypothesis of Theorem 1 at one scale `r` gives a regular pair. -/
theorem exists_isRegularPair (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c) :
    ∃ c' M' C₁ : ℝ, 0 < c' ∧ ∀ η > 0, ∃ C : ℝ, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ),
      IsWeight m M φ → IsDefining T → IsUniformlyFlat ε T →
      (∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
        ENNReal.ofReal (1 - c) * leviMass φ z r v) →
      ∃ φ' L : Cn n → ℝ, IsRegularPair c' M' C η T φ' L ∧ ∀ z, |φ' z - φ z| ≤ C₁ := by
  set c₁ := min c (1 / 2)
  have hc₁0 : 0 < c₁ := lt_min hc (by norm_num)
  have hc₁1 : c₁ ≤ 1 / 2 := min_le_right _ _
  set m₁ : ℝ := if 0 < m then m else 1 with hm₁
  have hm₁0 : 0 < m₁ := by
    rw [hm₁]; split_ifs with h
    exacts [h, one_pos]
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  -- the radius of the plateau of the cut-off
  set d := Module.finrank ℝ (Cn n)
  set V := volume.real (ball (0 : Cn n) 1)
  have hV0 : 0 < V := volume_real_ball_pos one_pos
  obtain ⟨r₁, hr₁, hsmall⟩ := exists_inner_radius d hV0 hr M'
    (show 0 < c₁ * m₁ / 2 by positivity)
  obtain ⟨k, hk⟩ := exists_isCutoff n hr₁.1 hr₁.2
  set K := ∫ ζ, k ζ with hKdef
  have hK : 0 < K := hk.integral_pos hr₁.1
  have hKV : r₁ ^ d * V ≤ K := by
    rw [← volume_real_ball hr₁.1]; exact hk.integral_mem_Icc.1
  refine ⟨c₁ * m₁ / 2, M', M' * r ^ 2, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨C₂, hsing⟩ := singularity_bounds n hε hr₁.1 hη hk
  refine ⟨Real.exp (C₂ / K), fun φ T hφ hT hflat hdens ↦ ?_⟩
  have hm : m₁ = m := by rw [hm₁, ite_eq_left hφ.pos]
  have hφ' : IsWeight m M' φ := hφ.mono_upper (le_max_left _ _)
  have h0 := hT.exists_ne_zero
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hT.differentiable h0
  have hsmφ := contDiff_avg hk.isTest.to_univ hφ.continuous.locallyIntegrable
  have hsmu := contDiff_avg hk.isTest.to_univ hui
  have hΔ' : M' * (volume.real (ball (0 : Cn n) r) - volume.real (ball (0 : Cn n) r₁)) ≤
      c₁ * m₁ / 2 * (r₁ ^ d * V) := by
    rw [volume_real_ball hr, volume_real_ball hr₁.1]; exact hsmall.le
  have key (z v : Cn n) :
      0 ≤ levi (avg k u) z v ∧ levi (avg k φ) z v ≤ M' * ‖v‖ ^ 2 * K ∧
      c₁ * m₁ / 2 * ‖v‖ ^ 2 * K ≤ levi (avg k φ) z v - levi (avg k u) z v := by
    rw [hm] at hΔ' ⊢
    refine regular_estimates hφ' hM'0 hT hr₁.1 hr₁.2 hk hc₁0.le (by linarith) z v
      ((hdens z v).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) hΔ'
      (mul_le_mul_of_nonneg_left hKV (by have := hφ.pos; positivity))
    linarith [min_le_left c (1 / 2)]
  refine ⟨fun x ↦ K⁻¹ * avg k φ x, fun x ↦ K⁻¹ * avg k u x,
    ⟨contDiff_const.mul hsmφ, contDiff_const.mul hsmu, by positivity, fun z v ↦ ?_,
      fun z v ↦ ?_, fun z v ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩, fun z ↦ ?_⟩
  · rw [levi_inv_mul hsmφ]
    obtain ⟨hb, haM, hab⟩ := key z v
    have : 0 ≤ c₁ * m₁ / 2 * ‖v‖ ^ 2 * K := by positivity
    exact ⟨div_nonneg (by linarith) hK.le, (div_le_iff₀ hK).2 haM⟩
  · rw [levi_inv_mul hsmu]
    obtain ⟨hb, haM, hab⟩ := key z v
    have : 0 ≤ c₁ * m₁ / 2 * ‖v‖ ^ 2 * K := by positivity
    exact ⟨div_nonneg hb hK.le, (div_le_iff₀ hK).2 (by linarith)⟩
  · rw [levi_inv_mul hsmφ, levi_inv_mul hsmu, ← sub_div, le_div_iff₀ hK]
    exact (key z v).2.2
  · by_cases hz : T z = 0
    · rw [hz, norm_zero]; positivity
    have h := (hsing T hT hflat z hz).1
    rw [← hKdef, ← le_div_iff₀ hK, div_eq_inv_mul] at h
    exact (Real.exp_log (norm_pos_iff.2 hz)).symm.le.trans (Real.exp_le_exp.2 h)
  · have hzT : T z ≠ 0 := fun h ↦ by
      have := hz z h
      rw [dist_self] at this
      exact absurd this (not_le.2 hη)
    have h := (hsing T hT hflat z hzT).2 hz
    rw [← hKdef] at h
    have h' : K⁻¹ * avg k u z ≤ C₂ / K + Real.log ‖T z‖ := by
      rw [inv_mul_eq_div, div_add' _ _ _ hK.ne', div_le_div_iff_of_pos_right hK]
      linarith
    refine (Real.exp_le_exp.2 h').trans_eq ?_
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 hzT)]
  · exact hφ'.abs_inv_mul_avg_sub_le hM'0 hk hK z

/-- The hypothesis under which sampling is proved: `Λ` is an average of `log |T|` over a circled
probability measure `μ`, and at every point the Levi form of `Λ` exceeds that of `φ` by at least
`c` in some direction. -/
structure IsDominating (c C ρ : ℝ) (T : Cn n → ℂ) (φ Λ : Cn n → ℝ) (μ : Measure (Cn n)) :
    Prop where
  contDiff_weight : ContDiff ℝ 2 φ
  contDiff_log : ContDiff ℝ 2 Λ
  pos : 0 < c
  isProbabilityMeasure : IsProbabilityMeasure μ
  ae_mem : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ
  circled : ∀ a : ℂ, ‖a‖ = 1 → μ.map (fun ζ ↦ a • ζ) = μ
  ae_ne_zero : ∀ z, ∀ᵐ ζ ∂μ, T (z + ζ) ≠ 0
  integrable : ∀ z, Integrable (fun ζ ↦ Real.log ‖T (z + ζ)‖) μ
  eq_integral : ∀ z, Λ z = ∫ ζ, Real.log ‖T (z + ζ)‖ ∂μ
  integral_le : ∀ z, ∫ ζ, φ (z + ζ) ∂μ ≤ φ z + C
  exists_levi : ∀ z, ∃ v : Cn n, ‖v‖ = 1 ∧ levi φ z v + c ≤ levi Λ z v

/-- The probability measure with density `k / ∫k`. -/
private def kernelMeasure (k : Cn n → ℝ) : Measure (Cn n) :=
  volume.withDensity fun ζ ↦ ENNReal.ofReal (k ζ / ∫ ξ, k ξ)

private lemma integral_kernelMeasure {k : Cn n → ℝ} (hk : Continuous k) (h0 : ∀ ζ, 0 ≤ k ζ)
    (g : Cn n → ℝ) : ∫ ζ, g ζ ∂kernelMeasure k = (∫ ζ, k ζ * g ζ) / ∫ ξ, k ξ := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
    (hk.div_const _).measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_div]
  congr 1 with ζ
  rw [ENNReal.toReal_ofReal (div_nonneg (h0 _) (integral_nonneg h0)), smul_eq_mul,
    div_mul_eq_mul_div]

private lemma map_smul_kernelMeasure {k : Cn n → ℝ} (hk : Continuous k)
    (hc : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ) (a : ℂ) (ha : ‖a‖ = 1) :
    (kernelMeasure k).map (fun ζ ↦ a • ζ) = kernelMeasure k := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  let e : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { (LinearEquiv.smulOfUnit (R := ℂ) (M := Cn n) (Units.mk0 a ha0)).restrictScalars ℝ with
      norm_map' := fun x ↦ by
        change ‖a • x‖ = ‖x‖
        rw [norm_smul, ha, one_mul] }
  have he : (fun ζ : Cn n ↦ a • ζ) = e := rfl
  have hm : Measurable fun ζ ↦ ENNReal.ofReal (k ζ / ∫ ξ, k ξ) :=
    (hk.div_const _).measurable.ennreal_ofReal
  ext s hs
  rw [he, Measure.map_apply e.continuous.measurable hs, kernelMeasure,
    withDensity_apply _ (e.continuous.measurable hs), withDensity_apply _ hs,
    ← e.measurePreserving.setLIntegral_comp_preimage hs hm]
  congr 1 with ζ
  rw [← he]
  simp only [hc a ha]

private lemma integrable_kernelMeasure {k : Cn n → ℝ} (hk : Continuous k) (h0 : ∀ ζ, 0 ≤ k ζ)
    (g : Cn n → ℝ) (h : Integrable (fun ζ ↦ k ζ * g ζ)) : Integrable g (kernelMeasure k) := by
  rw [kernelMeasure, integrable_withDensity_iff (hk.div_const _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (h.div_const (∫ ξ, k ξ)).congr (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (h0 _) (integral_nonneg h0))]
  ring

private lemma isProbabilityMeasure_kernelMeasure {k : Cn n → ℝ} (hk : Integrable k)
    (h0 : ∀ ζ, 0 ≤ k ζ) (hK : 0 < ∫ ζ, k ζ) : IsProbabilityMeasure (kernelMeasure k) := by
  refine ⟨?_⟩
  rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hk.div_const _)
      (ae_of_all _ fun ζ ↦ div_nonneg (h0 ζ) hK.le), integral_div,
    div_self hK.ne', ENNReal.ofReal_one]

/-- The integral of a translate against `kernelMeasure k` is the normalised average. -/
private lemma integral_comp_add_kernelMeasure {k : Cn n → ℝ} (hk : Continuous k)
    (h0 : ∀ ζ, 0 ≤ k ζ) (g : Cn n → ℝ) (z : Cn n) :
    ∫ ζ, g (z + ζ) ∂kernelMeasure k = (∫ ζ, k ζ)⁻¹ * avg k g z := by
  rw [integral_kernelMeasure hk h0, avg, inv_mul_eq_div]

/-- The normalised averages of `φ` and of `log |T|` with a cut-off `k` satisfy the domination
hypothesis as soon as their Levi forms differ in some direction. -/
private lemma isDominating_kernelMeasure {c C r₁ r₂ : ℝ} {T : Cn n → ℂ} (hT : IsDefining T)
    {φ k : Cn n → ℝ} (hφ : Continuous φ) (hk : IsCutoff r₁ r₂ k) (hr₁ : 0 < r₁) (hc : 0 < c)
    (hC : ∀ z, |(∫ ζ, k ζ)⁻¹ * avg k φ z - φ z| ≤ C)
    (hlevi : ∀ z, ∃ v : Cn n, ‖v‖ = 1 ∧ levi (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x) z v + c ≤
      levi (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k (fun y ↦ Real.log ‖T y‖) x) z v) :
    IsDominating c C r₂ T (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x)
      (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k (fun y ↦ Real.log ‖T y‖) x) (kernelMeasure k) := by
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hT.differentiable hT.exists_ne_zero
  have hkc : Continuous k := hk.isTest.contDiff.continuous
  have hk0 (ζ : Cn n) : 0 ≤ k ζ := (hk.mem_Icc ζ).1
  have hK : 0 < ∫ ζ, k ζ := hk.integral_pos hr₁
  set φ' : Cn n → ℝ := fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x
  set Λ : Cn n → ℝ := fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k u x with hΛdef
  have hφ2 : ContDiff ℝ 2 φ' := contDiff_infty.1
    (contDiff_const.mul (contDiff_avg hk.isTest.to_univ hφ.locallyIntegrable)) 2
  have hΛ2 : ContDiff ℝ 2 Λ :=
    contDiff_infty.1 (contDiff_const.mul (contDiff_avg hk.isTest.to_univ hui)) 2
  have hint {g : Cn n → ℝ} (hg : Continuous g) (z : Cn n) :
      Integrable (fun ζ ↦ g (z + ζ)) (kernelMeasure k) :=
    integrable_kernelMeasure hkc hk0 _ (hk.isTest.integrable_mul_comp_add hg z)
  have hprob : IsProbabilityMeasure (kernelMeasure k) :=
    isProbabilityMeasure_kernelMeasure hk.isTest.integrable hk0 hK
  refine ⟨hφ2, hΛ2, hc, hprob, ?_, map_smul_kernelMeasure hkc hk.circled, fun z ↦ ?_,
    fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, hlevi⟩
  · rw [kernelMeasure, ae_withDensity_iff (hkc.div_const _).measurable.ennreal_ofReal]
    refine ae_of_all _ fun ζ hζ ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine (hk.norm_lt_of_ne_zero fun h ↦ hζ ?_).le
    rw [h, zero_div, ENNReal.ofReal_zero]
  · exact (withDensity_absolutelyContinuous _ _).ae_le
      ((measurePreserving_add_left volume z).quasiMeasurePreserving.ae hT.ae_ne_zero)
  · exact integrable_kernelMeasure hkc hk0 _
      (hk.isTest.integrable_mul_comp_add_of_locallyIntegrable hui z)
  · change Λ z = ∫ ζ, u (z + ζ) ∂kernelMeasure k
    rw [integral_comp_add_kernelMeasure hkc hk0, hΛdef]
  · have h1 : ∫ ζ, φ' (z + ζ) ∂kernelMeasure k ≤ ∫ ζ, (φ (z + ζ) + C) ∂kernelMeasure k :=
      integral_mono (hint hφ2.continuous z) ((hint hφ z).add (integrable_const _))
        fun ζ ↦ by linarith [(abs_le.1 (hC (z + ζ))).2]
    rw [integral_add (hint hφ z) (integrable_const _), integral_comp_add_kernelMeasure hkc hk0 φ,
      integral_const, probReal_univ, one_smul] at h1
    exact h1

/-- The estimate in one direction used in `exists_isDominating`. Here `v₀` stands for the volume
of `B(0, r)`. -/
private lemma dominating_estimate {m M r r₂ c v₀ : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ}
    (hφ : IsWeight m M φ) (hm : 0 < m) (hT : IsDefining T) (hr : 0 < r)
    {k : Cn n → ℝ} (hk : IsCutoff r r₂ k) (hc : 0 < c) {z v : Cn n} (hv : v ≠ 0)
    (hd : ENNReal.ofReal (1 + c) * leviMass φ z r v ≤
      leviMass (fun x ↦ Real.log ‖T x‖) z r v)
    (hsmall : M * (volume.real (ball (0 : Cn n) r₂) - volume.real (ball (0 : Cn n) r)) ≤
      c * m / 4 * v₀)
    (hK : ∫ ζ, k ζ ≤ 2 * v₀) (hv₀ : v₀ = volume.real (ball (0 : Cn n) r)) :
    levi (avg k φ) z v + 3 * c * m / 8 * ‖v‖ ^ 2 * (∫ ζ, k ζ) ≤
      levi (avg k fun x ↦ Real.log ‖T x‖) z v := by
  have hv₀0 : 0 < v₀ := hv₀ ▸ volume_real_ball_pos hr
  have hfin : leviMass φ z r v ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hφ.leviMass_mem z v r).2
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  set P := (leviMass φ z r v).toReal with hP
  have hPlow : m * ‖v‖ ^ 2 * v₀ ≤ P := by
    have h := ENNReal.toReal_mono hfin (hφ.leviMass_mem z v r).1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Measure.addHaar_ball_center volume z r, ← measureReal_def, ← hv₀] at h
  have hb : (1 + c) * P ≤ levi (avg k fun x ↦ Real.log ‖T x‖) z v := by
    have h := hd.trans (leviMass_log_le hT.differentiable hT.exists_ne_zero hk z v)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), ← hP,
      ENNReal.ofReal_le_ofReal_iff'] at h
    rcases h with h | h
    · exact h
    · have hcP : 0 < (1 + c) * P := by
        have : 0 < ‖v‖ := norm_pos_iff.2 hv
        exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hPlow)
      exact absurd h (not_le.2 hcP)
  have ha := hφ.levi_avg_le_add hr hk z v
  rw [← hP] at ha
  have h1 := mul_le_mul_of_nonneg_left hPlow hc.le
  have h2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖v‖)
  have h3 : 3 * c * m / 8 * ‖v‖ ^ 2 * (∫ ζ, k ζ) ≤ 3 * c * m / 8 * ‖v‖ ^ 2 * (2 * v₀) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  linarith

/-- Normalisation of the direction in which the Levi forms differ. -/
private lemma exists_unit_direction {φ Λ : Cn n → ℝ} {z v : Cn n} {c : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hΛ : ContDiff ℝ 2 Λ) (hv : v ≠ 0)
    (h : levi φ z v + c * ‖v‖ ^ 2 ≤ levi Λ z v) :
    ∃ w : Cn n, ‖w‖ = 1 ∧ levi φ z w + c ≤ levi Λ z w := by
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set a : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with ha'
  have han : ‖a‖ = ‖v‖⁻¹ := by
    rw [ha', Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  refine ⟨a • v, by rw [norm_smul, han, inv_mul_cancel₀ hvn], ?_⟩
  rw [levi_smul hφ.contDiffAt, levi_smul hΛ.contDiffAt, han]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ‖v‖⁻¹)
  have e : ‖v‖⁻¹ ^ 2 * (c * ‖v‖ ^ 2) = c := by field_simp
  rw [mul_add, e] at h'
  exact h'

/-- The density hypothesis of Theorem 2 at one scale `r` gives the domination hypothesis. -/
theorem exists_isDominating (n : ℕ) {m M r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ c' C C₁ ρ : ℝ, 0 < c' ∧ 0 ≤ ρ ∧ ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ →
      IsDefining T →
      (∀ z, ∃ v ≠ 0, ENNReal.ofReal (1 + c) * leviMass φ z r v ≤
        leviMass (fun x ↦ Real.log ‖T x‖) z r v) →
      ∃ (φ' Λ : Cn n → ℝ) (μ : Measure (Cn n)), IsDominating c' C ρ T φ' Λ μ ∧
        IsWeight m M φ' ∧ ∀ z, |φ' z - φ z| ≤ C₁ := by
  set m₁ : ℝ := if 0 < m then m else 1 with hm₁
  have hm₁0 : 0 < m₁ := by
    rw [hm₁]; split_ifs with h
    exacts [h, one_pos]
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set d := Module.finrank ℝ (Cn n)
  set V := volume.real (ball (0 : Cn n) 1)
  have hV0 : 0 < V := volume_real_ball_pos one_pos
  obtain ⟨r₂, hr₂, hsmall, htwo⟩ := exists_outer_radius d hV0 hr M'
    (show 0 < c * m₁ / 4 by positivity)
  obtain ⟨k, hk⟩ := exists_isCutoff n hr hr₂
  set K := ∫ ζ, k ζ with hKdef
  have hK : 0 < K := hk.integral_pos hr
  have hK2 : K ≤ 2 * (r ^ d * V) := by
    have := hk.integral_mem_Icc.2
    rw [volume_real_ball (hr.trans hr₂)] at this
    exact this.trans htwo.le
  refine ⟨3 * c * m₁ / 8, M' * r₂ ^ 2, M' * r₂ ^ 2, r₂, by positivity, (hr.trans hr₂).le,
    fun φ T hφ hT hdens ↦ ?_⟩
  have hm : m₁ = m := by rw [hm₁, ite_eq_left hφ.pos]
  have hφ' : IsWeight m M' φ := hφ.mono_upper (le_max_left _ _)
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have hui : LocallyIntegrable u :=
    locallyIntegrable_log_norm hT.differentiable hT.exists_ne_zero
  have hk0 (ζ : Cn n) : 0 ≤ k ζ := (hk.mem_Icc ζ).1
  have hsmφ := contDiff_avg hk.isTest.to_univ hφ.continuous.locallyIntegrable
  have hsmu := contDiff_avg hk.isTest.to_univ hui
  set φ' : Cn n → ℝ := fun x ↦ K⁻¹ * avg k φ x with hφ'def
  set Λ : Cn n → ℝ := fun x ↦ K⁻¹ * avg k u x with hΛdef
  have hφ2 : ContDiff ℝ 2 φ' := contDiff_infty.1 (contDiff_const.mul hsmφ) 2
  have hΛ2 : ContDiff ℝ 2 Λ := contDiff_infty.1 (contDiff_const.mul hsmu) 2
  have hclose (z : Cn n) : |φ' z - φ z| ≤ M' * r₂ ^ 2 :=
    hφ'.abs_inv_mul_avg_sub_le hM'0 hk hK z
  have hdir (z : Cn n) : ∃ w : Cn n, ‖w‖ = 1 ∧ levi φ' z w + 3 * c * m₁ / 8 ≤ levi Λ z w := by
    obtain ⟨v, hv, hd⟩ := hdens z
    have hab := dominating_estimate (v₀ := r ^ d * V) hφ' (hm ▸ hm₁0) hT hr hk hc hv hd
      (by rw [volume_real_ball hr, volume_real_ball (hr.trans hr₂), ← hm]; exact hsmall.le)
      hK2 (volume_real_ball hr).symm
    rw [← hKdef, ← hm] at hab
    have hv' : levi φ' z v + 3 * c * m₁ / 8 * ‖v‖ ^ 2 ≤ levi Λ z v := by
      rw [hφ'def, hΛdef, levi_inv_mul hsmφ, levi_inv_mul hsmu, div_add' _ _ _ hK.ne',
        div_le_div_iff_of_pos_right hK]
      exact hab
    exact exists_unit_direction hφ2 hΛ2 hv hv'
  exact ⟨φ', Λ, kernelMeasure k, isDominating_kernelMeasure hT hφ.continuous hk hr
      (by positivity) hclose hdir,
    (isWeight_iff_of_contDiff hφ2).2 ⟨hφ.pos, fun z v ↦
      hφ.levi_inv_mul_avg_mem hk.isTest.to_univ hk0 hK z v⟩, hclose⟩

end FH

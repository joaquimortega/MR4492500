/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.BasicEstimate
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The weighted measure `e^{-φ} dV` and limits in `L²`

Auxiliary facts for Hörmander's theorem, see `blueprint/M05_Hormander.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The `j`-th coordinate vector of `ℂⁿ`. -/
abbrev cbasis (j : Fin n) : Cn n := EuclideanSpace.single j 1

/-- The measure `e^{-φ} dV`. -/
def wMeas (φ : Cn n → ℝ) : Measure (Cn n) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-φ z))

/-- Lebesgue measure is absolutely continuous with respect to `e^{-φ} dV`. -/
theorem volume_ac_wMeas {φ : Cn n → ℝ} (hφ : Continuous φ) : volume ≪ wMeas φ := by
  refine withDensity_absolutelyContinuous' (by fun_prop) (.of_forall fun z ↦ ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- `e^{-φ} dV` is absolutely continuous with respect to Lebesgue measure. -/
theorem wMeas_ac_volume (φ : Cn n → ℝ) : wMeas φ ≪ volume := by
  exact withDensity_absolutelyContinuous _ _

/-- `e^{-φ} dV` is locally finite for continuous `φ`. -/
theorem isLocallyFiniteMeasure_wMeas {φ : Cn n → ℝ} (hφ : Continuous φ) :
    IsLocallyFiniteMeasure (wMeas φ) := by
  exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)

/-- The integral with respect to `e^{-φ} dV` as a weighted Lebesgue integral. -/
theorem integral_wMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Cn n → ℝ}
    (hφ : Continuous φ) (f : Cn n → E) :
    ∫ z, f z ∂wMeas φ = ∫ z, Real.exp (-φ z) • f z := by
  rw [wMeas, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Integrability with respect to `e^{-φ} dV` as weighted Lebesgue integrability. -/
theorem integrable_wMeas_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Cn n → ℝ} (hφ : Continuous φ) (f : Cn n → E) :
    Integrable f (wMeas φ) ↔ Integrable fun z ↦ Real.exp (-φ z) • f z := by
  rw [wMeas, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Membership in `L²(e^{-φ} dV)` in terms of the weighted square integral. -/
theorem memLp_two_wMeas_iff {E : Type*} [NormedAddCommGroup E]
    {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → E} (hf : AEStronglyMeasurable f volume) :
    MemLp f 2 (wMeas φ) ↔ Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z) := by
  have hf' : AEStronglyMeasurable f (wMeas φ) := hf.mono_ac (wMeas_ac_volume φ)
  rw [memLp_two_iff_integrable_sq_norm hf', integrable_wMeas_iff hφ]
  simp only [smul_eq_mul, mul_comm]

/-- `e^{x} e^{-x} = 1` in `ℂ`. -/
theorem ofReal_exp_mul_exp_neg (x : ℝ) : (Real.exp x : ℂ) * (Real.exp (-x) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]

/-- If `f` is square integrable for the weight `φ`, then `f e^{-φ/2}` is in `L²(dV)`. -/
theorem memLp_two_mul_exp_neg_half {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : AEStronglyMeasurable f volume)
    (hi : Integrable fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) :
    MemLp (fun z ↦ f z * (Real.exp (-φ z / 2) : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z / 2) : ℂ)) volume :=
    hf.mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hi.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_natCast_mul]
  ring_nf

/-- A compactly supported continuous multiple of a weighted `L²` function is in `L²(dV)`. -/
theorem memLp_mul_of_wMeas {φ : Cn n → ℝ} (hφ : Continuous φ) {f χ : Cn n → ℂ}
    (hf : MemLp f 2 (wMeas φ)) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    MemLp (fun z ↦ χ z * f z) 2 volume := by
  have hfm : AEStronglyMeasurable f volume :=
    hf.aestronglyMeasurable.mono_ac (volume_ac_wMeas hφ)
  have h := (memLp_two_wMeas_iff hφ hfm).1 hf
  have hg := memLp_two_mul_exp_neg_half hφ hfm h
  have hw : MemLp (fun z ↦ χ z * (Real.exp (φ z / 2) : ℂ)) ∞ volume :=
    (show Continuous fun z ↦ χ z * (Real.exp (φ z / 2) : ℂ) by fun_prop).memLp_of_hasCompactSupport
      hc.mul_right
  refine (hg.mul hw (r := 2)).ae_eq (.of_forall fun z ↦ ?_)
  have h1 : (Real.exp (φ z / 2) : ℂ) * (Real.exp (-φ z / 2) : ℂ) = 1 := by
    rw [neg_div]
    exact ofReal_exp_mul_exp_neg _
  simp only [Pi.mul_apply]
  linear_combination (χ z * f z) * h1

/-- A function in `L²(e^{-φ} dV)`, `φ` continuous, is locally integrable. -/
theorem locallyIntegrable_of_wMeas {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Cn n → ℂ}
    (hf : MemLp f 2 (wMeas φ)) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨χ, hχ1, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have h := memLp_mul_of_wMeas hφ hf (χ := fun z ↦ (χ z : ℂ))
    (continuous_ofReal.comp χ.continuous) (hχc.comp_left ofReal_zero)
  refine ((h.locallyIntegrable one_le_two).integrableOn_isCompact hK).congr_fun (fun z hz ↦ ?_)
    hK.measurableSet
  simp [hχ1 hz]

/-- `L²(dV)` convergence of a sequence of functions. -/
def TendstoL2 {E : Type*} [NormedAddCommGroup E] (f : ℕ → Cn n → E) (g : Cn n → E) : Prop :=
  Tendsto (fun k ↦ eLpNorm (f k - g) 2 volume) atTop (𝓝 0)

/-- Weighted `L²` norms converge along `L²` convergent sequences with a common compact support. -/
theorem tendsto_integral_sq_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Cn n → E} {g : Cn n → E} {K : Set (Cn n)} (hK : IsCompact K) {w : Cn n → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0)
    (h : TendstoL2 f g) :
    Tendsto (fun k ↦ ∫ z, ‖f k z‖ ^ 2 * w z) atTop (𝓝 (∫ z, ‖g z‖ ^ 2 * w z)) := by
  set s : Cn n → ℝ := K.indicator fun z ↦ Real.sqrt (w z) with hs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.sqrt).continuousOn
  have hsm : AEStronglyMeasurable s volume :=
    (hw.sqrt).aestronglyMeasurable.indicator hK.measurableSet
  have hsC : ∀ z, ‖s z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [hs, indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
    · rw [hs, indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  have hsL : MemLp s ∞ volume := memLp_top_of_bound hsm _ (.of_forall hsC)
  have hmem : ∀ u : Cn n → E, MemLp u 2 volume → MemLp (fun z ↦ s z • u z) 2 volume :=
    fun u hu ↦ MemLp.smul hsL hu
  have hnorm : ∀ u : Cn n → E, (∀ z ∉ K, u z = 0) → ∀ hu : MemLp u 2 volume,
      ∫ z, ‖u z‖ ^ 2 * w z = ‖(hmem u hu).toLp _‖ ^ 2 := by
    intro u hus hu
    have h2 : ∫ z, ‖u z‖ ^ 2 * w z = ∫ z, ‖s z • u z‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ K
      · dsimp only
        rw [hs, indicator_of_mem hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hw0 z), mul_comm]
      · simp [hus z hz]
    rw [h2, MemLp.norm_toLp_sq]
  have hlim : Tendsto (fun k ↦ (hmem _ (hf k)).toLp _) atTop (𝓝 ((hmem g hg).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hb : Tendsto (fun k ↦ ENNReal.ofReal (max C 0) * eLpNorm (f k - g) 2 volume) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      fun k ↦ ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hmem _ (hf k)).sub (hmem g hg)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
    simp only [Pi.sub_apply, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hsC z) (norm_nonneg _)
  rw [hnorm g hgs hg]
  simp only [fun k ↦ hnorm (f k) (hfs k) (hf k)]
  exact hlim.norm.pow 2

end FH

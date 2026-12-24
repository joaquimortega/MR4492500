/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.LogNorm

/-!
# Averages of weights, and the mass of `√-1 ∂∂̄u`

See `blueprint/M11_Kernel.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-! ### Test functions and cut-offs -/

/-- A test function is integrable. -/
theorem IsTest.integrable {χ : Cn n → ℝ} {U : Set (Cn n)} (hχ : IsTest U χ) : Integrable χ :=
  hχ.contDiff.continuous.integrable_of_hasCompactSupport hχ.hasCompactSupport

/-- A test function on `U` is a test function on `ℂⁿ`. -/
theorem IsTest.to_univ {χ : Cn n → ℝ} {U : Set (Cn n)} (hχ : IsTest U χ) : IsTest univ χ :=
  ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩

/-- The difference of two test functions is a test function. -/
theorem IsTest.sub {χ χ' : Cn n → ℝ} (hχ : IsTest univ χ) (hχ' : IsTest univ χ') :
    IsTest univ (fun x ↦ χ x - χ' x) :=
  ⟨hχ.contDiff.sub hχ'.contDiff, hχ.hasCompactSupport.sub hχ'.hasCompactSupport, subset_univ _⟩

/-- A translate of a test function is a test function. -/
theorem IsTest.comp_sub_univ {k : Cn n → ℝ} {U : Set (Cn n)} (hk : IsTest U k) (z : Cn n) :
    IsTest univ (fun x ↦ k (x - z)) :=
  ⟨hk.contDiff.comp (contDiff_id.sub contDiff_const),
    hk.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), subset_univ _⟩

/-- The translate by `z` of a test function on `B(0, r)` is a test function on `B(z, r)`. -/
theorem IsTest.comp_sub {k : Cn n → ℝ} {r : ℝ} (hk : IsTest (ball 0 r) k) (z : Cn n) :
    IsTest (ball z r) (fun x ↦ k (x - z)) := by
  refine ⟨(hk.comp_sub_univ z).contDiff, (hk.comp_sub_univ z).hasCompactSupport, ?_⟩
  change tsupport (k ∘ Homeomorph.subRight z) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro x hx
  simpa [dist_eq_norm] using hk.tsupport_subset hx

/-- The integrand of an average of a continuous function against a test function is
integrable. -/
theorem IsTest.integrable_mul_comp_add {k g : Cn n → ℝ} {U : Set (Cn n)} (hk : IsTest U k)
    (hg : Continuous g) (z : Cn n) : Integrable (fun ζ ↦ k ζ * g (z + ζ)) :=
  (hk.contDiff.continuous.mul (hg.comp (continuous_const.add continuous_id))
    ).integrable_of_hasCompactSupport hk.hasCompactSupport.mul_right

/-- The integrand of an average of a locally integrable function against a test function is
integrable. -/
theorem IsTest.integrable_mul_comp_add_of_locallyIntegrable {k u : Cn n → ℝ} {U : Set (Cn n)}
    (hk : IsTest U k) (hu : LocallyIntegrable u) (z : Cn n) :
    Integrable (fun ζ ↦ k ζ * u (z + ζ)) := by
  have h : Integrable (fun y ↦ k (y - z) * u y) :=
    hu.integrable_smul_left_of_hasCompactSupport (g := fun y ↦ k (y - z))
      (hk.comp_sub_univ z).contDiff.continuous (hk.comp_sub_univ z).hasCompactSupport
  have h' := h.comp_add_left z
  simp only [add_sub_cancel_left] at h'
  exact h'

/-- A cut-off vanishes outside its outer ball. -/
theorem IsCutoff.norm_lt_of_ne_zero {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k)
    {ζ : Cn n} (h : k ζ ≠ 0) : ‖ζ‖ < r₂ := by
  simpa using hk.isTest.tsupport_subset (subset_tsupport k h)

/-! ### Volumes of balls -/

/-- The volume of `B(0, r)` in terms of the volume of the unit ball. -/
theorem volume_real_ball {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : Cn n) r) =
      r ^ Module.finrank ℝ (Cn n) * volume.real (ball (0 : Cn n) 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume (0 : Cn n) hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- A ball of positive radius has positive volume. -/
theorem volume_real_ball_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball (0 : Cn n) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Cn n) hr).ne' measure_ball_lt_top.ne

private lemma integral_le_volume_real {χ : Cn n → ℝ} {z : Cn n} {r : ℝ}
    (hχ : IsTest (ball z r) χ) (h1 : ∀ x, χ x ≤ 1) :
    ∫ x, χ x ≤ volume.real (ball (0 : Cn n) r) := by
  rw [← Measure.addHaar_real_ball_center volume z r,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z r)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ.tsupport_subset h)]
  refine (setIntegral_mono_on hχ.integrable.integrableOn
    (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun x _ ↦ h1 x).trans ?_
  simp

private lemma volume_real_le_integral {χ : Cn n → ℝ} {U : Set (Cn n)} (hχ : IsTest U χ)
    (h0 : ∀ x, 0 ≤ χ x) {z : Cn n} {r : ℝ} (h1 : ∀ x ∈ ball z r, χ x = 1) :
    volume.real (ball (0 : Cn n) r) ≤ ∫ x, χ x := by
  have h2 : ∫ x in ball z r, χ x = volume.real (ball z r) := by
    rw [setIntegral_congr_fun measurableSet_ball h1]
    simp
  rw [← Measure.addHaar_real_ball_center volume z r, ← h2]
  exact setIntegral_le_integral hχ.integrable (ae_of_all _ h0)

/-- A cut-off has integral between the volumes of the two balls. -/
theorem IsCutoff.integral_mem_Icc {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    ∫ ζ, k ζ ∈ Icc (volume.real (ball (0 : Cn n) r₁)) (volume.real (ball (0 : Cn n) r₂)) :=
  ⟨volume_real_le_integral hk.isTest (fun x ↦ (hk.mem_Icc x).1)
      fun x hx ↦ hk.eq_one x (ball_subset_closedBall hx),
    integral_le_volume_real hk.isTest fun x ↦ (hk.mem_Icc x).2⟩

private lemma IsCutoff.comp_sub_eq_one {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k)
    (z : Cn n) : ∀ x ∈ ball z r₁, k (x - z) = 1 := fun x hx ↦
  hk.eq_one _ (by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hx).le)

/-- `χ ≤ k(· - z)` if `χ ≤ 1` is supported in `B(z, r₁)` and `k` is a cut-off for `(r₁, r₂)`. -/
private lemma IsCutoff.le_comp_sub {r₁ r₂ : ℝ} {k χ : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k)
    {z : Cn n} (hχ : IsTest (ball z r₁) χ) (h1 : ∀ x, χ x ≤ 1) (x : Cn n) : χ x ≤ k (x - z) := by
  by_cases h : χ x = 0
  · rw [h]; exact (hk.mem_Icc _).1
  · rw [hk.comp_sub_eq_one z x (hχ.tsupport_subset (subset_tsupport χ h))]
    exact h1 x

/-! ### The Levi form -/

/-- The squared distance to a point is smooth. -/
theorem contDiff_norm_sub_sq {k : WithTop ℕ∞} (a : Cn n) :
    ContDiff ℝ k (fun x : Cn n ↦ ‖x - a‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℂ

/-- The Levi form after adding a multiple of the squared distance to a point. -/
theorem levi_add_const_mul_norm_sub_sq {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (a : ℝ) (x₀ v : Cn n) :
    levi (fun x ↦ u x + a * ‖x - x₀‖ ^ 2) z v = levi u z v + a * ‖v‖ ^ 2 := by
  have hsq : ContDiffAt ℝ 2 (fun x : Cn n ↦ ‖x - x₀‖ ^ 2) z :=
    (contDiff_norm_sub_sq x₀).contDiffAt
  rw [levi_add hu (contDiffAt_const.mul hsq), levi_const_mul a hsq, levi_norm_sub_sq]

/-- The Levi form is additive on smooth functions. -/
theorem levi_sub {u u' : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u') (z v : Cn n) :
    levi (fun y ↦ u y - u' y) z v = levi u z v - levi u' z v := by
  have h : ContDiffAt ℝ 2 u z := (contDiff_infty.1 hu 2).contDiffAt
  have h' : ContDiffAt ℝ 2 u' z := (contDiff_infty.1 hu' 2).contDiffAt
  have he : (fun y ↦ u y - u' y) = fun y ↦ u y + (-1) * u' y := by funext y; ring
  rw [he, levi_add h (contDiffAt_const.mul h'), levi_const_mul _ h']
  ring

/-- The pairing of a locally integrable function with the Levi form of a test function is
integrable. -/
theorem integrable_mul_levi {u χ : Cn n → ℝ} {U : Set (Cn n)} (hu : LocallyIntegrable u)
    (hχ : IsTest U χ) (v : Cn n) : Integrable (fun x ↦ u x * levi χ x v) :=
  hu.integrable_smul_right_of_hasCompactSupport (continuous_levi (contDiff_infty.1 hχ.contDiff 2) v)
    (hasCompactSupport_levi_apply hχ.hasCompactSupport v)

/-- The pairing with the Levi form is additive in the test function. -/
theorem integral_mul_levi_sub {u χ χ' : Cn n → ℝ} (hu : LocallyIntegrable u)
    (hχ : IsTest univ χ) (hχ' : IsTest univ χ') (v : Cn n) :
    ∫ x, u x * levi (fun y ↦ χ y - χ' y) x v =
      (∫ x, u x * levi χ x v) - ∫ x, u x * levi χ' x v := by
  rw [← integral_sub (integrable_mul_levi hu hχ v) (integrable_mul_levi hu hχ' v)]
  congr 1 with x
  rw [levi_sub hχ.contDiff hχ'.contDiff, mul_sub]

/-- The Levi form commutes with translations. -/
theorem levi_comp_sub (k : Cn n → ℝ) (z x v : Cn n) :
    levi (fun y ↦ k (y - z)) x v = levi k (x - z) v := by
  have h1 : fderiv ℝ (fun y ↦ k (y - z)) = fun y ↦ fderiv ℝ k (y - z) := by
    funext y; exact fderiv_comp_sub z
  simp only [levi, h1, fderiv_comp_sub]

/-! ### Differentiation of convolutions -/

private lemma contDiff_dir {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) (v : Cn n) :
    ContDiff ℝ ∞ (fun a ↦ fderiv ℝ g a v) :=
  (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma fderiv_reflect {g : Cn n → ℝ} (hg : Differentiable ℝ g) (a v : Cn n) :
    fderiv ℝ (fun y ↦ g (-y)) a v = -fderiv ℝ g (-a) v := by
  have h := (hg (-a)).hasFDerivAt.comp a (hasFDerivAt_id a).neg
  change fderiv ℝ (g ∘ Neg.neg) a v = _
  rw [show (g ∘ Neg.neg) = g ∘ fun x : Cn n ↦ -x from rfl]
  rw [show fderiv ℝ (g ∘ fun x : Cn n ↦ -x) a = _ from h.fderiv]
  simp

private lemma fderiv_fderiv_apply {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) (a v w : Cn n) :
    fderiv ℝ (fderiv ℝ g) a v w = fderiv ℝ (fun y ↦ fderiv ℝ g y w) a v := by
  have h : DifferentiableAt ℝ (fderiv ℝ g) a :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt
  rw [fderiv_clm_apply h (differentiableAt_const w)]
  simp

/-- Differentiation of `z ↦ ∫ u(x) g(x - z) dx` in the direction `v`. -/
private lemma fderiv_integral_translate {u g : Cn n → ℝ} (hu : LocallyIntegrable u)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z v : Cn n) :
    fderiv ℝ (fun w ↦ ∫ x, u x * g (x - w)) z v =
      ∫ x, u x * -(fderiv ℝ g (x - z) v) := by
  set gc : Cn n → ℝ := fun y ↦ g (-y) with hgc
  have hgcd : ContDiff ℝ ∞ gc := hg.comp contDiff_neg
  have hgcc : HasCompactSupport gc := hc.comp_homeomorph (Homeomorph.neg (Cn n))
  have hconv : (fun w ↦ ∫ x, u x * g (x - w)) =
      MeasureTheory.convolution u gc (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext w
    simp [convolution_def, gc, neg_sub]
  have hd := hgcc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu
    (hgcd.of_le (by exact_mod_cast le_top)) z
  rw [hconv, hd.fderiv, convolution_precompR_apply _ hu (hgcc.fderiv ℝ)
    ((hgcd.fderiv_right (m := ∞) le_rfl).continuous), convolution_def]
  congr 1 with x
  have : fderiv ℝ gc (z - x) v = -fderiv ℝ g (x - z) v := by
    rw [hgc, fderiv_reflect (hg.differentiable (by simp)), neg_sub]
  simp [this]

private lemma contDiff_integral_translate {u g : Cn n → ℝ} (hu : LocallyIntegrable u)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun w ↦ ∫ x, u x * g (x - w)) := by
  have hconv : (fun w ↦ ∫ x, u x * g (x - w)) =
      MeasureTheory.convolution u (fun y ↦ g (-y)) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext w
    simp [convolution_def, neg_sub]
  rw [hconv]
  exact HasCompactSupport.contDiff_convolution_right _
    (hc.comp_homeomorph (Homeomorph.neg (Cn n))) hu (hg.comp contDiff_neg)

/-! ### Averages -/

/-- The average `z ↦ ∫ k(ζ) u(z + ζ) dζ`. -/
def avg (k u : Cn n → ℝ) (z : Cn n) : ℝ :=
  ∫ ζ, k ζ * u (z + ζ)

private lemma avg_eq (k u : Cn n → ℝ) : avg k u = fun z ↦ ∫ x, u x * k (x - z) := by
  funext z
  rw [avg, ← integral_sub_right_eq_self (fun ζ ↦ k ζ * u (z + ζ)) z]
  congr 1 with x
  rw [add_sub_cancel, mul_comm]

/-- The average of a locally integrable function against a test function is smooth. -/
theorem contDiff_avg {k u : Cn n → ℝ} (hk : IsTest univ k) (hu : LocallyIntegrable u) :
    ContDiff ℝ ∞ (avg k u) := by
  rw [avg_eq]
  exact contDiff_integral_translate hu hk.contDiff hk.hasCompactSupport

/-- The Levi form of an average, as a pairing with the Levi form of the translated kernel. -/
theorem levi_avg {k u : Cn n → ℝ} (hk : IsTest univ k) (hu : LocallyIntegrable u) (z v : Cn n) :
    levi (avg k u) z v = ∫ x, u x * levi (fun y ↦ k (y - z)) x v := by
  have hsm := contDiff_avg hk hu
  rw [avg_eq] at hsm ⊢
  have key (w : Cn n) : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ x, u x * k (x - z))) z w w =
      ∫ x, u x * fderiv ℝ (fderiv ℝ k) (x - z) w w := by
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ ∫ x, u x * k (x - z)) y w) =
        fun y ↦ ∫ x, u x * (fun a ↦ -(fderiv ℝ k a w)) (x - y) := by
      funext y
      exact fderiv_integral_translate hu hk.contDiff hk.hasCompactSupport y w
    rw [fderiv_fderiv_apply hsm, h1, fderiv_integral_translate hu
      (g := fun a ↦ -(fderiv ℝ k a w)) (contDiff_dir hk.contDiff w).neg
      (hk.hasCompactSupport.fderiv_apply ℝ w).neg]
    congr 1 with x
    rw [fderiv_fderiv_apply hk.contDiff, fderiv_fun_neg]
    simp
  have hint (w : Cn n) : Integrable (fun x ↦ u x * fderiv ℝ (fderiv ℝ k) (x - z) w w) := by
    refine hu.integrable_smul_right_of_hasCompactSupport
      (g := fun x ↦ fderiv ℝ (fderiv ℝ k) (x - z) w w) ?_ ?_
    · exact ((((hk.contDiff.fderiv_right (m := ∞) le_rfl).continuous_fderiv (by simp)).comp
        (continuous_id.sub continuous_const)).clm_apply continuous_const).clm_apply
        continuous_const
    · exact ((hk.hasCompactSupport.fderiv ℝ |>.fderiv ℝ).comp_homeomorph
        (Homeomorph.subRight z)).comp_left
        (g := fun L : Cn n →L[ℝ] Cn n →L[ℝ] ℝ ↦ L w w) rfl
  simp_rw [levi_comp_sub]
  unfold levi
  rw [key, key, ← integral_add (hint v) (hint (I • v)), ← integral_div]
  congr 1 with x
  ring

/-- The bounds of the Levi form of an averaged weight. -/
theorem IsWeight.levi_avg_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {k : Cn n → ℝ}
    (hk : IsTest univ k) (hk0 : ∀ ζ, 0 ≤ k ζ) (z v : Cn n) :
    levi (avg k φ) z v ∈ Icc (m * ‖v‖ ^ 2 * ∫ ζ, k ζ) (M * ‖v‖ ^ 2 * ∫ ζ, k ζ) := by
  rw [levi_avg hk hφ.continuous.locallyIntegrable]
  have ht := hk.comp_sub_univ z
  have h1 := hφ.le_integral _ ht (fun x ↦ hk0 _) v
  have h2 := hφ.integral_le _ ht (fun x ↦ hk0 _) v
  rw [integral_sub_right_eq_self k z] at h1 h2
  exact ⟨h1, h2⟩

/-- The average of a weight, divided by the integral of the kernel, satisfies the Levi bounds of
the weight. -/
theorem IsWeight.levi_inv_mul_avg_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    {k : Cn n → ℝ} (hk : IsTest univ k) (hk0 : ∀ ζ, 0 ≤ k ζ) (hK : 0 < ∫ ζ, k ζ) (z v : Cn n) :
    levi (fun x ↦ (∫ ζ, k ζ)⁻¹ * avg k φ x) z v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2) := by
  have hsm := contDiff_avg hk hφ.continuous.locallyIntegrable
  rw [levi_const_mul _ (contDiff_infty.1 hsm 2).contDiffAt, inv_mul_eq_div]
  have := hφ.levi_avg_mem hk hk0 z v
  exact ⟨(le_div_iff₀ hK).2 this.1, (div_le_iff₀ hK).2 this.2⟩

/-- An estimate of `a - b K` gives an estimate of `a / K - b`. -/
theorem abs_inv_mul_sub_le {a b C K : ℝ} (hK : 0 < K) (h : |a - b * K| ≤ C * K) :
    |K⁻¹ * a - b| ≤ C := by
  have : K⁻¹ * a - b = (a - b * K) / K := by field_simp
  rwa [this, abs_div, abs_of_pos hK, div_le_iff₀ hK]

/-- A weight is uniformly approximated on balls by smooth functions with the same Levi bounds. -/
private lemma IsWeight.exists_smooth_near {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (z : Cn n) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Cn n → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x v, levi ψ x v ∈ Icc (m * ‖v‖ ^ 2) (M * ‖v‖ ^ 2)) ∧
      ∀ x ∈ closedBall z R, |ψ x - φ x| ≤ δ := by
  have huc := (isCompact_closedBall z (R + 1)).uniformContinuousOn_of_continuous
    hφ.continuous.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff_le.1 huc δ hδ
  set ε := min η 1
  have hε0 : 0 < ε := lt_min hη one_pos
  obtain ⟨k, hk⟩ := exists_isCutoff n (half_pos hε0) (half_lt_self hε0)
  set K := ∫ ζ, k ζ with hKdef
  have hK : 0 < K := hk.integral_pos (half_pos hε0)
  have hk' : IsTest univ k := hk.isTest.to_univ
  have hsm := contDiff_avg hk' hφ.continuous.locallyIntegrable
  refine ⟨fun x ↦ K⁻¹ * avg k φ x, contDiff_const.mul hsm,
    hφ.levi_inv_mul_avg_mem hk' (fun ζ ↦ (hk.mem_Icc ζ).1) hK, fun x hx ↦ ?_⟩
  have hint : Integrable (fun ζ ↦ k ζ * φ (x + ζ)) :=
    hk.isTest.integrable_mul_comp_add hφ.continuous x
  refine abs_inv_mul_sub_le hK ?_
  rw [avg, hKdef, ← integral_const_mul (φ x),
    ← integral_sub hint (hk.isTest.integrable.const_mul _), ← Real.norm_eq_abs,
    ← integral_const_mul δ]
  refine norm_integral_le_of_norm_le (hk.isTest.integrable.const_mul _)
    (ae_of_all _ fun ζ ↦ ?_)
  rw [mul_comm (φ x), ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hk.mem_Icc ζ).1, mul_comm δ]
  by_cases hz : k ζ = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left ?_ (hk.mem_Icc ζ).1
  have hζ : ‖ζ‖ < ε := hk.norm_lt_of_ne_zero hz
  have h1 : x ∈ closedBall z (R + 1) := closedBall_subset_closedBall (by linarith) hx
  have h2 : x + ζ ∈ closedBall z (R + 1) := by
    rw [mem_closedBall] at hx ⊢
    have := dist_triangle (x + ζ) x z
    rw [dist_self_add_left] at this
    linarith [min_le_right η 1]
  have := h _ h2 _ h1 (by rw [dist_self_add_left]; exact hζ.le.trans (min_le_left _ _))
  rwa [Real.dist_eq] at this

/-- Averaging changes a weight by a bounded amount. -/
theorem IsWeight.abs_avg_sub_le {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (hM : 0 ≤ M)
    {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z : Cn n) :
    |avg k φ z - φ z * ∫ ζ, k ζ| ≤ M * r₂ ^ 2 * ∫ ζ, k ζ := by
  have hK : 0 ≤ ∫ ζ, k ζ := integral_nonneg fun ζ ↦ (hk.mem_Icc ζ).1
  have hker := hk.isCircledKernel
  have hsupp (ζ : Cn n) (h : k ζ ≠ 0) : ‖ζ‖ < r₂ := hk.norm_lt_of_ne_zero h
  have hint {g : Cn n → ℝ} (hg : Continuous g) : Integrable (fun ζ ↦ k ζ * g (z + ζ)) :=
    hk.isTest.integrable_mul_comp_add hg z
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set K := ∫ ζ, k ζ with hKdef
  set δ' := δ / (2 * K + 1)
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨ψ, hψ, hψm, hψc⟩ := hφ.exists_smooth_near z (max r₂ 0) hδ'0
  have hnear (ζ : Cn n) (h : k ζ ≠ 0) : |ψ (z + ζ) - φ (z + ζ)| ≤ δ' := by
    refine hψc _ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hsupp ζ h).le.trans (le_max_left _ _)
  have hz : |ψ z - φ z| ≤ δ' := hψc _ (mem_closedBall_self (le_max_right _ _))
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_infty.1 hψ 2
  have hI : |(∫ ζ, k ζ * ψ (z + ζ)) - avg k φ z| ≤ δ' * K := by
    rw [avg, ← integral_sub (hint hψ.continuous) (hint hφ.continuous), ← Real.norm_eq_abs,
      hKdef, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hk.isTest.integrable.const_mul _)
      (ae_of_all _ fun ζ ↦ ?_)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk.mem_Icc ζ).1, mul_comm δ']
    by_cases h : k ζ = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hnear ζ h) (hk.mem_Icc ζ).1
  have hlow : ψ z * K ≤ ∫ ζ, k ζ * ψ (z + ζ) :=
    mul_integral_le_of_levi_nonneg hker hψ2.contDiffOn fun x _ v ↦
      le_trans (by have := hφ.pos; positivity) (hψm x v).1
  have hup : (∫ ζ, k ζ * ψ (z + ζ)) - ψ z * K ≤ M * r₂ ^ 2 * K := by
    set q : Cn n → ℝ := fun x ↦ M * ‖x - z‖ ^ 2 with hq
    have hq2 : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sub_sq z)
    have h := mul_integral_le_of_levi_nonneg hker (u := fun x ↦ (-1) * ψ x + q x) (z := z)
      ((contDiff_const.mul hψ2).add hq2).contDiffOn (fun x _ v ↦ by
        rw [hq, levi_add_const_mul_norm_sub_sq (contDiffAt_const.mul hψ2.contDiffAt),
          levi_const_mul _ hψ2.contDiffAt]
        linarith [(hψm x v).2])
    simp only [add_comm ((-1) * ψ _)] at h
    have hqc : Continuous q := hq2.continuous
    have hsplit : (∫ ζ, k ζ * (q (z + ζ) + (-1) * ψ (z + ζ))) =
        (∫ ζ, k ζ * q (z + ζ)) - ∫ ζ, k ζ * ψ (z + ζ) := by
      rw [← integral_sub (hint hqc) (hint hψ.continuous)]
      congr 1 with ζ
      ring
    have hqz : q z = 0 := by simp [hq]
    have hqle : (∫ ζ, k ζ * q (z + ζ)) ≤ M * r₂ ^ 2 * K := by
      rw [hKdef, ← integral_const_mul]
      refine integral_mono (hint hqc) (hk.isTest.integrable.const_mul _) fun ζ ↦ ?_
      simp only [hq, add_sub_cancel_left]
      by_cases h : k ζ = 0
      · simp [h]
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hk.mem_Icc ζ).1
        gcongr
        exact (hsupp ζ h).le
    rw [hsplit, hqz, ← hKdef] at h
    linarith
  have hmain : |(∫ ζ, k ζ * ψ (z + ζ)) - ψ z * K| ≤ M * r₂ ^ 2 * K := by
    rw [abs_of_nonneg (by linarith)]
    exact hup
  have hzK : |ψ z * K - φ z * K| ≤ δ' * K := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right hz hK
  have hfin : 2 * (δ' * K) ≤ δ := by
    have h1 : δ' * (2 * K + 1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  rw [abs_le] at hI hmain hzK ⊢
  constructor <;> linarith [hI.1, hI.2, hmain.1, hmain.2, hzK.1, hzK.2]

/-- The upper bound of a weight is positive if there is a direction `v ≠ 0`. -/
private lemma IsWeight.upper_nonneg {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (v : Cn n) :
    0 ≤ M * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨k, hk⟩ := exists_isCutoff n one_pos one_lt_two
  have h0 : ∀ x, 0 ≤ k x := fun x ↦ (hk.mem_Icc x).1
  have hK := hk.integral_pos one_pos
  have h1 := hφ.le_integral _ hk.isTest.to_univ h0 v
  have h2 := hφ.integral_le _ hk.isTest.to_univ h0 v
  have h3 : 0 ≤ m * ‖v‖ ^ 2 := by have := hφ.pos; positivity
  exact nonneg_of_mul_nonneg_left (le_trans (mul_nonneg h3 hK.le) (h1.trans h2)) hK

private lemma ofReal_le_leviMass {u χ : Cn n → ℝ} {z : Cn n} {r : ℝ} (hχ : IsTest (ball z r) χ)
    (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (v : Cn n) :
    ENNReal.ofReal (∫ x, u x * levi χ x v) ≤ leviMass u z r v :=
  le_iSup₂_of_le χ hχ (le_iSup_of_le h01 le_rfl)

/-- The mass of `√-1 ∂∂̄φ` in a ball lies between the bounds given by the weight. -/
theorem IsWeight.leviMass_mem {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (z v : Cn n)
    (r : ℝ) : leviMass φ z r v ∈
      Icc (ENNReal.ofReal (m * ‖v‖ ^ 2) * volume (ball z r))
        (ENNReal.ofReal (M * ‖v‖ ^ 2) * volume (ball z r)) := by
  have hM := hφ.upper_nonneg v
  have hm : 0 ≤ m * ‖v‖ ^ 2 := by have := hφ.pos; positivity
  have hvol (r : ℝ) : ENNReal.ofReal (volume.real (ball (0 : Cn n) r)) = volume (ball z r) := by
    rw [ofReal_measureReal measure_ball_lt_top.ne, Measure.addHaar_ball_center volume z r]
  constructor
  swap
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun h01 ↦ ?_
    rw [← hvol, ← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ((hφ.integral_le χ hχ.to_univ (fun x ↦ (h01 x).1) v).trans ?_)
    exact mul_le_mul_of_nonneg_left (integral_le_volume_real hχ fun x ↦ (h01 x).2) hM
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set ρ : ℕ → ℝ := fun j ↦ r - r / (j + 2) with hρ
  have hρ0 (j : ℕ) : 0 < ρ j := by
    have : r / (j + 2) < r := div_lt_self hr (by have := j.cast_nonneg (α := ℝ); linarith)
    simp only [hρ]; linarith
  have hρr (j : ℕ) : ρ j < r := by
    have : 0 < r / (j + 2) := by positivity
    simp only [hρ]; linarith
  have hmono : Monotone fun j ↦ ball z (ρ j) := fun i j hij ↦ by
    refine ball_subset_ball ?_
    simp only [hρ]
    gcongr
  have hU : ball z r = ⋃ j, ball z (ρ j) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun j ↦ ball_subset_ball (hρr j).le)
    rw [mem_ball] at hx
    obtain ⟨j, hj⟩ := exists_nat_gt (r / (r - dist x z))
    refine mem_iUnion.2 ⟨j, ?_⟩
    have hd : 0 < r - dist x z := by linarith
    rw [div_lt_iff₀ hd] at hj
    have : r / (j + 2) < r - dist x z := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [mem_ball]; simp only [hρ]; linarith
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_
  obtain ⟨k, hk⟩ := exists_isCutoff n (hρ0 j) (show ρ j < (ρ j + r) / 2 by linarith [hρr j])
  have ht : IsTest (ball z r) (fun x ↦ k (x - z)) := by
    have h := hk.isTest.comp_sub z
    exact ⟨h.contDiff, h.hasCompactSupport,
      h.tsupport_subset.trans (ball_subset_ball (by linarith [hρr j]))⟩
  refine le_trans ?_ (ofReal_le_leviMass ht (fun x ↦ hk.mem_Icc _) v)
  rw [← hvol, ← ENNReal.ofReal_mul hm]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (hφ.le_integral _ ht.to_univ (fun x ↦ (hk.mem_Icc _).1) v))
  exact mul_le_mul_of_nonneg_left
    (volume_real_le_integral ht (fun x ↦ (hk.mem_Icc _).1) (hk.comp_sub_eq_one z)) hm

/-- The mass of `√-1 ∂∂̄φ` in a ball is finite. -/
theorem IsWeight.leviMass_ne_top {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) (z v : Cn n)
    (r : ℝ) : leviMass φ z r v ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (hφ.leviMass_mem z v r).2

/-- The Levi form of the averaged `log |T|` is at most the mass of `[W]` in the outer ball. -/
theorem ofReal_levi_avg_log_le {T : Cn n → ℂ} (hT : Differentiable ℂ T) (h0 : ∃ z, T z ≠ 0)
    {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    ENNReal.ofReal (levi (avg k fun x ↦ Real.log ‖T x‖) z v) ≤
      leviMass (fun x ↦ Real.log ‖T x‖) z r₂ v := by
  rw [levi_avg hk.isTest.to_univ (locallyIntegrable_log_norm hT h0)]
  exact ofReal_le_leviMass (hk.isTest.comp_sub z) (fun x ↦ hk.mem_Icc _) v

/-- The mass of `[W]` in the inner ball is at most the Levi form of the averaged `log |T|`. -/
theorem leviMass_log_le {T : Cn n → ℂ} (hT : Differentiable ℂ T) (h0 : ∃ z, T z ≠ 0)
    {r₁ r₂ : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    leviMass (fun x ↦ Real.log ‖T x‖) z r₁ v ≤
      ENNReal.ofReal (levi (avg k fun x ↦ Real.log ‖T x‖) z v) := by
  have hu := locallyIntegrable_log_norm hT h0
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun h01 ↦ ENNReal.ofReal_le_ofReal ?_
  have ht := (hk.isTest.comp_sub z).to_univ
  have h := integral_log_norm_mul_levi_nonneg hT h0 (ht.sub hχ.to_univ)
    (fun x ↦ sub_nonneg.2 (hk.le_comp_sub hχ (fun y ↦ (h01 y).2) x)) v
  rw [integral_mul_levi_sub hu ht hχ.to_univ] at h
  rw [levi_avg hk.isTest.to_univ hu]
  linarith

/-- For a weight, the averaged Levi form is at most the mass in the inner ball, up to the volume of
a thin shell. -/
theorem IsWeight.levi_avg_le_add {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    levi (avg k φ) z v ≤ (leviMass φ z r₁ v).toReal +
      M * ‖v‖ ^ 2 * (volume.real (ball (0 : Cn n) r₂) - volume.real (ball (0 : Cn n) r₁)) := by
  have hM := hφ.upper_nonneg v
  have hu : LocallyIntegrable φ := hφ.continuous.locallyIntegrable
  set d := Module.finrank ℝ (Cn n) with hd
  set V := volume.real (ball (0 : Cn n) 1) with hV
  have hvol {r : ℝ} (hr : 0 < r) : volume.real (ball (0 : Cn n) r) = r ^ d * V := by
    simp only [hV, measureReal_def, Measure.addHaar_ball_of_pos volume (0 : Cn n) hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), hd]
  set A := (leviMass φ z r₁ v).toReal
  set W := volume.real (ball (0 : Cn n) r₂)
  have key : ∀ r₀ ∈ Ioo 0 r₁, levi (avg k φ) z v ≤ A + M * ‖v‖ ^ 2 * (W - r₀ ^ d * V) := by
    intro r₀ hr₀
    obtain ⟨k₀, hk₀⟩ := exists_isCutoff n hr₀.1 hr₀.2
    have ht := (hk.isTest.comp_sub z).to_univ
    have ht₀ := hk₀.isTest.comp_sub z
    have h1 : ∫ x, φ x * levi (fun y ↦ k₀ (y - z)) x v ≤ A :=
      (ENNReal.ofReal_le_iff_le_toReal (hφ.leviMass_ne_top z v r₁)).1
        (ofReal_le_leviMass ht₀ (fun x ↦ hk₀.mem_Icc _) v)
    have h2 := hφ.integral_le _ (ht.sub ht₀.to_univ)
      (fun x ↦ sub_nonneg.2 (hk.le_comp_sub ht₀ (fun y ↦ (hk₀.mem_Icc _).2) x)) v
    rw [integral_mul_levi_sub hu ht ht₀.to_univ,
      integral_sub ht.integrable ht₀.to_univ.integrable] at h2
    have h3 : ∫ x, k (x - z) ≤ W :=
      integral_le_volume_real (hk.isTest.comp_sub z) fun x ↦ (hk.mem_Icc _).2
    have h4 : r₀ ^ d * V ≤ ∫ x, k₀ (x - z) := by
      rw [← hvol hr₀.1]
      exact volume_real_le_integral ht₀ (fun x ↦ (hk₀.mem_Icc _).1) (hk₀.comp_sub_eq_one z)
    rw [levi_avg hk.isTest.to_univ hu]
    have h5 := mul_le_mul_of_nonneg_left (sub_le_sub h3 h4) hM
    linarith
  rw [hvol h₁]
  have hc : Continuous fun r₀ : ℝ ↦ A + M * ‖v‖ ^ 2 * (W - r₀ ^ d * V) := by fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (s := Iio r₁) (x := r₁)).tendsto ?_
  filter_upwards [Ioo_mem_nhdsLT h₁] with r₀ hr₀ using key r₀ hr₀

/-- For a weight, the mass in a ball and the averaged Levi form differ by the volume of a thin
shell. -/
theorem IsWeight.leviMass_le_add {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (z v : Cn n) :
    leviMass φ z r₂ v ≤ ENNReal.ofReal (levi (avg k φ) z v +
      M * ‖v‖ ^ 2 * (volume.real (ball (0 : Cn n) r₂) - volume.real (ball (0 : Cn n) r₁))) := by
  have hM := hφ.upper_nonneg v
  have hu : LocallyIntegrable φ := hφ.continuous.locallyIntegrable
  have hr₂ : 0 < r₂ := h₁.trans h₂
  set d := Module.finrank ℝ (Cn n) with hd
  set V := volume.real (ball (0 : Cn n) 1) with hV
  have hvol {r : ℝ} (hr : 0 < r) : volume.real (ball (0 : Cn n) r) = r ^ d * V := by
    simp only [hV, measureReal_def, Measure.addHaar_ball_of_pos volume (0 : Cn n) hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), hd]
  set A := levi (avg k φ) z v
  set W := volume.real (ball (0 : Cn n) r₁)
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun h01 ↦ ENNReal.ofReal_le_ofReal ?_
  have key : ∀ r₃ ∈ Ioi r₂, ∫ x, φ x * levi χ x v ≤ A + M * ‖v‖ ^ 2 * (r₃ ^ d * V - W) := by
    intro r₃ hr₃
    obtain ⟨k₂, hk₂⟩ := exists_isCutoff n hr₂ hr₃
    have ht := (hk.isTest.comp_sub z).to_univ
    have ht₂ := hk₂.isTest.comp_sub z
    have h1 := hφ.le_integral _ (ht₂.to_univ.sub hχ.to_univ)
      (fun x ↦ sub_nonneg.2 (hk₂.le_comp_sub hχ (fun y ↦ (h01 y).2) x)) v
    have h1' : 0 ≤ ∫ x, (k₂ (x - z) - χ x) :=
      integral_nonneg fun x ↦ sub_nonneg.2 (hk₂.le_comp_sub hχ (fun y ↦ (h01 y).2) x)
    have hm : 0 ≤ m * ‖v‖ ^ 2 := by have := hφ.pos; positivity
    have h1'' := le_trans (mul_nonneg hm h1') h1
    rw [integral_mul_levi_sub hu ht₂.to_univ hχ.to_univ] at h1''
    have hkk : ∀ x, k (x - z) ≤ k₂ (x - z) := fun x ↦
      hk₂.le_comp_sub (hk.isTest.comp_sub z) (fun y ↦ (hk.mem_Icc _).2) x
    have h2 := hφ.integral_le _ (ht₂.to_univ.sub ht) (fun x ↦ sub_nonneg.2 (hkk x)) v
    rw [integral_mul_levi_sub hu ht₂.to_univ ht,
      integral_sub ht₂.to_univ.integrable ht.integrable] at h2
    have h3 : ∫ x, k₂ (x - z) ≤ r₃ ^ d * V := by
      rw [← hvol (hr₂.trans hr₃)]
      exact integral_le_volume_real ht₂ fun x ↦ (hk₂.mem_Icc _).2
    have h4 : W ≤ ∫ x, k (x - z) :=
      volume_real_le_integral ht (fun x ↦ (hk.mem_Icc _).1) (hk.comp_sub_eq_one z)
    have h5 := mul_le_mul_of_nonneg_left (sub_le_sub h3 h4) hM
    have hA : A = ∫ x, φ x * levi (fun y ↦ k (y - z)) x v := levi_avg hk.isTest.to_univ hu z v
    linarith
  rw [hvol hr₂]
  have hc : Continuous fun r₃ : ℝ ↦ A + M * ‖v‖ ^ 2 * (r₃ ^ d * V - W) := by fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi r₂) (x := r₂)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with r₃ hr₃ using key r₃ hr₃

end FH

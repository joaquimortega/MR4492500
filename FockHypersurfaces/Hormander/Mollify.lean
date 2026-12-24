/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander.Weighted
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# The basic estimate for compactly supported weak forms, by mollification

See `blueprint/M05_Hormander.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti
open scoped Convolution

/-- `L²` convergence is additive. -/
theorem TendstoL2.add {f₁ f₂ : ℕ → Cn n → ℂ} {g₁ g₂ : Cn n → ℂ}
    (h₁ : TendstoL2 f₁ g₁)
    (h₂ : TendstoL2 f₂ g₂) : TendstoL2 (fun k z ↦ f₁ k z + f₂ k z) fun z ↦ g₁ z + g₂ z := by
  have h := Filter.Tendsto.add h₁ h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ ?_
  have he : ((fun z ↦ f₁ k z + f₂ k z) - fun z ↦ g₁ z + g₂ z) = (f₁ k - g₁) + (f₂ k - g₂) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [he]
  exact eLpNorm_add_le one_le_two

/-- `L²` convergence passes to finite sums. -/
theorem TendstoL2.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Cn n → ℂ} {g : ι → Cn n → ℂ}
    (h : ∀ i, TendstoL2 (f i) (g i)) :
    TendstoL2 (fun k z ↦ ∑ i ∈ s, f i k z) fun z ↦ ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (_ : ℕ) : ((fun _ : Cn n ↦ (0 : ℂ)) - fun _ ↦ 0) = 0 := sub_self _
    simp only [Finset.sum_empty]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [h k, eLpNorm_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Multiplication by a continuous function of functions supported in a compact set. -/
theorem memLp_continuous_mul {a u : Cn n → ℂ} {K : Set (Cn n)} (hK : IsCompact K)
    (ha : Continuous a) (hu : MemLp u 2 volume) (hus : ∀ z ∉ K, u z = 0) :
    MemLp (fun z ↦ a z * u z) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hus z hz]

/-- `L²` convergence with a common compact support is preserved by a continuous factor. -/
theorem TendstoL2.continuous_mul {a g : Cn n → ℂ} {f : ℕ → Cn n → ℂ} {K : Set (Cn n)}
    (hK : IsCompact K) (ha : Continuous a) (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0)
    (h : TendstoL2 f g) : TendstoL2 (fun k z ↦ a z * f k z) fun z ↦ a z * g z := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hb : Tendsto (fun k ↦ ENNReal.ofReal C * eLpNorm (f k - g) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((memLp_continuous_mul hK ha (hf k) (hfs k)).sub
    (memLp_continuous_mul hK ha hg hgs)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  by_cases hz : z ∈ K
  · exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hfs k z hz, hgs z hz]

/-- Mollifiers with radius `1 / (k + 1)`. -/
def molBump (n k : ℕ) : ContDiffBump (0 : Cn n) :=
  ⟨1 / (k + 2), 1 / (k + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> first | positivity | linarith⟩

/-- The mollification of `f`. -/
def mol (k : ℕ) (f : Cn n → ℂ) : Cn n → ℂ :=
  (molBump n k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The test function `t ↦ ρₖ (x - t)`. -/
def molTest (k : ℕ) (x t : Cn n) : ℂ := ((molBump n k).normed volume (x - t) : ℝ)

/-- The test function `molTest` is smooth. -/
theorem contDiff_molTest (k : ℕ) (x : Cn n) : ContDiff ℝ ∞ (molTest k x) :=
  ofRealCLM.contDiff.comp ((molBump n k).contDiff_normed.comp (contDiff_const.sub contDiff_id))

/-- The test function `molTest` has compact support. -/
theorem hasCompactSupport_molTest (k : ℕ) (x : Cn n) : HasCompactSupport (molTest k x) := by
  refine ((molBump n k).hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft x)).comp_left ofReal_zero

/-- The mollification as an integral against `molTest`. -/
theorem mol_apply (k : ℕ) (f : Cn n → ℂ) (x : Cn n) : mol k f x = ∫ t, molTest k x t * f t := by
  rw [mol, convolution_lsmul_swap]
  simp [molTest, Complex.real_smul]

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_mol (k : ℕ) {f : Cn n → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mol k f) :=
  (molBump n k).hasCompactSupport_normed.contDiff_convolution_left _
    (molBump n k).contDiff_normed hf

/-- If `f` vanishes outside the ball of radius `R`, its mollifications vanish outside `R + 1`. -/
theorem mol_eq_zero (k : ℕ) {f : Cn n → ℂ} {R : ℝ} (hf : ∀ z, R < ‖z‖ → f z = 0) {x : Cn n}
    (hx : x ∉ closedBall (0 : Cn n) (R + 1)) : mol k f x = 0 := by
  rw [mol_apply]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  by_cases ht : R < ‖t‖
  · simp [hf t ht]
  have h1 : (molBump n k).rOut ≤ 1 := by
    change 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have h2 : x - t ∉ Function.support ((molBump n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    rw [mem_closedBall_zero_iff, not_le] at hx
    have := norm_sub_norm_le x t
    linarith [not_lt.1 ht]
  simp [molTest, Function.notMem_support.1 h2]

/-- The mollification of a compactly supported `L²` function is in `L²`. -/
theorem memLp_mol (k : ℕ) {f : Cn n → ℂ} (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    MemLp (mol k f) 2 volume :=
  (contDiff_mol k (hf.locallyIntegrable one_le_two)).continuous.memLp_of_hasCompactSupport
    ((molBump n k).hasCompactSupport_normed.convolution _ hc)

/-- The mollifications of an `L²` function converge to it in `L²`. -/
theorem tendstoL2_mol {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    TendstoL2 (fun k ↦ mol k f) f :=
  tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
    (phi := molBump n) tendsto_one_div_add_atTop_nhds_zero_nat hf

/-- The derivative of the mollification, with the derivative on the test function. -/
theorem fderiv_mol (k : ℕ) {f : Cn n → ℂ} (hf : LocallyIntegrable f volume) (x w : Cn n) :
    fderiv ℝ (mol k f) x w = -∫ t, fderiv ℝ (molTest k x) t w * f t := by
  set ρ := (molBump n k).normed volume with hρ
  have hρs : ContDiff ℝ 1 ρ := (molBump n k).contDiff_normed
  have hρc : HasCompactSupport ρ := (molBump n k).hasCompactSupport_normed
  have h := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρs hf x
  rw [mol, ← hρ, h.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  swap
  · have := (hρc.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (Cn n))
      (hρs.continuous_fderiv one_ne_zero) hf x
    exact this.integrable_swap
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hd : HasFDerivAt (molTest k x)
      (ofRealCLM.comp ((fderiv ℝ ρ (x - t)).comp (-ContinuousLinearMap.id ℝ (Cn n)))) t :=
    ofRealCLM.hasFDerivAt.comp t ((hρs.differentiable one_ne_zero _).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub x))
  simp [hd.fderiv, Complex.real_smul]

/-- Integrability of the integrand in `fderiv_mol`. -/
theorem integrable_fderiv_molTest_mul (k : ℕ) {f : Cn n → ℂ} (hf : LocallyIntegrable f volume)
    (x w : Cn n) : Integrable fun t ↦ fderiv ℝ (molTest k x) t w * f t := by
  have h := contDiff_molTest (n := n) k x
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((hasCompactSupport_molTest k x).fderiv_apply ℝ w)

/-- `∂` of the mollification, with the derivative on the test function. -/
theorem wirtingerDeriv_mol (k : ℕ) {f : Cn n → ℂ} (hf : LocallyIntegrable f volume)
    (x w : Cn n) :
    wirtingerDeriv (mol k f) x w = -∫ t, wirtingerDeriv (molTest k x) t w * f t := by
  have h1 := integrable_fderiv_molTest_mul k hf x w
  have h2 := (integrable_fderiv_molTest_mul k hf x (I • w)).const_mul I
  have he : ∀ t, wirtingerDeriv (molTest k x) t w * f t = (2 : ℂ)⁻¹ *
      (fderiv ℝ (molTest k x) t w * f t - I * (fderiv ℝ (molTest k x) t (I • w) * f t)) := by
    intro t; rw [wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  simp only [he]
  rw [integral_const_mul, integral_sub h1 h2, integral_const_mul, wirtingerDeriv_apply,
    fderiv_mol k hf, fderiv_mol k hf, smul_eq_mul, smul_eq_mul]
  ring

/-- `∂̄` of the mollification, with the derivative on the test function. -/
theorem conjWirtingerDeriv_mol (k : ℕ) {f : Cn n → ℂ} (hf : LocallyIntegrable f volume)
    (x w : Cn n) :
    conjWirtingerDeriv (mol k f) x w = -∫ t, conjWirtingerDeriv (molTest k x) t w * f t := by
  have h1 := integrable_fderiv_molTest_mul k hf x w
  have h2 := (integrable_fderiv_molTest_mul k hf x (I • w)).const_mul I
  have he : ∀ t, conjWirtingerDeriv (molTest k x) t w * f t = (2 : ℂ)⁻¹ *
      (fderiv ℝ (molTest k x) t w * f t + I * (fderiv ℝ (molTest k x) t (I • w) * f t)) := by
    intro t; rw [conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  simp only [he]
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul, conjWirtingerDeriv_apply,
    fderiv_mol k hf, fderiv_mol k hf, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative `∂_w φ` of a smooth real function is continuous. -/
theorem continuous_wirtingerDeriv_ofReal {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : Cn n) :
    Continuous fun z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z w :=
  (contDiff_infty.1 (ofRealCLM.contDiff.comp hφ) 1).continuous_wirtingerDeriv_apply w

/-- A compactly supported `L²` function is square integrable for any continuous weight. -/
theorem integrable_sq_mul_weight {u : Cn n → ℂ} {K : Set (Cn n)} (hK : IsCompact K)
    {w : Cn n → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hu : MemLp u 2 volume)
    (hus : ∀ z ∉ K, u z = 0) : Integrable fun z ↦ ‖u z‖ ^ 2 * w z := by
  have h := memLp_continuous_mul hK
    (show Continuous fun z ↦ (Real.sqrt (w z) : ℂ) by fun_prop) hu hus
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable] at h
  refine h.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw0 z), mul_comm]

/-- Weighted norms of finite families converge along `L²` convergent sequences. -/
theorem tendsto_integral_sum_sq_weight {ι : Type*} [Fintype ι] {u : ι → ℕ → Cn n → ℂ}
    {g : ι → Cn n → ℂ} {K : Set (Cn n)} (hK : IsCompact K) {w : Cn n → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) (hu : ∀ i k, MemLp (u i k) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hus : ∀ i k, ∀ z ∉ K, u i k z = 0) (hgs : ∀ i, ∀ z ∉ K, g i z = 0)
    (h : ∀ i, TendstoL2 (u i) (g i)) :
    Tendsto (fun k ↦ ∫ z, (∑ i, ‖u i k z‖ ^ 2) * w z) atTop
      (𝓝 (∫ z, (∑ i, ‖g i z‖ ^ 2) * w z)) := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_mul_weight hK hw hw0 (hg i) (hgs i)]
  simp only [fun k ↦ integral_finsetSum Finset.univ fun i _ ↦
    integrable_sq_mul_weight hK hw hw0 (hu i k) (hus i k)]
  exact tendsto_finsetSum _ fun i _ ↦
    tendsto_integral_sq_weight hK hw hw0 (hu i) (hg i) (hus i) (hgs i) (h i)

/-- The adjoint of a mollified form. -/
theorem dbarAdj_mol (k : ℕ) {φ : Cn n → ℝ} {β : Fin n → Cn n → ℂ} {b : Cn n → ℂ}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hδ : ∀ v : Cn n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (cbasis j) * β j z =
        ∫ z, v z * (b z - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (cbasis j) * β j z))
    (z : Cn n) :
    dbarAdj φ (fun j ↦ mol k (β j)) z =
      mol k (fun y ↦ b y - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (cbasis j) * β j y) z +
        ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (cbasis j) * mol k (β j) z := by
  have hint : ∀ j, Integrable fun t ↦ wirtingerDeriv (molTest k z) t (cbasis j) * β j t := by
    intro j
    have h := contDiff_infty.1 (contDiff_molTest (n := n) k z) 1
    simpa only [smul_eq_mul] using (hβ j).integrable_smul_left_of_hasCompactSupport
      (h.continuous_wirtingerDeriv_apply (cbasis j))
      (hasCompactSupport_wirtingerDeriv_apply (hasCompactSupport_molTest k z) _)
  have hsum : mol k (fun y ↦ b y - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (cbasis j) *
      β j y) z = -∑ j, wirtingerDeriv (mol k (β j)) z (cbasis j) := by
    simp only [wirtingerDeriv_mol k (hβ _), Finset.sum_neg_distrib, neg_neg]
    rw [mol_apply, ← integral_finsetSum _ fun j _ ↦ hint j,
      hδ _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)]
  rw [hsum, dbarAdj, Finset.sum_sub_distrib]
  ring

/-- The `∂̄` of a mollified form. -/
theorem conjWirtingerDeriv_mol_sub (k : ℕ) {β : Fin n → Cn n → ℂ} {θ : Cn n → ℂ} {i j : Fin n}
    (hβ : ∀ j, LocallyIntegrable (β j) volume)
    (hcurl : ∀ v : Cn n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (cbasis i) -
        β i z * conjWirtingerDeriv v z (cbasis j)) = -∫ z, v z * θ z)
    (z : Cn n) :
    conjWirtingerDeriv (mol k (β j)) z (cbasis i) -
      conjWirtingerDeriv (mol k (β i)) z (cbasis j) = mol k θ z := by
  have hint : ∀ (i j : Fin n), Integrable fun t ↦
      conjWirtingerDeriv (molTest k z) t (cbasis i) * β j t := by
    intro i j
    have h1 := integrable_fderiv_molTest_mul k (hβ j) z (cbasis i)
    have h2 := (integrable_fderiv_molTest_mul k (hβ j) z (I • cbasis i)).const_mul I
    refine ((h1.add h2).const_mul (2 : ℂ)⁻¹).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, conjWirtingerDeriv_apply, smul_eq_mul]
    ring
  have h := hcurl _ (contDiff_molTest k z) (hasCompactSupport_molTest k z)
  simp only [mul_comm (β _ _)] at h
  rw [integral_sub (hint i j) (hint j i), ← mol_apply] at h
  simp only [conjWirtingerDeriv_mol k (hβ _)]
  linear_combination -h

/-- A ball containing the supports of the data of `estimate_of_compactSupport`. -/
private theorem exists_radius {β : Fin n → Cn n → ℂ} {b : Cn n → ℂ}
    {θ : Fin n → Fin n → Cn n → ℂ} (hβc : ∀ j, HasCompactSupport (β j))
    (hbc : HasCompactSupport b) (hθc : ∀ i j, HasCompactSupport (θ i j)) :
    ∃ R : ℝ, ∀ z : Cn n, R < ‖z‖ → (∀ j, β j z = 0) ∧ b z = 0 ∧ ∀ i j, θ i j z = 0 := by
  have hK : IsCompact ((⋃ j, tsupport (β j)) ∪ tsupport b ∪ ⋃ i, ⋃ j, tsupport (θ i j)) :=
    ((isCompact_iUnion fun j ↦ hβc j).union hbc).union
      (isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ hθc i j)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R, fun z hz ↦ ?_⟩
  have h : z ∉ (⋃ j, tsupport (β j)) ∪ tsupport b ∪ ⋃ i, ⋃ j, tsupport (θ i j) :=
    fun h ↦ (hR z h).not_gt hz
  simp only [mem_union, mem_iUnion, not_or, not_exists] at h
  exact ⟨fun j ↦ image_eq_zero_of_notMem_tsupport (h.1.1 j),
    image_eq_zero_of_notMem_tsupport h.1.2, fun i j ↦ image_eq_zero_of_notMem_tsupport (h.2 i j)⟩

/-- The basic estimate for a compactly supported `L²` form `β` with `δβ = b` and
`∂̄ᵢβⱼ - ∂̄ⱼβᵢ = θᵢⱼ` in the sense of distributions, `b` and `θ` being in `L²`. -/
theorem estimate_of_compactSupport {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {β : Fin n → Cn n → ℂ} {b : Cn n → ℂ}
    {θ : Fin n → Fin n → Cn n → ℂ} (hβ : ∀ j, MemLp (β j) 2 volume)
    (hβc : ∀ j, HasCompactSupport (β j)) (hb : MemLp b 2 volume) (hbc : HasCompactSupport b)
    (hθ : ∀ i j, MemLp (θ i j) 2 volume) (hθc : ∀ i j, HasCompactSupport (θ i j))
    (hδ : ∀ v : Cn n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ∑ j, wirtingerDeriv v z (cbasis j) * β j z =
        ∫ z, v z * (b z - ∑ j, wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (cbasis j) * β j z))
    (hcurl : ∀ i j, ∀ v : Cn n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, (β j z * conjWirtingerDeriv v z (cbasis i) -
        β i z * conjWirtingerDeriv v z (cbasis j)) = -∫ z, v z * θ i j z) :
    c * ∫ z, (∑ j, ‖β j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖b z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖θ i j z‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  obtain ⟨R, hR⟩ := exists_radius hβc hbc hθc
  set K : Set (Cn n) := closedBall 0 (R + 1) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hout : ∀ z ∉ K, R < ‖z‖ := fun z hz ↦ by
    rw [hKdef, mem_closedBall_zero_iff, not_le] at hz; linarith
  set φ' : Fin n → Cn n → ℂ := fun j z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (cbasis j)
  have hφ' : ∀ j, Continuous (φ' j) := fun j ↦ continuous_wirtingerDeriv_ofReal hφ _
  set r : Cn n → ℂ := fun z ↦ b z - ∑ j, φ' j z * β j z with hr
  have hβs : ∀ j, ∀ z ∉ K, β j z = 0 := fun j z hz ↦ (hR z (hout z hz)).1 j
  have hφβ : ∀ j, MemLp (fun z ↦ φ' j z * β j z) 2 volume := fun j ↦
    memLp_continuous_mul hK (hφ' j) (hβ j) (hβs j)
  have hrL : MemLp r 2 volume := hb.sub (memLp_finsetSum _ fun j _ ↦ hφβ j)
  have hrs : ∀ z, R < ‖z‖ → r z = 0 := fun z hz ↦ by
    simp [hr, (hR z hz).1, (hR z hz).2.1]
  have hrc : HasCompactSupport r :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ by
      rw [mem_closedBall_zero_iff]; exact not_lt.1 fun h ↦ hz (hrs z h)
  have hβl : ∀ j, LocallyIntegrable (β j) volume := fun j ↦ (hβ j).locallyIntegrable one_le_two
  set α : ℕ → Fin n → Cn n → ℂ := fun k j ↦ mol k (β j)
  have hαs : ∀ k j, ContDiff ℝ ∞ (α k j) := fun k j ↦ contDiff_mol k (hβl j)
  have hαc : ∀ k j, HasCompactSupport (α k j) := fun k j ↦
    (molBump n k).hasCompactSupport_normed.convolution _ (hβc j)
  have hαL : ∀ k j, MemLp (α k j) 2 volume := fun k j ↦ memLp_mol k (hβ j) (hβc j)
  have hαK : ∀ k j, ∀ z ∉ K, α k j z = 0 := fun k j z hz ↦
    mol_eq_zero k (fun t ht ↦ (hR t ht).1 j) hz
  have hadj : ∀ k z, dbarAdj φ (α k) z = mol k r z + ∑ j, φ' j z * α k j z :=
    fun k z ↦ dbarAdj_mol k hβl hδ z
  have hcu : ∀ k i j z, conjWirtingerDeriv (α k j) z (cbasis i) -
      conjWirtingerDeriv (α k i) z (cbasis j) = mol k (θ i j) z :=
    fun k i j z ↦ conjWirtingerDeriv_mol_sub k hβl (hcurl i j) z
  have hbasic : ∀ k, c * ∫ z, (∑ j, ‖α k j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖mol k r z + ∑ j, φ' j z * α k j z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖mol k (θ i j) z‖ ^ 2) * Real.exp (-φ z)) / 2 := by
    intro k
    have h := basic_estimate hφ hc (hαs k) (hαc k)
    simpa only [hadj, hcu] using h
  have hw : Continuous fun z ↦ Real.exp (-φ z) := by
    have := hφ.continuous; fun_prop
  have hw0 : ∀ z, 0 ≤ Real.exp (-φ z) := fun z ↦ (Real.exp_pos _).le
  -- limits
  have hsq : ∀ (u : ℕ → Cn n → ℂ) (g : Cn n → ℂ), (∀ k, MemLp (u k) 2 volume) →
      MemLp g 2 volume → (∀ k, ∀ z ∉ K, u k z = 0) → (∀ z ∉ K, g z = 0) → TendstoL2 u g →
      Tendsto (fun k ↦ ∫ z, ‖u k z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z))) := fun u g hu hg hus hgs h ↦
    tendsto_integral_sq_weight hK hw hw0 hu hg hus hgs h
  have hsumlim : ∀ (ι : Type) [Fintype ι] (u : ι → ℕ → Cn n → ℂ) (g : ι → Cn n → ℂ),
      (∀ i k, MemLp (u i k) 2 volume) → (∀ i, MemLp (g i) 2 volume) →
      (∀ i k, ∀ z ∉ K, u i k z = 0) → (∀ i, ∀ z ∉ K, g i z = 0) →
      (∀ i, TendstoL2 (u i) (g i)) →
      Tendsto (fun k ↦ ∫ z, (∑ i, ‖u i k z‖ ^ 2) * Real.exp (-φ z)) atTop
        (𝓝 (∫ z, (∑ i, ‖g i z‖ ^ 2) * Real.exp (-φ z))) :=
    fun _ _ u g hu hg hus hgs h ↦
      tendsto_integral_sum_sq_weight hK hw hw0 hu hg hus hgs h
  have hlim₁ := hsumlim (Fin n) (fun j k ↦ α k j) β (fun j k ↦ hαL k j) hβ
    (fun j k ↦ hαK k j) hβs fun j ↦ tendstoL2_mol (hβ j)
  have hθs : ∀ p : Fin n × Fin n, ∀ z ∉ K, θ p.1 p.2 z = 0 := fun p z hz ↦
    (hR z (hout z hz)).2.2 _ _
  have hlim₃ := hsumlim (Fin n × Fin n) (fun p k ↦ mol k (θ p.1 p.2)) (fun p ↦ θ p.1 p.2)
    (fun p k ↦ memLp_mol k (hθ _ _) (hθc _ _)) (fun p ↦ hθ _ _)
    (fun p k z hz ↦ mol_eq_zero k (fun t ht ↦ (hR t ht).2.2 _ _) hz) hθs
    fun p ↦ tendstoL2_mol (hθ _ _)
  simp only [Fintype.sum_prod_type] at hlim₃
  have hmrK : ∀ k, ∀ z ∉ K, mol k r z = 0 := fun k z hz ↦ mol_eq_zero k hrs hz
  have hmr : ∀ k, MemLp (mol k r) 2 volume := fun k ↦ memLp_mol k hrL hrc
  have hφα : ∀ j k, MemLp (fun z ↦ φ' j z * α k j z) 2 volume := fun j k ↦
    memLp_continuous_mul hK (hφ' j) (hαL k j) (hαK k j)
  have hlimb : TendstoL2 (fun k z ↦ mol k r z + ∑ j, φ' j z * α k j z) b := by
    have h := (tendstoL2_mol hrL).add
      (TendstoL2.sum Finset.univ fun j ↦ (tendstoL2_mol (hβ j)).continuous_mul hK
        (hφ' j) (fun k ↦ hαL k j) (hβ j) (fun k ↦ hαK k j) (hβs j))
    have he : (fun z ↦ r z + ∑ j, φ' j z * β j z) = b := by
      ext z; simp [hr]
    rwa [he] at h
  have hlim₂ := hsq _ b (fun k ↦ (hmr k).add (memLp_finsetSum _ fun j _ ↦ hφα j k)) hb
    (fun k z hz ↦ by simp [hmrK k z hz, hαK k _ z hz])
    (fun z hz ↦ (hR z (hout z hz)).2.1) hlimb
  exact le_of_tendsto_of_tendsto' (hlim₁.const_mul c) (hlim₂.add (hlim₃.div_const 2)) hbasic

end FH

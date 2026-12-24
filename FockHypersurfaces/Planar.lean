/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Norms
import AnalysisToolkit.Sequences.Separated
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Masses of discrete sets in the plane

The Lelong–Poincaré formula for the zeros of an entire function of one variable, on `ℂ¹`.

**Provenance.** Copied from the sibling project MR2217685, commit `6847d29`, files
`FockHypersurfaces/Lines.lean` and `FockHypersurfaces/Sequences/Slices.lean` (Apache-2.0, same
author); only the declarations needed for the plane.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ} {σ : ℂ → ℂ} {Γ : Set ℂ}

/-- A separated set is closed. -/
theorem IsSeparated.isClosed {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) : IsClosed Γ :=
  AnalysisToolkit.IsSeparatedFor.isClosed ⟨δ, hΓ⟩

/-- A uniformly separated set meets every compact set in a finite set. -/
theorem IsSeparated.finite_inter {δ : ℝ} {Γ K : Set ℂ} (hΓ : IsSeparated δ Γ) (hK : IsCompact K) :
    (Γ ∩ K).Finite :=
  AnalysisToolkit.IsSeparatedFor.finite_inter ⟨δ, hΓ⟩ hK.totallyBounded

/-- A separated set in the plane is countable. -/
theorem IsSeparated.countable {δ : ℝ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ) : Γ.Countable :=
  AnalysisToolkit.IsSeparatedFor.countable ⟨δ, hΓ⟩

/-- An entire function of the first coordinate is entire on `ℂⁿ⁺¹`. -/
private theorem differentiable_coord (hσ : Differentiable ℂ σ) :
    Differentiable ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) :=
  hσ.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1))).differentiable

/-- The derivative of `x ↦ σ(x₀)` in the direction `v` is `v₀ σ'(x₀)`. -/
private theorem fderiv_coord_apply (hσ : Differentiable ℂ σ) (x v : Cn (n + 1)) :
    fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) x v = v 0 * deriv σ (x 0) := by
  have h : HasFDerivAt (fun x : Cn (n + 1) ↦ σ (x 0))
      ((fderiv ℂ σ (x 0)).comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1)))) x :=
    (hσ (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 1))).hasFDerivAt
  rw [h.fderiv]
  simp [fderiv_eq_smul_deriv]

/-- If `σ` has simple zeros at the points of `Γ`, then `x ↦ σ (x 0)` defines the hypersurface
`{x ; x 0 ∈ Γ}`. -/
theorem isDefining_coord (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) : IsDefining (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  refine ⟨differentiable_coord hσ, fun x hx h ↦ ?_⟩
  have h2 := fderiv_coord_apply (n := n) hσ x (EuclideanSpace.single 0 1)
  rw [h] at h2
  simp only [zero_apply, PiLp.single_apply, ↓reduceIte, one_mul] at h2
  exact h1 _ ((h0 _).1 hx) h2.symm

/-- If `Γ` is `δ`-separated, then `{x ; x 0 ∈ Γ}` is uniformly flat with constant `δ / 2`. -/
theorem isUniformlyFlat_coord {δ : ℝ} (hΓ : IsSeparated δ Γ) (hσ : Differentiable ℂ σ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) :
    IsUniformlyFlat (δ / 2) (fun x : Cn (n + 1) ↦ σ (x 0)) := by
  refine ⟨half_pos hΓ.1, fun w₁ hw₁ w₂ hw₂ ν₁ hν₁ ν₂ hν₂ h₁ h₂ h ↦ ?_⟩
  have hperp (w ν : Cn (n + 1))
      (hν : ν ∈ (fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) w).toLinearMap.kerᗮ)
      (i : Fin (n + 1)) (hi : i ≠ 0) : ν i = 0 := by
    have hk : EuclideanSpace.single i (1 : ℂ) ∈
        (fderiv ℂ (fun x : Cn (n + 1) ↦ σ (x 0)) w).toLinearMap.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_coord_apply hσ]
      simp [hi.symm]
    have := Submodule.inner_right_of_mem_orthogonal hk hν
    simpa [PiLp.inner_apply, PiLp.single_apply, apply_ite] using this
  have h0' : w₁ 0 = w₂ 0 := by
    by_contra hne
    have h3 := hΓ.2 _ ((h0 _).1 hw₁) _ ((h0 _).1 hw₂) hne
    have h4 : w₁ 0 + ν₁ 0 = w₂ 0 + ν₂ 0 := by
      simpa using congrArg (fun x : Cn (n + 1) ↦ x 0) h
    have h5 : dist (w₁ 0) (w₂ 0) ≤ ‖ν₁‖ + ‖ν₂‖ := by
      rw [dist_eq_norm, show w₁ 0 - w₂ 0 = ν₂ 0 - ν₁ 0 by linear_combination h4, add_comm ‖ν₁‖]
      exact (norm_sub_le _ _).trans
        (add_le_add (PiLp.norm_apply_le ν₂ 0) (PiLp.norm_apply_le ν₁ 0))
    linarith
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact h0'
  have h4 : w₁ i + ν₁ i = w₂ i + ν₂ i := by
    simpa using congrArg (fun x : Cn (n + 1) ↦ x i) h
  rwa [hperp w₁ ν₁ hν₁ i hi, hperp w₂ ν₂ hν₂ i hi, add_zero, add_zero] at h4

/-- The identification of `ℂ` with `ℂ¹` as a real linear isometry. -/
private def cnOne : ℂ ≃ₗᵢ[ℝ] Cn 1 :=
  { (OrthonormalBasis.singleton (Fin 1) ℂ).repr.toLinearEquiv.restrictScalars ℝ with
    norm_map' := (OrthonormalBasis.singleton (Fin 1) ℂ).repr.norm_map }

/-- The isometry `cnOne` sends `z` to the vector with coordinate `z`. -/
private theorem cnOne_apply (z : ℂ) : cnOne z = !₂[z] := by
  ext i
  rw [Subsingleton.elim i 0]
  exact OrthonormalBasis.singleton_repr z 0

/-- The identification of `ℂ` with `ℂ¹` preserves Lebesgue measure. -/
theorem measurePreserving_cn_one : MeasurePreserving (fun z : ℂ ↦ (!₂[z] : Cn 1)) := by
  rw [← funext cnOne_apply]
  exact cnOne.measurePreserving

/-- The identification of `ℂ` with `ℂ¹` is a measurable embedding. -/
theorem measurableEmbedding_cn_one :
    MeasurableEmbedding (fun z : ℂ ↦ (!₂[z] : Cn 1)) := by
  rw [← funext cnOne_apply]
  exact cnOne.toHomeomorph.measurableEmbedding

/-- Divide out finitely many simple zeros of an entire function. -/
private theorem exists_eq_prod_mul (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0) (s : Finset ℂ) (hs : ↑s ⊆ Γ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, σ z = (∏ a ∈ s, (z - a)) * h z) ∧
      ∀ z, h z = 0 → z ∈ Γ ∧ z ∉ s := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨σ, hσ, by simp, fun z hz ↦ ⟨(h0 z).1 hz, Finset.notMem_empty z⟩⟩
  | insert a s ha ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hs
    obtain ⟨h, hh, heq, hz⟩ := ih hs.2
    have hprod : (∏ b ∈ s, (a - b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b hb ↦ sub_ne_zero.2 fun hab ↦ ha (hab ▸ hb)
    have hha : h a = 0 := by
      have h2 := heq a
      rw [(h0 a).2 hs.1, eq_comm, mul_eq_zero] at h2
      exact h2.resolve_left hprod
    have hfac (z : ℂ) : h z = (z - a) * dslope h a z := by
      have := sub_smul_dslope h a z
      rw [hha, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hd : Differentiable ℂ (dslope h a) := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hh.differentiableOn)
    refine ⟨dslope h a, hd, fun z ↦ ?_, fun z hz0 ↦ ?_⟩
    · rw [heq z, hfac z, Finset.prod_insert ha]
      ring
    have hz' := hz z (by rw [hfac z, hz0, mul_zero])
    refine ⟨hz'.1, fun hmem ↦ ?_⟩
    rcases Finset.mem_insert.1 hmem with rfl | hmem
    swap
    · exact hz'.2 hmem
    refine h1 z hs.1 ?_
    have hP : Differentiable ℂ fun w : ℂ ↦ ∏ b ∈ s, (w - b) :=
      Differentiable.fun_finsetProd fun b _ ↦ differentiable_id.sub_const b
    have hdh : deriv h z = 0 := by
      rw [← dslope_same h z]
      exact hz0
    rw [show σ = fun w ↦ (∏ b ∈ s, (w - b)) * h w from funext heq,
      deriv_fun_mul (hP z) (hh z), hha, hdh, mul_zero, mul_zero, add_zero]

/-- The Laplacian of the restriction of `χ` to the line through `a` in the direction of the
`i`-th basis vector is `4` times the Levi form of `χ` in this direction. -/
private theorem laplacian_comp_single {χ : Cn n → ℝ} (hχ : ContDiff ℝ 2 χ) (a : Cn n)
    (i : Fin n) (z : ℂ) :
    Laplacian.laplacian (fun w : ℂ ↦ χ (a + EuclideanSpace.single i w)) z =
      4 * levi χ (a + EuclideanSpace.single i z) (EuclideanSpace.single i 1) := by
  set L : ℂ →L[ℝ] Cn n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℂ) i)
  have hL (w : ℂ) : L w = EuclideanSpace.single i w := rfl
  have hg : ContDiff ℝ 2 fun x ↦ χ (a + x) := hχ.comp (contDiff_const.add contDiff_id)
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 (fun w ↦ χ (a + L w)) z ![v, v] =
      fderiv ℝ (fderiv ℝ χ) (a + L z) (L v) (L v) := by
    have := L.iteratedFDeriv_comp_right (f := fun x ↦ χ (a + x)) hg z (i := 2) le_rfl
    rw [show (fun w ↦ χ (a + L w)) = (fun x ↦ χ (a + x)) ∘ L from rfl, this,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, iteratedFDeriv_two_apply]
    rfl
  have hI : EuclideanSpace.single i I = I • (EuclideanSpace.single i 1 : Cn n) := by
    ext j
    simp [PiLp.single_apply]
  simp only [← hL]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h2]
  rw [show L I = I • L 1 from hI, levi]
  ring

/-- The restriction of a compactly supported function to a complex line parallel to a
coordinate axis has compact support. -/
private theorem hasCompactSupport_comp_single {χ : Cn n → ℝ} (hχ : HasCompactSupport χ)
    (a : Cn n) (i : Fin n) :
    HasCompactSupport (fun w : ℂ ↦ χ (a + EuclideanSpace.single i w)) := by
  refine HasCompactSupport.intro
    ((hχ.isCompact.image (by fun_prop : Continuous fun x : Cn n ↦ (x - a) i))) fun w hw ↦ ?_
  by_contra h
  exact hw ⟨_, subset_tsupport _ h, by simp⟩

/-- The Laplacian of a compactly supported `C²` function is continuous and supported in the
support of the function. -/
private theorem laplacian_support {g : ℂ → ℝ} (hg2 : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    Continuous (Laplacian.laplacian g) ∧ HasCompactSupport (Laplacian.laplacian g) ∧
      Function.support (Laplacian.laplacian g) ⊆ tsupport g := by
  have hΔ : Continuous (Laplacian.laplacian g) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    fun_prop
  have hsub : Function.support (Laplacian.laplacian g) ⊆ tsupport g := fun z hz0 ↦ by
    by_contra hzg
    have := (notMem_tsupport_iff_eventuallyEq.1 hzg)
    rw [Function.mem_support, (InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds] at hz0
    simp [Pi.zero_def] at hz0
  exact ⟨hΔ, HasCompactSupport.intro hgc.isCompact fun z hzg ↦
    Function.notMem_support.1 fun h ↦ hzg (hsub h), hsub⟩

/-- `log |h|` is harmonic where `h` does not vanish. -/
private theorem log_norm_mul_laplacian_of_ne_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hh0 : ∀ z ∈ tsupport g, h z ≠ 0) :
    Integrable (fun z ↦ Real.log ‖h z‖ * Laplacian.laplacian g z) ∧
      ∫ z, Real.log ‖h z‖ * Laplacian.laplacian g z = 0 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hΔ, -, hsub⟩ := laplacian_support hg2 hgc
  have hlogh : Integrable fun z ↦ Real.log ‖h z‖ * Laplacian.laplacian g z := by
    have h2 : LocallyIntegrableOn (fun z ↦ Real.log ‖h z‖) {z | h z ≠ 0} :=
      ContinuousOn.locallyIntegrableOn
        (fun z hz0 ↦ (hh z).continuousAt.norm.log (norm_ne_zero_iff.2 hz0) |>.continuousWithinAt)
        (isOpen_ne_fun hh.continuous continuous_const).measurableSet
    have h3 := h2.integrableOn_compact_subset hh0 hgc.isCompact
    have h4 := h3.mul_continuousOn hΔ.continuousOn hgc.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun z hz0 ↦ ?_).1 h4
    exact hsub (right_ne_zero_of_mul hz0)
  have hzero : ∫ z, Real.log ‖h z‖ * Laplacian.laplacian g z = 0 := by
    set χ : Cn 1 → ℝ := fun x ↦ g (x 0) with hχ
    have hcoord : Continuous fun x : Cn 1 ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
    have he (z : ℂ) : (0 : Cn 1) + EuclideanSpace.single 0 z = !₂[z] := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hχsupp : tsupport χ ⊆ (fun z : ℂ ↦ !₂[z]) '' tsupport g := by
      refine closure_minimal (fun x hx ↦ ⟨x 0, subset_tsupport _ hx, ?_⟩)
        (hgc.isCompact.image (by fun_prop)).isClosed
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hχt : IsTest {x : Cn 1 | h (x 0) ≠ 0} χ := by
      refine ⟨hg.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) |>.restrictScalars ℝ).contDiff,
        ?_, fun x hx ↦ ?_⟩
      · exact (hgc.isCompact.image (by fun_prop : Continuous fun z : ℂ ↦ !₂[z])).of_isClosed_subset
          (isClosed_tsupport _) hχsupp
      · obtain ⟨z, hzg, rfl⟩ := hχsupp hx
        simpa using hh0 z hzg
    have h2 := integral_log_norm_mul_levi_eq_zero (n := 1) (F := fun x ↦ h (x 0))
      (isOpen_ne_fun (hh.continuous.comp hcoord) continuous_const)
      (differentiable_coord hh).differentiableOn (fun x hx ↦ hx) hχt (EuclideanSpace.single 0 1)
    rw [← measurePreserving_cn_one.integral_comp measurableEmbedding_cn_one] at h2
    have h3 (z : ℂ) : levi χ (!₂[z]) (EuclideanSpace.single 0 1) = Laplacian.laplacian g z / 4 := by
      have hχg : (fun w : ℂ ↦ χ (!₂[w])) = g := by
        ext w
        simp [hχ]
      have := laplacian_comp_single (χ := χ) (hχt.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        0 0 z
      simp only [he, hχg] at this
      linarith
    simp only [h3, Matrix.cons_val_zero, ← mul_div_assoc] at h2
    rw [integral_div] at h2
    linarith
  exact ⟨hlogh, hzero⟩

/-- The Lelong–Poincaré formula on `ℂ`, tested against the Laplacian. -/
private theorem integral_log_norm_mul_laplacian_eq {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ z, Real.log ‖σ z‖ * Laplacian.laplacian g z =
      2 * Real.pi * ∑' γ : Γ, g γ := by
  classical
  set s : Finset ℂ := (hΓ.finite_inter hgc.isCompact).toFinset with hs
  have hsΓ : ↑s ⊆ Γ := by simp [hs]
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, hh, heq, hz⟩ := exists_eq_prod_mul hσ h0 h1 s hsΓ
  have hh0 (z) (hzg : z ∈ tsupport g) : h z ≠ 0 := fun h' ↦ by
    have := hz z h'
    exact this.2 (by simp [hs, this.1, hzg])
  have htsum : ∑' γ : Γ, g γ = ∑ a ∈ s, g a := by
    rw [tsum_subtype Γ g, tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun a ha ↦ indicator_of_mem (hsΓ ha) g
    · intro a ha
      refine indicator_apply_eq_zero.2 fun haΓ ↦ image_eq_zero_of_notMem_tsupport fun hat ↦ ?_
      exact ha (by simp [hs, haΓ, hat])
  obtain ⟨hΔ, hΔc, -⟩ := laplacian_support hg2 hgc
  have hint (a : ℂ) : Integrable fun z ↦ Real.log ‖z - a‖ * Laplacian.laplacian g z := by
    have h2 : LocallyIntegrable fun z : ℂ ↦ Real.log ‖z - a‖ := by
      have h3 := TauCeti.locallyIntegrable_planarNewtonianKernel
      have h4 : LocallyIntegrable fun z : ℂ ↦ Real.log ‖z‖ := by
        refine (h3.smul (-(2 * Real.pi))).congr (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.smul_apply, TauCeti.planarNewtonianKernel_def, smul_eq_mul]
        field_simp
      have h5 := (measurePreserving_sub_right volume a).map_eq
      rw [← h5] at h4
      exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight a)).1 h4
    exact h2.integrable_smul_right_of_hasCompactSupport hΔ hΔc
  obtain ⟨hlogh, hzero⟩ := log_norm_mul_laplacian_of_ne_zero hh hg hgc hh0
  have hae : (fun z ↦ Real.log ‖σ z‖ * Laplacian.laplacian g z) =ᵐ[volume]
      fun z ↦ (∑ a ∈ s, Real.log ‖z - a‖ * Laplacian.laplacian g z) +
        Real.log ‖h z‖ * Laplacian.laplacian g z := by
    have hfin : ∀ᵐ z : ℂ, z ∉ Γ := by
      have := (hΓ.countable).ae_notMem volume
      exact this
    filter_upwards [hfin] with z hzΓ
    have h2 : h z ≠ 0 := fun h' ↦ hzΓ (hz z h').1
    have h3 (a) (ha : a ∈ s) : ‖z - a‖ ≠ 0 :=
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h' ↦ hzΓ (h' ▸ hsΓ ha))
    rw [heq z, norm_mul, norm_prod, Real.log_mul (Finset.prod_ne_zero_iff.2 h3)
      (norm_ne_zero_iff.2 h2), Real.log_prod h3, add_mul, Finset.sum_mul]
  rw [integral_congr_ae hae, integral_add (integrable_finsetSum _ fun a _ ↦ hint a) hlogh, hzero,
    add_zero, integral_finsetSum _ fun a _ ↦ hint a, htsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hg2 hgc a
  have h3 : (fun z ↦ Real.log ‖z - a‖ * Laplacian.laplacian g z) =
      fun z ↦ -(2 * Real.pi) *
        (Laplacian.laplacian g z * TauCeti.planarNewtonianKernel (z - a)) := by
    ext z
    rw [TauCeti.planarNewtonianKernel_def]
    field_simp
  rw [h3, integral_const_mul, h2]
  ring

/-- The Lelong–Poincaré formula in the plane: `∂∂̄ log |σ| = (π/2) ∑_{γ ∈ Γ} δ_γ`. -/
theorem integral_log_norm_mul_levi_one {δ : ℝ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    {χ : Cn 1 → ℝ} (hχ : IsTest univ χ) (v : Cn 1) :
    ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v = Real.pi / 2 * ‖v‖ ^ 2 * ∑' γ : Γ, χ !₂[(γ : ℂ)] := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have he (z : ℂ) : (0 : Cn 1) + EuclideanSpace.single 0 z = !₂[z] := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have hv : v = v 0 • (EuclideanSpace.single 0 1 : Cn 1) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have hnv : ‖v‖ = ‖v 0‖ := by
    conv_lhs => rw [hv]
    simp [norm_smul]
  set g : ℂ → ℝ := fun z ↦ χ (!₂[z])
  have hge : (fun w : ℂ ↦ χ (0 + EuclideanSpace.single 0 w)) = g := by
    ext w
    rw [he]
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [← hge]
    exact hχ.contDiff.comp (contDiff_const.add
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℂ)).symm.contDiff.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ ℂ) 0).contDiff))
  have hgc : HasCompactSupport g := hge ▸ hasCompactSupport_comp_single hχ.hasCompactSupport 0 0
  have hlev (z : ℂ) : levi χ (!₂[z]) v = ‖v‖ ^ 2 * (Laplacian.laplacian g z / 4) := by
    have h2 := laplacian_comp_single hχ2 0 0 z
    rw [hge, he] at h2
    conv_lhs => rw [hv]
    rw [levi_smul hχ2.contDiffAt, hnv, h2]
    ring
  rw [← measurePreserving_cn_one.integral_comp measurableEmbedding_cn_one]
  simp only [hlev, Matrix.cons_val_zero]
  have h3 : (fun z ↦ Real.log ‖σ z‖ * (‖v‖ ^ 2 * (Laplacian.laplacian g z / 4))) =
      fun z ↦ ‖v‖ ^ 2 / 4 * (Real.log ‖σ z‖ * Laplacian.laplacian g z) := by
    ext z
    ring
  rw [h3, integral_const_mul, integral_log_norm_mul_laplacian_eq hΓ hσ h0 h1 hgs hgc]
  ring

/-- A cut-off function around the point `z`. -/
theorem exists_isTest_ball {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (z : Cn n) :
    ∃ χ : Cn n → ℝ, IsTest (ball z r₂) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ closedBall z r₁, χ x = 1 := by
  obtain ⟨k, hk⟩ := exists_isCutoff n h₁ h₂
  have hsub : tsupport (fun x ↦ k (x - z)) ⊆ (fun x ↦ x - z) ⁻¹' tsupport k :=
    tsupport_comp_subset_preimage k (continuous_id.sub continuous_const)
  refine ⟨fun x ↦ k (x - z), ⟨hk.isTest.contDiff.comp (contDiff_id.sub contDiff_const),
    hk.isTest.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), fun x hx ↦ ?_⟩,
    fun x ↦ hk.mem_Icc _, fun x hx ↦ hk.eq_one _ ?_⟩
  · have := hk.isTest.tsupport_subset (hsub hx)
    rwa [mem_ball_zero_iff, ← dist_eq_norm] at this
  · rwa [mem_closedBall_zero_iff, ← dist_eq_norm]

/-- The mass of a `C²` plurisubharmonic function is the integral of its Levi form. -/
theorem leviMass_eq_lintegral {u : Cn n → ℝ} (hu : ContDiff ℝ 2 u) (h0 : ∀ x v, 0 ≤ levi u x v)
    (z v : Cn n) (r : ℝ) :
    leviMass u z r v = ∫⁻ x in ball z r, ENNReal.ofReal (levi u x v) := by
  have hcont : Continuous fun x ↦ levi u x v := continuous_levi hu v
  have key (χ : Cn n → ℝ) (hχ : IsTest univ χ) (hχ0 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (∫ x, u x * levi χ x v) =
        ∫⁻ x, ENNReal.ofReal (levi u x v * χ x) := by
    rw [integral_mul_levi isOpen_univ hu.contDiffOn hχ v]
    refine ofReal_integral_eq_lintegral_ofReal ?_
      (ae_of_all _ fun x ↦ mul_nonneg (h0 x v) (hχ0 x).1)
    exact (hcont.mul hχ.contDiff.continuous).integrable_of_hasCompactSupport
      hχ.hasCompactSupport.mul_left
  refine le_antisymm (iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ ?_) ?_
  · rw [key χ ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ hχ0,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ ball z r
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (h0 x v) (hχ0 x).2)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ.tsupport_subset h), mul_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set e : ℕ → ℝ := fun k ↦ r - r / ((k : ℝ) + 2)
  have he0 (k : ℕ) : 0 < e k := by
    have : r / ((k : ℝ) + 2) < r := div_lt_self hr (by linarith)
    exact sub_pos.2 this
  have her (k : ℕ) : e k < r := sub_lt_self _ (by positivity)
  have hmono : Monotone e := fun a b hab ↦ by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)) _
  have hU : ball z r = ⋃ k, ball z (e k) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun k ↦ ball_subset_ball (her k).le)
    have ht : Tendsto e atTop (𝓝 (r - 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [sub_zero] at ht
    obtain ⟨k, hk⟩ := (ht.eventually_const_lt (mem_ball.1 hx)).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  rw [hU, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun a b hab ↦ ball_subset_ball (hmono hab))]
  refine iSup_le fun k ↦ ?_
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_isTest_ball (n := n) (r₁ := e k) (r₂ := (e k + r) / 2)
    (he0 k) (by linarith [her k]) z
  have hχr : IsTest (ball z r) χ :=
    ⟨hχ.contDiff, hχ.hasCompactSupport,
      hχ.tsupport_subset.trans (ball_subset_ball (by linarith [her k]))⟩
  refine le_trans ?_ (le_iSup_of_le χ (le_iSup_of_le hχr (le_iSup_of_le hχ0 le_rfl)))
  rw [key χ ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ hχ0]
  refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_)
    (setLIntegral_le_lintegral (ball z (e k)) _)
  rw [hχ1 x (ball_subset_closedBall hx), mul_one]

/-- The mass of the points of a separated set. -/
theorem leviMass_log_line {δ : ℝ} {σ : ℂ → ℂ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (hσ : Differentiable ℂ σ) (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (h1 : ∀ z ∈ Γ, deriv σ z ≠ 0)
    (w v : Cn 1) (s : ℝ) :
    leviMass (fun x : Cn 1 ↦ Real.log ‖σ (x 0)‖) w s v =
      ENNReal.ofReal (Real.pi / 2 * ‖v‖ ^ 2 * count Γ (w 0) s) := by
  classical
  set e : ℂ → Cn 1 := fun ζ ↦ !₂[ζ] with he
  have hdist (ζ : ℂ) : dist (e ζ) w = dist ζ (w 0) := by
    simp [he, EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  have hfin : (Γ ∩ ball (w 0) s).Finite :=
    (hΓ.finite_inter (isCompact_closedBall (w 0) s)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set F := hfin.toFinset with hF
  have hcount : count Γ (w 0) s = F.card := by
    rw [count, ncard_eq_toFinset_card _ hfin]
  have hsum (χ : Cn 1 → ℝ) (hχ : IsTest (ball w s) χ) :
      ∫ x, Real.log ‖σ (x 0)‖ * levi χ x v = Real.pi / 2 * ‖v‖ ^ 2 * ∑ a ∈ F, χ (e a) := by
    rw [integral_log_norm_mul_levi_one hΓ hσ h0 h1
      ⟨hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩ v]
    congr 1
    change ∑' γ : Γ, χ (e γ) = _
    rw [tsum_subtype Γ fun a ↦ χ (e a), tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun a ha ↦ indicator_of_mem ?_ fun a ↦ χ (e a)
      rw [hF, Finite.mem_toFinset] at ha
      exact ha.1
    · refine fun a ha ↦ indicator_apply_eq_zero.2 fun haΓ ↦
        image_eq_zero_of_notMem_tsupport fun hat ↦ ha ?_
      have := hχ.tsupport_subset hat
      rw [mem_ball, hdist] at this
      rw [hF, Finite.mem_toFinset]
      exact ⟨haΓ, this⟩
  have hC : 0 ≤ Real.pi / 2 * ‖v‖ ^ 2 := by positivity
  refine le_antisymm (iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun hχ0 ↦ ?_) ?_
  · rw [hsum χ hχ, hcount]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
    exact (Finset.sum_le_sum fun a _ ↦ (hχ0 (e a)).2).trans (by simp)
  rcases F.eq_empty_or_nonempty with hF0 | hF0
  · simp [hcount, hF0]
  have hFb (a) (ha : a ∈ F) : dist a (w 0) < s := by
    rw [hF, Finite.mem_toFinset] at ha
    exact ha.2
  have hs : 0 < s := by
    obtain ⟨a, ha⟩ := hF0
    exact dist_nonneg.trans_lt (hFb a ha)
  set t : ℝ := max (s / 2) (F.sup' hF0 fun a ↦ dist a (w 0))
  have hts : t < s := max_lt (half_lt_self hs) ((Finset.sup'_lt_iff hF0).2 hFb)
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_isTest_ball (n := 1) (r₁ := t) (r₂ := (t + s) / 2)
    ((half_pos hs).trans_le (le_max_left _ _)) (by linarith) w
  have hχs : IsTest (ball w s) χ :=
    ⟨hχ.contDiff, hχ.hasCompactSupport,
      hχ.tsupport_subset.trans (ball_subset_ball (by linarith))⟩
  refine le_trans (le_of_eq ?_) (le_iSup_of_le χ (le_iSup_of_le hχs (le_iSup_of_le hχ0 le_rfl)))
  rw [hsum χ hχs, hcount]
  have h2 (a) (ha : a ∈ F) : χ (e a) = 1 := by
    refine hχ1 _ ?_
    rw [mem_closedBall, hdist]
    exact (Finset.le_sup' (fun a ↦ dist a (w 0)) ha).trans (le_max_right _ _)
  rw [Finset.sum_congr rfl h2]
  simp

/-- On a discrete zero set in `ℂ` every function is holomorphic. -/
theorem isHolomorphicOn_of_isSeparated {δ : ℝ} {σ : ℂ → ℂ} {Γ : Set ℂ} (hΓ : IsSeparated δ Γ)
    (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ) (f : Cn 1 → ℂ) :
    IsHolomorphicOn (fun x : Cn 1 ↦ σ (x 0)) f := by
  intro w hw
  have hwΓ : w 0 ∈ Γ := (h0 _).1 hw
  refine ⟨fun _ ↦ f w, analyticAt_const, ?_⟩
  have hc : Continuous fun x : Cn 1 ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
  filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (w 0) hΓ.1)] with z hz hzW
  have h2 : z 0 = w 0 := by
    by_contra h
    exact (hΓ.2 _ ((h0 _).1 hzW) _ hwΓ h).not_gt (mem_ball.1 hz)
  congr 1
  ext i
  rw [Subsingleton.elim i 0, h2]

end FH

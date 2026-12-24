/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Weakly holomorphic functions on `ℂⁿ`

See `blueprint/M03_WeaklyHolomorphic.md`. The operator `∂̄` is `TauCeti.conjWirtingerDeriv`; a
`(0,1)`-form is a function `Cn n → (Cn n →L⋆[ℂ] ℂ)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The coordinate expansion of a vector of `ℂⁿ`. -/
theorem sum_smul_single (v : Cn n) : ∑ j, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v

/-- `∂_v f` has compact support if `f` has. -/
theorem hasCompactSupport_wirtingerDeriv_apply {f : Cn n → ℂ} (hf : HasCompactSupport f)
    (v : Cn n) : HasCompactSupport fun z ↦ wirtingerDeriv f z v := by
  simp only [wirtingerDeriv_apply]
  exact ((hf.fderiv_apply ℝ v).sub ((hf.fderiv_apply ℝ (I • v)).smul_left
    (f := fun _ ↦ I))).smul_left (f := fun _ ↦ (2 : ℂ)⁻¹)

/-- `∂̄_v f` has compact support if `f` has. -/
theorem hasCompactSupport_conjWirtingerDeriv_apply {f : Cn n → ℂ} (hf : HasCompactSupport f)
    (v : Cn n) : HasCompactSupport fun z ↦ conjWirtingerDeriv f z v := by
  simp only [conjWirtingerDeriv_apply]
  exact ((hf.fderiv_apply ℝ v).add ((hf.fderiv_apply ℝ (I • v)).smul_left
    (f := fun _ ↦ I))).smul_left (f := fun _ ↦ (2 : ℂ)⁻¹)

/-- Two real differentiable functions with the same `∂̄` differ by a holomorphic function. -/
theorem differentiable_sub_of_conjWirtingerDeriv_eq {u v : Cn n → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (h : ∀ z, conjWirtingerDeriv u z = conjWirtingerDeriv v z) :
    Differentiable ℂ fun z ↦ u z - v z := fun z ↦
  (differentiableAt_iff_conjWirtingerDeriv_eq_zero ((hu z).sub (hv z))).2 <| by
    rw [conjWirtingerDeriv_sub (hu z) (hv z), h, sub_self]

/-- Integration by parts for `∂̄`. -/
theorem integral_mul_conjWirtingerDeriv {u χ : Cn n → ℂ} (hu : ContDiff ℝ 1 u)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (v : Cn n) :
    ∫ z, u z * conjWirtingerDeriv χ z v = -∫ z, conjWirtingerDeriv u z v * χ z := by
  have hdu (w : Cn n) : Continuous fun z ↦ fderiv ℝ u z w :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdχ (w : Cn n) : Continuous fun z ↦ fderiv ℝ χ z w :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₁ (w : Cn n) : Integrable fun z ↦ u z * fderiv ℝ χ z w :=
    (hu.continuous.mul (hdχ w)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w).mul_left
  have hi₂ (w : Cn n) : Integrable fun z ↦ fderiv ℝ u z w * χ z :=
    ((hdu w).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have key (w : Cn n) : ∫ z, u z * fderiv ℝ χ z w = -∫ z, fderiv ℝ u z w * χ z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₂ w) (hi₁ w)
      ((hu.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ ↦ hu.differentiable one_ne_zero x) (fun x _ ↦ hχ.differentiable one_ne_zero x)
  have h₁ : (fun z ↦ u z * conjWirtingerDeriv χ z v) = fun z ↦
      (2 : ℂ)⁻¹ * (u z * fderiv ℝ χ z v) + (2 : ℂ)⁻¹ * I * (u z * fderiv ℝ χ z (I • v)) := by
    funext z
    rw [conjWirtingerDeriv_apply]
    simp only [smul_eq_mul]
    ring
  have h₂ : (fun z ↦ conjWirtingerDeriv u z v * χ z) = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ u z v * χ z) + (2 : ℂ)⁻¹ * I * (fderiv ℝ u z (I • v) * χ z) := by
    funext z
    rw [conjWirtingerDeriv_apply]
    simp only [smul_eq_mul]
    ring
  rw [h₁, h₂, integral_add ((hi₁ _).const_mul _) ((hi₁ _).const_mul _),
    integral_add ((hi₂ _).const_mul _) ((hi₂ _).const_mul _)]
  simp only [integral_const_mul, key]
  ring

/-- The Laplacian on `ℂⁿ` as twice the sum of the `∂̄ⱼ` of the derivatives `2 ∂ⱼ`. -/
private theorem laplacian_eq_sum_conjWirtingerDeriv {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : Cn n) :
    ((Laplacian.laplacian f z : ℝ) : ℂ) = 2 * ∑ j, conjWirtingerDeriv
      (fun y ↦ (fderiv ℝ f y (EuclideanSpace.single j 1) : ℂ)
        - I * (fderiv ℝ f y (I • EuclideanSpace.single j 1) : ℂ)) z
      (EuclideanSpace.single j 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hz : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (hd.differentiable (by simp) z).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ f z :=
    (contDiff_infty.1 hf 2).contDiffAt.isSymmSndFDerivAt (by simp)
  have key (a : Cn n) : conjWirtingerDeriv
      (fun y ↦ (fderiv ℝ f y a : ℂ) - I * (fderiv ℝ f y (I • a) : ℂ)) z a =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ f) z a a : ℂ)
        + (fderiv ℝ (fderiv ℝ f) z (I • a) (I • a) : ℂ)) := by
    have hb (b : Cn n) := ofRealCLM.hasFDerivAt.comp z (hz.clm_apply (hasFDerivAt_const b z))
    have h' : HasFDerivAt (fun y ↦ (fderiv ℝ f y a : ℂ) - I * (fderiv ℝ f y (I • a) : ℂ)) _ z :=
      (hb a).sub ((hb (I • a)).const_mul I)
    rw [conjWirtingerDeriv_apply, h'.fderiv]
    simp [hs (I • a) a]
    ring_nf
    simp
  let b : OrthonormalBasis ((_ : Fin n) × Fin 2) ℝ (Cn n) :=
    Pi.orthonormalBasis fun _ ↦ Complex.orthonormalBasisOneI
  have hb (j : Fin n) (k : Fin 2) :
      b ⟨j, k⟩ = EuclideanSpace.single j (Complex.orthonormalBasisOneI k) := by
    simp [b, Pi.orthonormalBasis_apply]
  have hI (j : Fin n) : (I • EuclideanSpace.single j 1 : Cn n) = EuclideanSpace.single j I := by
    ext i; simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [iteratedFDeriv_two_apply, Fintype.sum_sigma, Fin.sum_univ_two,
    hb, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hI, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by rw [key]; ring

/-- Weyl's lemma: a locally integrable function with `∂̄u = 0` in the sense of distributions is
almost everywhere equal to an entire function. -/
theorem exists_differentiable_ae_eq {u : Cn n → ℂ} (hu : LocallyIntegrable u)
    (h : ∀ χ : Cn n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ u =ᵐ[volume] H := by
  have hw : WeaklyHarmonicOn volume (⊤ : TopologicalSpace.Opens (Cn n)) u := by
    refine weaklyHarmonicOn_iff.2 ⟨hu.locallyIntegrableOn _, fun φ ↦ ?_⟩
    have hf : ContDiff ℝ ∞ (φ : Cn n → ℝ) := φ.contDiff
    have hd : ContDiff ℝ ∞ (fderiv ℝ (φ : Cn n → ℝ)) := hf.fderiv_right (by simp)
    set χ : Fin n → Cn n → ℂ := fun j y ↦
      (fderiv ℝ (φ : Cn n → ℝ) y (EuclideanSpace.single j 1) : ℂ)
        - I * (fderiv ℝ (φ : Cn n → ℝ) y (I • EuclideanSpace.single j 1) : ℂ) with hχdef
    have hχ (j : Fin n) : ContDiff ℝ ∞ (χ j) := by
      have h (a : Cn n) : ContDiff ℝ ∞ fun y ↦ (fderiv ℝ (φ : Cn n → ℝ) y a : ℂ) :=
        ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)
      exact (h _).sub (contDiff_const.mul (h _))
    have hχc (j : Fin n) : HasCompactSupport (χ j) := by
      have h (a : Cn n) : HasCompactSupport fun y ↦ (fderiv ℝ (φ : Cn n → ℝ) y a : ℂ) :=
        (φ.hasCompactSupport.fderiv_apply ℝ a).comp_left ofReal_zero
      exact (h _).sub ((h _).mul_left (f := fun _ ↦ I))
    have hi (j : Fin n) : Integrable fun z ↦
        u z * conjWirtingerDeriv (χ j) z (EuclideanSpace.single j 1) := by
      exact hu.integrable_smul_right_of_hasCompactSupport
        ((contDiff_infty.1 (hχ j) 1).continuous_conjWirtingerDeriv_apply _)
        (hasCompactSupport_conjWirtingerDeriv_apply (hχc j) _)
    have heq : (fun x ↦ Laplacian.laplacian (φ : Cn n → ℝ) x • u x) = fun x ↦
        ∑ j, 2 * (u x * conjWirtingerDeriv (χ j) x (EuclideanSpace.single j 1)) := by
      funext x
      rw [real_smul, laplacian_eq_sum_conjWirtingerDeriv hf x, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hχdef]; ring
    rw [heq, integral_finsetSum _ fun j _ ↦ (hi j).const_mul 2]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_const_mul, h (χ j) (hχ j) (hχc j), mul_zero]
  obtain ⟨H, hH, huH⟩ := hw.exists_harmonicOnNhd_ae_eq
  replace huH : u =ᵐ[volume] H := by simpa using huH
  have hH2 : ContDiff ℝ 2 H := contDiff_iff_contDiffAt.2 fun x ↦ (hH x (by simp)).1
  have hH1 : ContDiff ℝ 1 H := hH2.of_le one_le_two
  refine ⟨H, fun z ↦ ?_, huH⟩
  refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero
    (hH1.differentiable one_ne_zero z)).2 (ContinuousLinearMap.ext fun v ↦ ?_)
  have hcont := hH1.continuous_conjWirtingerDeriv_apply v
  have hae : ∀ᵐ x : Cn n, conjWirtingerDeriv H x v = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun g hg hgc ↦ ?_
    set χ : Cn n → ℂ := fun x ↦ (g x : ℂ)
    have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp hg
    have hχc : HasCompactSupport χ := hgc.comp_left ofReal_zero
    have h0 : ∫ x, H x * conjWirtingerDeriv χ x v = 0 := by
      rw [← h χ hχ hχc v]
      exact integral_congr_ae (huH.mono fun x hx ↦ by simp only [hx])
    rw [integral_mul_conjWirtingerDeriv hH1 (contDiff_infty.1 hχ 1) hχc,
      neg_eq_zero] at h0
    rw [← h0]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [χ, mul_comm])
  exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae) z

/-- A `(0,1)`-form with smooth coefficients which is `∂̄`-closed. -/
structure IsClosedForm (g : Cn n → (Cn n →L⋆[ℂ] ℂ)) : Prop where
  contDiff : ContDiff ℝ ∞ g
  closed : ∀ z v w,
    conjWirtingerDeriv (fun y ↦ g y w) z v = conjWirtingerDeriv (fun y ↦ g y v) z w

/-- The values of a smooth closed form on a fixed vector are smooth. -/
theorem IsClosedForm.contDiff_apply {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (w : Cn n) : ContDiff ℝ ∞ fun z ↦ g z w :=
  ((ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) w).restrictScalars ℝ).contDiff.comp hg.contDiff

/-- The norm of an antilinear functional on `ℂⁿ` is the Euclidean norm of its coefficients. -/
theorem norm_sq_antilinear (g : Cn n →L⋆[ℂ] ℂ) :
    ‖g‖ ^ 2 = ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 := by
  set a : Cn n := WithLp.toLp 2 fun j ↦ g (EuclideanSpace.single j 1)
  have ha : ∑ j, ‖g (EuclideanSpace.single j 1)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hv (v : Cn n) : g v = inner ℂ v a := by
    conv_lhs => rw [← sum_smul_single v]
    simp [map_sum, PiLp.inner_apply, a, mul_comm]
  rw [ha]
  congr 1
  apply le_antisymm
  · refine g.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rw [hv, mul_comm]; exact norm_inner_le_norm v a
  · by_cases h : a = 0
    · simp [h]
    · have h1 := g.le_opNorm a
      rw [hv, inner_self_eq_norm_sq_to_K] at h1
      have h2 : 0 < ‖a‖ := norm_pos_iff.2 h
      simp at h1
      nlinarith

/-- An antilinear functional on `ℂⁿ` in coordinates. -/
theorem eq_sum_innerSLFlip (g : Cn n →L⋆[ℂ] ℂ) :
    g = ∑ j, g (EuclideanSpace.single j 1) •
      (innerSLFlip ℂ (EuclideanSpace.single j (1 : ℂ)) : Cn n →L⋆[ℂ] ℂ) := by
  ext v
  conv_lhs => rw [← sum_smul_single v]
  simp [map_sum, sum_apply, mul_comm, EuclideanSpace.inner_single_right]

/-- A map with values in the antilinear functionals is smooth if its values are. -/
theorem contDiff_antilinear {g : Cn n → (Cn n →L⋆[ℂ] ℂ)}
    (h : ∀ v, ContDiff ℝ ∞ fun z ↦ g z v) : ContDiff ℝ ∞ g := by
  rw [show g = fun z ↦ ∑ j, g z (EuclideanSpace.single j 1) •
    (innerSLFlip ℂ (EuclideanSpace.single j (1 : ℂ)) : Cn n →L⋆[ℂ] ℂ) from
      funext fun z ↦ eq_sum_innerSLFlip _]
  exact ContDiff.sum fun j _ ↦ (h _).smul contDiff_const

/-- `∂̄u` is a smooth closed form. -/
theorem isClosedForm_dbar {u : Cn n → ℂ} (hu : ContDiff ℝ ∞ u) :
    IsClosedForm (conjWirtingerDeriv u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  refine ⟨contDiff_antilinear fun v ↦ ?_, fun z v w ↦ ?_⟩
  · simp only [conjWirtingerDeriv_apply]
    have h (w : Cn n) : ContDiff ℝ ∞ fun z ↦ fderiv ℝ u z w := hd.clm_apply contDiff_const
    exact (contDiff_const (c := (2 : ℂ)⁻¹)).mul ((h v).add ((contDiff_const (c := I)).mul (h _)))
  · exact conjWirtingerDeriv_conjWirtingerDeriv_comm
      (contDiff_infty.1 hu 2).contDiffAt w v

end FH

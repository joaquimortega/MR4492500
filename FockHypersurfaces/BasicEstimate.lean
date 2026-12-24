/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi
public import FockHypersurfaces.WeaklyHolomorphic
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# The basic `L²` estimate for `∂̄` on test forms

See `blueprint/M04_BasicEstimate.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- For a `C²` real function `f`, the mixed second
Wirtinger derivative `\bar∂_v ∂_w f` is the Levi form `leviForm f x v w`.
Copied from `TauCeti.Analysis.Complex.Wirtinger.LeviForm` (The Tau Ceti contributors, Apache 2.0),
a module which is not part of the prebuilt packages. -/
theorem conjWirtingerDeriv_wirtingerDeriv_eq_leviForm {f : Cn n → ℝ} {x : Cn n}
    (hf : ContDiffAt ℝ 2 f x) (v w : Cn n) :
    conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) x v =
      leviForm f x v w := by
  have hD := hf.hasFDerivAt_fderiv_ofReal_comp_apply
  have hd : HasFDerivAt (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) _ x :=
    (((hD w).sub ((hD (I • w)).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun y ↦ wirtingerDeriv_apply _ y w)
  rw [conjWirtingerDeriv_apply, hd.fderiv]
  apply Complex.ext <;> simp <;> ring

private theorem contDiff_wirtingerDeriv_apply {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (v : Cn n) :
    ContDiff ℝ ∞ fun z ↦ wirtingerDeriv f z v :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.wirtingerDeriv_apply (m := ∞) (by simp) v

private theorem contDiff_conjWirtingerDeriv_apply {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (v : Cn n) : ContDiff ℝ ∞ fun z ↦ conjWirtingerDeriv f z v :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.conjWirtingerDeriv_apply (m := ∞) (by simp) v

/-- The operator `δ_v f = ∂_v f - (∂_v φ) f`. -/
private def delta (φ : Cn n → ℝ) (v : Cn n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  wirtingerDeriv f z v - wirtingerDeriv (fun x ↦ (φ x : ℂ)) z v * f z

private theorem contDiff_delta {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : Cn n → ℂ}
    (hf : ContDiff ℝ ∞ f) (v : Cn n) : ContDiff ℝ ∞ (delta φ v f) :=
  (contDiff_wirtingerDeriv_apply hf v).sub
    ((contDiff_wirtingerDeriv_apply (ofRealCLM.contDiff.comp hφ) v).mul hf)

private theorem hasCompactSupport_delta (φ : Cn n → ℝ) {f : Cn n → ℂ}
    (hf : HasCompactSupport f) (v : Cn n) : HasCompactSupport (delta φ v f) :=
  (hasCompactSupport_wirtingerDeriv_apply hf v).sub (hf.mul_left
    (f := fun z ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) z v))

/-- Integration by parts for `∂̄` when one of the two factors has compact support. -/
private theorem integral_mul_conjWirtingerDeriv_of_or {u χ : Cn n → ℂ} (hu : ContDiff ℝ 1 u)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport u ∨ HasCompactSupport χ) (v : Cn n) :
    ∫ z, u z * conjWirtingerDeriv χ z v = -∫ z, conjWirtingerDeriv u z v * χ z := by
  rcases hc with hc | hc
  · have h := integral_mul_conjWirtingerDeriv hχ hu hc v
    simp only [mul_comm (χ _), mul_comm (conjWirtingerDeriv χ _ v)] at h
    rw [h, neg_neg]
  · exact integral_mul_conjWirtingerDeriv hu hχ hc v

/-- `-δ_v` is the formal adjoint of `∂̄_v` in `L²(e^{-φ})`. -/
private theorem integral_delta_mul_conj {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {f g : Cn n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) (v : Cn n) :
    ∫ z, delta φ v f z * conj (g z) * Real.exp (-φ z) =
      -∫ z, f z * conj (conjWirtingerDeriv g z v) * Real.exp (-φ z) := by
  set E : Cn n → ℂ := fun z ↦ (Real.exp (-φ z) : ℂ)
  have hEs : ContDiff ℝ ∞ E := ofRealCLM.contDiff.comp hφ.neg.exp
  set F : Cn n → ℂ := fun z ↦ f z * E z
  have hFs : ContDiff ℝ ∞ F := hf.mul hEs
  have hconj : ContDiff ℝ ∞ fun z ↦ conj (F z) := conjCLE.contDiff.comp hFs
  have hdF (z : Cn n) : wirtingerDeriv F z v = delta φ v f z * E z := by
    have hEd : HasFDerivAt E (E z • -fderiv ℝ (fun x ↦ (φ x : ℂ)) z) z := by
      have h1 := (hφ.differentiable (by simp) z).hasFDerivAt
      have h2 := ofRealCLM.hasFDerivAt.comp z h1.neg.exp
      have h3 : fderiv ℝ (fun x ↦ (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) :=
        (ofRealCLM.hasFDerivAt.comp z h1).fderiv
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [E, h3]
    have hFd := (hf.differentiable (by simp) z).hasFDerivAt.mul hEd
    rw [wirtingerDeriv_apply, show fderiv ℝ F z = _ from hFd.fderiv, delta, wirtingerDeriv_apply,
      wirtingerDeriv_apply]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hc' : HasCompactSupport (fun z ↦ conj (F z)) ∨ HasCompactSupport g :=
    hc.imp_left fun h ↦ (h.mul_right (f' := E)).comp_left (map_zero _)
  have key := integral_mul_conjWirtingerDeriv_of_or (contDiff_infty.1 hconj 1)
    (contDiff_infty.1 hg 1) hc' v
  have key' := congrArg conj key
  rw [map_neg, ← integral_conj, ← integral_conj] at key'
  have h₁ : (fun z ↦ conj (conj (F z) * conjWirtingerDeriv g z v)) =
      fun z ↦ f z * conj (conjWirtingerDeriv g z v) * E z := by
    funext z
    rw [map_mul, conj_conj]
    simp only [F]
    ring
  have h₂ : (fun z ↦ conj (conjWirtingerDeriv (fun y ↦ conj (F y)) z v * g z)) =
      fun z ↦ delta φ v f z * conj (g z) * E z := by
    funext z
    rw [map_mul, conjWirtingerDeriv_conj_comp_apply, conj_conj, hdF]
    ring
  rw [h₁, h₂] at key'
  rw [key', neg_neg]

/-- The formal adjoint `δα = -∑ⱼ (∂ⱼαⱼ - (∂ⱼφ) αⱼ)` of `∂̄` in `L²(e^{-φ})`. -/
def dbarAdj (φ : Cn n → ℝ) (α : Fin n → Cn n → ℂ) (z : Cn n) : ℂ :=
  -∑ j, (wirtingerDeriv (α j) z (EuclideanSpace.single j 1) -
    wirtingerDeriv (fun x ↦ (φ x : ℂ)) z (EuclideanSpace.single j 1) * α j z)

private theorem dbarAdj_eq (φ : Cn n → ℝ) (α : Fin n → Cn n → ℂ) (z : Cn n) :
    dbarAdj φ α z = -∑ j, delta φ (EuclideanSpace.single j 1) (α j) z :=
  rfl

/-- The adjoint of `∂̄` on test forms. -/
theorem integral_dbarAdj {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {α : Fin n → Cn n → ℂ}
    (hα : ∀ j, ContDiff ℝ ∞ (α j)) (hαc : ∀ j, HasCompactSupport (α j)) {u : Cn n → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    ∫ z, u z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
      ∫ z, (∑ j, conjWirtingerDeriv u z (EuclideanSpace.single j 1) * conj (α j z)) *
        Real.exp (-φ z) := by
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  set e : Fin n → Cn n := fun j ↦ EuclideanSpace.single j 1
  have hi₁ (j : Fin n) : Integrable fun z ↦
      u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z) :=
    ((hu.continuous.mul (continuous_conj.comp (contDiff_delta hφ (hα j) (e j)).continuous)).mul
      hE).integrable_of_hasCompactSupport
      ((((hasCompactSupport_delta φ (hαc j) (e j)).comp_left (map_zero _)).mul_left).mul_right)
  have hi₂ (j : Fin n) : Integrable fun z ↦
      conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z) :=
    (((contDiff_conjWirtingerDeriv_apply hu (e j)).continuous.mul
      (continuous_conj.comp (hα j).continuous)).mul hE).integrable_of_hasCompactSupport
      (((hαc j).comp_left (map_zero _)).mul_left).mul_right
  have h₁ : (fun z ↦ u z * conj (dbarAdj φ α z) * Real.exp (-φ z)) =
      fun z ↦ -∑ j, u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z) := by
    funext z
    rw [dbarAdj_eq, map_neg, map_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  have h₂ : (fun z ↦ (∑ j, conjWirtingerDeriv u z (e j) * conj (α j z)) * Real.exp (-φ z)) =
      fun z ↦ ∑ j, conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z) := by
    funext z
    rw [Finset.sum_mul]
  rw [h₁, h₂, integral_neg, integral_finsetSum _ fun j _ ↦ hi₁ j,
    integral_finsetSum _ fun j _ ↦ hi₂ j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have key := congrArg conj
    (integral_delta_mul_conj hφ (hα j) hu (.inl (hαc j)) (e j))
  rw [map_neg, ← integral_conj, ← integral_conj] at key
  simp only [map_mul, conj_conj, conj_ofReal] at key
  have h₃ : (fun z ↦ u z * conj (delta φ (e j) (α j) z) * Real.exp (-φ z)) =
      fun z ↦ conj (delta φ (e j) (α j) z) * u z * Real.exp (-φ z) := by
    funext z; ring
  have h₄ : (fun z ↦ conjWirtingerDeriv u z (e j) * conj (α j z) * Real.exp (-φ z)) =
      fun z ↦ conj (α j z) * conjWirtingerDeriv u z (e j) * Real.exp (-φ z) := by
    funext z; ring
  rw [h₃, h₄, key, neg_neg]

/-- The integral `∫ δⱼαⱼ conj (δₖαₖ) e^{-φ}` after two integrations by parts. -/
private theorem integral_delta_mul_conj_delta {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f)
    (a b : Cn n) :
    ∫ z, delta φ a f z * conj (delta φ b g z) * Real.exp (-φ z) =
      ∫ z, conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z)
        + f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) := by
  set L : Cn n → ℂ := fun z ↦ leviForm φ z a b
  have hΦ : ContDiff ℝ ∞ fun x ↦ (φ x : ℂ) := ofRealCLM.contDiff.comp hφ
  have hLeq (z : Cn n) :
      conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y b) z a = L z :=
    conjWirtingerDeriv_wirtingerDeriv_eq_leviForm
      (contDiff_infty.1 hφ 2).contDiffAt a b
  have hLs : Continuous L := by
    rw [show L = _ from funext fun z ↦ (hLeq z).symm]
    exact (contDiff_conjWirtingerDeriv_apply
      (contDiff_wirtingerDeriv_apply hΦ b) a).continuous
  have hE : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp hφ.continuous.neg.rexp
  have hcomm (z : Cn n) : conjWirtingerDeriv (delta φ b g) z a =
      delta φ b (fun y ↦ conjWirtingerDeriv g y a) z - L z * g z := by
    have hdiff {F : Cn n → ℂ} (hF : ContDiff ℝ ∞ F) : Differentiable ℝ F :=
      hF.differentiable (by simp)
    have h₁ := hdiff (contDiff_wirtingerDeriv_apply hg b) z
    have h₂ := hdiff (contDiff_wirtingerDeriv_apply hΦ b) z
    have h₃ := hdiff hg z
    unfold delta
    rw [conjWirtingerDeriv_fun_sub h₁ (by exact h₂.mul h₃), conjWirtingerDeriv_fun_mul h₂ h₃]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← wirtingerDeriv_conjWirtingerDeriv_comm (contDiff_infty.1 hg 2).contDiffAt, hLeq]
    ring
  have hδ := contDiff_delta hφ hg b
  have hga := contDiff_conjWirtingerDeriv_apply hg a
  have hfb := contDiff_conjWirtingerDeriv_apply hf b
  have hfbc := hasCompactSupport_conjWirtingerDeriv_apply hfc b
  rw [integral_delta_mul_conj hφ hf hδ (.inl hfc) a]
  have hi₁ : Integrable fun z ↦
      f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z) :=
    ((hf.continuous.mul (continuous_conj.comp
      (contDiff_delta hφ hga b).continuous)).mul hE).integrable_of_hasCompactSupport
      (hfc.mul_right.mul_right)
  have hL' (z : Cn n) : leviForm φ z b a = conj (L z) :=
    ((isSymm_leviForm (contDiff_infty.1 hφ 2).contDiffAt).eq a b).symm
  have hi₂ : Integrable fun z ↦ f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) := by
    simp only [hL']
    exact (((hf.continuous.mul (continuous_conj.comp hg.continuous)).mul
      (continuous_conj.comp hLs)).mul hE).integrable_of_hasCompactSupport
      (hfc.mul_right.mul_right.mul_right)
  have hi₃ : Integrable fun z ↦
      conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z) :=
    ((hfb.continuous.mul (continuous_conj.comp hga.continuous)).mul
      hE).integrable_of_hasCompactSupport (hfbc.mul_right.mul_right)
  have h₁ : (fun z ↦ f z * conj (conjWirtingerDeriv (delta φ b g) z a) * Real.exp (-φ z)) =
      fun z ↦ f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z)
        - f z * conj (g z) * leviForm φ z b a * Real.exp (-φ z) := by
    funext z
    rw [hcomm, map_sub, map_mul, hL']
    ring
  have h₂ : ∫ z, f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * Real.exp (-φ z)
      = -∫ z, conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a) * Real.exp (-φ z) := by
    have key := congrArg conj (integral_delta_mul_conj hφ hga hf (.inr hfc) b)
    rw [map_neg, ← integral_conj, ← integral_conj] at key
    simp only [map_mul, conj_conj, conj_ofReal] at key
    have h₃ : (fun z ↦ f z * conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z)
          * Real.exp (-φ z)) =
        fun z ↦ conj (delta φ b (fun y ↦ conjWirtingerDeriv g y a) z) * f z
          * Real.exp (-φ z) := by
      funext z; ring
    have h₄ : (fun z ↦ conjWirtingerDeriv f z b * conj (conjWirtingerDeriv g z a)
          * Real.exp (-φ z)) =
        fun z ↦ conj (conjWirtingerDeriv g z a) * conjWirtingerDeriv f z b * Real.exp (-φ z) := by
      funext z; ring
    rw [h₃, h₄, key]
  rw [h₁, integral_sub hi₁ hi₂, h₂, integral_add hi₃ hi₂]
  ring

private theorem integrable_norm_sq_mul_exp {φ : Cn n → ℝ} (hφ : Continuous φ) {g : Cn n → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  have h : HasCompactSupport fun z ↦ ‖g z‖ ^ 2 :=
    hgc.comp_left (g := fun w : ℂ ↦ ‖w‖ ^ 2) (by simp)
  exact ((hg.norm.pow 2).mul hφ.neg.rexp).integrable_of_hasCompactSupport h.mul_right

/-- The pointwise inequality behind the basic estimate. -/
private theorem le_re_sum {φ : Cn n → ℝ} {c : ℝ} (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v)
    (z : Cn n) (a : Fin n → Fin n → ℂ) (x : Fin n → ℂ) :
    c * (∑ j, ‖x j‖ ^ 2) - (∑ i, ∑ j, ‖a i j - a j i‖ ^ 2) / 2 ≤
      (∑ j, ∑ k, (a k j * conj (a j k) + x j * conj (x k) *
        leviForm φ z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1))).re := by
  set v : Cn n := WithLp.toLp 2 x
  have hvs : v = ∑ j, x j • EuclideanSpace.single j (1 : ℂ) := (sum_smul_single v).symm
  have hlevi : (∑ j, ∑ k, x j * conj (x k) *
      leviForm φ z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) =
      leviForm φ z v v := by
    conv_rhs => rw [hvs]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : ∑ j, ‖x j‖ ^ 2 = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∑ i, ∑ j, ‖a i j - a j i‖ ^ 2 =
      2 * (∑ i, ∑ j, ‖a i j‖ ^ 2) - 2 * ∑ j, ∑ k, (a k j * conj (a j k)).re := by
    have h (i j : Fin n) : ‖a i j - a j i‖ ^ 2 =
        ‖a i j‖ ^ 2 + ‖a j i‖ ^ 2 - 2 * (a j i * conj (a i j)).re := by
      have h' : (a i j * conj (a j i)).re = (a j i * conj (a i j)).re := by
        simp [mul_re, mul_comm]
      simp only [Complex.sq_norm, normSq_sub, h']
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ ‖a j i‖ ^ 2)]
    ring
  have hpos : 0 ≤ ∑ i, ∑ j, ‖a i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [Finset.sum_add_distrib, add_re]
  rw [hlevi, ← levi_eq_re_leviForm, hnorm, hsq]
  simp only [re_sum]
  linarith [hc z v]

/-- The basic estimate of Morrey, Kohn and Hörmander for test forms. -/
theorem basic_estimate {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ}
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {α : Fin n → Cn n → ℂ}
    (hα : ∀ j, ContDiff ℝ ∞ (α j)) (hαc : ∀ j, HasCompactSupport (α j)) :
    c * ∫ z, (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) ≤
      (∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z)) +
        (∫ z, (∑ i, ∑ j, ‖conjWirtingerDeriv (α j) z (EuclideanSpace.single i 1) -
          conjWirtingerDeriv (α i) z (EuclideanSpace.single j 1)‖ ^ 2) * Real.exp (-φ z)) / 2 := by
  set e : Fin n → Cn n := fun j ↦ EuclideanSpace.single j 1
  set a : Fin n → Fin n → Cn n → ℂ := fun i j z ↦ conjWirtingerDeriv (α j) z (e i)
  have hΦ : ContDiff ℝ ∞ fun x ↦ (φ x : ℂ) := ofRealCLM.contDiff.comp hφ
  have hE : Continuous fun z ↦ Real.exp (-φ z) := hφ.continuous.neg.rexp
  have hE' : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) := continuous_ofReal.comp hE
  have ha (i j : Fin n) : Continuous (a i j) :=
    (contDiff_conjWirtingerDeriv_apply (hα j) (e i)).continuous
  have hac (i j : Fin n) : HasCompactSupport (a i j) :=
    hasCompactSupport_conjWirtingerDeriv_apply (hαc j) (e i)
  have hL (j k : Fin n) : Continuous fun z ↦ leviForm φ z (e k) (e j) := by
    have h (z : Cn n) :
        leviForm φ z (e k) (e j) =
          conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun x ↦ (φ x : ℂ)) y (e j)) z (e k) :=
      (conjWirtingerDeriv_wirtingerDeriv_eq_leviForm
        (contDiff_infty.1 hφ 2).contDiffAt (e k) (e j)).symm
    simp only [h]
    exact (contDiff_conjWirtingerDeriv_apply
      (contDiff_wirtingerDeriv_apply hΦ (e j)) (e k)).continuous
  set δ : Fin n → Cn n → ℂ := fun j ↦ delta φ (e j) (α j)
  have hδ (j : Fin n) : Continuous (δ j) := (contDiff_delta hφ (hα j) (e j)).continuous
  have hδc (j : Fin n) : HasCompactSupport (δ j) := hasCompactSupport_delta φ (hαc j) (e j)
  have hiL (j k : Fin n) : Integrable fun z ↦ δ j z * conj (δ k z) * Real.exp (-φ z) :=
    (((hδ j).mul (continuous_conj.comp (hδ k))).mul hE').integrable_of_hasCompactSupport
      ((hδc j).mul_right.mul_right)
  set R : Cn n → ℂ := fun z ↦ ∑ j, ∑ k, (a k j z * conj (a j k z)
    + α j z * conj (α k z) * leviForm φ z (e k) (e j))
  have hiR (j k : Fin n) : Integrable fun z ↦ a k j z * conj (a j k z) * Real.exp (-φ z)
      + α j z * conj (α k z) * leviForm φ z (e k) (e j) * Real.exp (-φ z) :=
    ((((ha k j).mul (continuous_conj.comp (ha j k))).mul hE').integrable_of_hasCompactSupport
      (hac k j).mul_right.mul_right).add
    (((((hα j).continuous.mul (continuous_conj.comp (hα k).continuous)).mul (hL j k)).mul
      hE').integrable_of_hasCompactSupport (hαc j).mul_right.mul_right.mul_right)
  have hRsum (z : Cn n) : R z * Real.exp (-φ z) = ∑ j, ∑ k,
      (a k j z * conj (a j k z) * Real.exp (-φ z)
        + α j z * conj (α k z) * leviForm φ z (e k) (e j) * Real.exp (-φ z)) := by
    simp only [R, Finset.sum_mul, add_mul]
  have hR : Integrable fun z ↦ R z * Real.exp (-φ z) := by
    simp only [hRsum]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiR j k
  have hnorm (z : Cn n) : ((‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) =
      ∑ j, ∑ k, δ j z * conj (δ k z) * Real.exp (-φ z) := by
    rw [ofReal_mul, ofReal_pow, ← mul_conj', dbarAdj_eq, map_neg, map_sum, neg_mul_neg,
      Finset.sum_mul_sum]
    simp only [Finset.sum_mul, δ, e]
  have hmain : ∫ z, ((‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) =
      ∫ z, R z * Real.exp (-φ z) := by
    simp only [hnorm, hRsum]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiL j k,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hiR j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hiL j k, integral_finsetSum _ fun k _ ↦ hiR j k]
    exact Finset.sum_congr rfl fun k _ ↦ integral_delta_mul_conj_delta hφ (hα j) (hα k)
      (hαc j) (e j) (e k)
  rw [integral_complex_ofReal] at hmain
  have hre : ∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z) =
      ∫ z, (R z * Real.exp (-φ z)).re := by
    have h := congrArg Complex.re hmain
    have h' := integral_re hR
    simp only [RCLike.re_to_complex] at h'
    exact h.trans h'.symm
  have hsq {g : Cn n → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) :=
    integrable_norm_sq_mul_exp hφ.continuous hg hgc
  have hi₁ : Integrable fun z ↦ (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ ↦ hsq (hα j).continuous (hαc j)
  have hi₂ : Integrable fun z ↦
      (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hsq ((ha i j).sub (ha j i)) ((hac i j).sub (hac j i))
  have hmono : ∫ z, (c * ((∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z))
      - (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z) / 2) ≤
      ∫ z, (R z * Real.exp (-φ z)).re := by
    refine integral_mono ((hi₁.const_mul c).sub (hi₂.div_const 2)) hR.re fun z ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (le_re_sum hc z (fun i j ↦ a i j z) (fun j ↦ α j z)) (Real.exp_pos (-φ z)).le
    rw [re_mul_ofReal]
    refine le_trans (le_of_eq ?_) h
    ring
  rw [integral_sub (hi₁.const_mul c) (hi₂.div_const 2), integral_const_mul, integral_div,
    ← hre] at hmono
  change c * ∫ z, (∑ j, ‖α j z‖ ^ 2) * Real.exp (-φ z) ≤
    (∫ z, ‖dbarAdj φ α z‖ ^ 2 * Real.exp (-φ z)) +
      (∫ z, (∑ i, ∑ j, ‖a i j z - a j i z‖ ^ 2) * Real.exp (-φ z)) / 2
  linarith

end FH

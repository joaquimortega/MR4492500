/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander.Estimate
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The weak solution of `∂̄u = g`, by duality

See `blueprint/M05_Hormander.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- A linear functional bounded by `C ‖A d‖` is `d ↦ ⟨u, A d⟩` with `‖u‖ ≤ C`.
Copied from `BerndtssonOrtegaCerda/Dbar/Duality.lean` of the project MR1655834 (Apache 2.0). -/
theorem exists_inner_eq_of_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : Type*} [AddCommGroup D] [Module ℂ D] (A : D →ₗ[ℂ] H) (ℓ : D →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖ℓ d‖ ≤ C * ‖A d‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ d, ℓ d = inner ℂ u (A d) := by
  have hker : LinearMap.ker A ≤ LinearMap.ker ℓ := by
    intro d hd
    rw [LinearMap.mem_ker] at hd ⊢
    have := h d
    rw [hd, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let f₀ : LinearMap.range A →ₗ[ℂ] ℂ :=
    (LinearMap.ker A).liftQ ℓ hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ d, f₀ ⟨A d, LinearMap.mem_range_self A d⟩ = ℓ d := by
    intro d
    simp only [f₀, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hbound : ∀ v : LinearMap.range A, ‖f₀ v‖ ≤ C * ‖v‖ := by
    rintro ⟨_, d, rfl⟩
    rw [hf₀]
    exact h d
  let F : StrongDual ℂ (LinearMap.range A) := f₀.mkContinuous C hbound
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range A) F
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · intro d
    rw [InnerProductSpace.toDual_symm_apply]
    have := hg ⟨A d, LinearMap.mem_range_self A d⟩
    rw [this]
    simp only [F, LinearMap.mkContinuous_apply, hf₀]

/-- The squared norm in `L²(e^{-φ} dV)` as a weighted integral. -/
theorem norm_sq_toLp_wMeas {E : Type*} [NormedAddCommGroup E] {φ : Cn n → ℝ}
    (hφ : Continuous φ) {f : Cn n → E} (hf : MemLp f 2 (wMeas φ)) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 * Real.exp (-φ z) := by
  rw [MemLp.norm_toLp_sq, integral_wMeas hφ]
  simp only [smul_eq_mul, mul_comm]

/-- The inner product in `L²(e^{-φ} dV)` as a weighted integral. -/
theorem inner_toLp_wMeas {φ : Cn n → ℝ} (hφ : Continuous φ) {a b : Cn n → ℂ}
    (ha : MemLp a 2 (wMeas φ)) (hb : MemLp b 2 (wMeas φ)) :
    inner ℂ (ha.toLp a) (hb.toLp b) = ∫ z, b z * conj (a z) * Real.exp (-φ z) := by
  have h : ∫ z, b z * conj (a z) ∂wMeas φ = ∫ z, b z * conj (a z) * Real.exp (-φ z) := by
    rw [integral_wMeas hφ]
    simp only [Complex.real_smul, mul_comm]
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- A form with coefficients `f j`, as a function with values in `ℂⁿ`. -/
def formFun (f : Fin n → Cn n → ℂ) (z : Cn n) : Cn n := WithLp.toLp 2 fun j ↦ f j z

/-- A form with coefficients in `L²(e^{-φ} dV)` is in `L²(e^{-φ} dV; ℂⁿ)`. -/
theorem memLp_formFun {φ : Cn n → ℝ} {f : Fin n → Cn n → ℂ}
    (hf : ∀ j, MemLp (f j) 2 (wMeas φ)) : MemLp (formFun f) 2 (wMeas φ) :=
  MemLp.of_eval_piLp fun j ↦ hf j

/-- The inner product of two forms in `L²(e^{-φ} dV; ℂⁿ)` as a weighted integral. -/
theorem inner_formFun {φ : Cn n → ℝ} (hφ : Continuous φ) {f g : Fin n → Cn n → ℂ}
    (hf : MemLp (formFun f) 2 (wMeas φ)) (hg : MemLp (formFun g) 2 (wMeas φ)) :
    inner ℂ (hf.toLp _) (hg.toLp _) =
      ∫ z, (∑ j, g j z * conj (f j z)) * Real.exp (-φ z) := by
  have h : ∫ z, ∑ j, g j z * conj (f j z) ∂wMeas φ =
      ∫ z, (∑ j, g j z * conj (f j z)) * Real.exp (-φ z) := by
    rw [integral_wMeas hφ]
    simp only [Complex.real_smul, mul_comm]
  rw [L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2, PiLp.inner_apply]
  simp only [formFun, RCLike.inner_apply]

/-- The test form `h` with `⟨h, β⟩ = ∫ (βⱼ ∂̄ᵢχ - βᵢ ∂̄ⱼχ) dV`. -/
def curlTest (φ : Cn n → ℝ) (i j : Fin n) (χ : Cn n → ℂ) (l : Fin n) (z : Cn n) : ℂ :=
  Real.exp (φ z) * ((Pi.single j (conj (conjWirtingerDeriv χ z (cbasis i))) : Fin n → ℂ) l -
    (Pi.single i (conj (conjWirtingerDeriv χ z (cbasis j))) : Fin n → ℂ) l)

/-- The coefficients of `curlTest` belong to `L²(e^{-φ} dV)`. -/
theorem memLp_curlTest {φ : Cn n → ℝ} (hφ : Continuous φ) (i j : Fin n) {χ : Cn n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (l : Fin n) :
    MemLp (curlTest φ i j χ l) 2 (wMeas φ) := by
  have := isLocallyFiniteMeasure_wMeas hφ
  have hc : ∀ i : Fin n, Continuous fun z ↦ conj (conjWirtingerDeriv χ z (cbasis i)) := fun i ↦
    continuous_conj.comp ((contDiff_infty.1 hχ 1).continuous_conjWirtingerDeriv_apply _)
  have h0 : ∀ z ∉ tsupport χ, ∀ i : Fin n, conj (conjWirtingerDeriv χ z (cbasis i)) = 0 :=
    fun z hz i ↦ by simp [conjWirtingerDeriv_of_notMem_tsupport hz]
  have hs : ∀ (a b : Fin n), Continuous fun z ↦
      (Pi.single a (conj (conjWirtingerDeriv χ z (cbasis b))) : Fin n → ℂ) l := fun a b ↦
    (continuous_apply l).comp ((continuous_single a).comp (hc b))
  refine Continuous.memLp_of_hasCompactSupport ?_
    (HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun z hz ↦ ?_)
  · exact (continuous_ofReal.comp hφ.rexp).mul ((hs j i).sub (hs i j))
  · by_contra h
    exact hz (by simp [curlTest, h0 z h])

/-- Pairing with `curlTest` gives the weak form of `∂̄ᵢfⱼ - ∂̄ⱼfᵢ`. -/
theorem inner_curlTest {φ : Cn n → ℝ} (hφ : Continuous φ) (i j : Fin n) {χ : Cn n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {f : Fin n → Cn n → ℂ}
    (hf : MemLp (formFun f) 2 (wMeas φ)) :
    inner ℂ ((memLp_formFun (memLp_curlTest hφ i j hχ hχc)).toLp _) (hf.toLp _) =
      ∫ z, (f j z * conjWirtingerDeriv χ z (cbasis i) -
        f i z * conjWirtingerDeriv χ z (cbasis j)) := by
  rw [inner_formFun hφ]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h1 := ofReal_exp_mul_exp_neg (φ z)
  have h2 : ∑ l, f l z * conj (curlTest φ i j χ l z) = Real.exp (φ z) *
      (f j z * conjWirtingerDeriv χ z (cbasis i) -
        f i z * conjWirtingerDeriv χ z (cbasis j)) := by
    simp only [curlTest, map_mul, conj_ofReal, map_sub, Pi.single_apply, apply_ite conj,
      map_zero, conj_conj, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  dsimp only
  rw [h2]
  linear_combination (f j z * conjWirtingerDeriv χ z (cbasis i) -
    f i z * conjWirtingerDeriv χ z (cbasis j)) * h1

/-- The closed subspace of the weakly closed forms. -/
def closedForms (φ : Cn n → ℝ) : Submodule ℂ (Lp (Cn n) 2 (wMeas φ)) :=
  (Submodule.span ℂ {h | ∃ (i j : Fin n) (χ : Cn n → ℂ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    h =ᵐ[wMeas φ] formFun (curlTest φ i j χ)})ᗮ

/-- The closed forms are an orthogonal complement, hence admit an orthogonal projection. -/
instance (φ : Cn n → ℝ) : (closedForms φ).HasOrthogonalProjection := by
  unfold closedForms
  infer_instance

/-- A form is in `closedForms` exactly when it is `∂̄`-closed in the sense of distributions. -/
theorem mem_closedForms_iff {φ : Cn n → ℝ} (hφ : Continuous φ) {f : Fin n → Cn n → ℂ}
    (hf : MemLp (formFun f) 2 (wMeas φ)) :
    hf.toLp _ ∈ closedForms φ ↔ ∀ i j, ∀ χ : Cn n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (f j z * conjWirtingerDeriv χ z (cbasis i) -
        f i z * conjWirtingerDeriv χ z (cbasis j)) = 0 := by
  rw [closedForms, Submodule.mem_orthogonal]
  constructor
  · intro h i j χ hχ hχc
    rw [← inner_curlTest hφ i j hχ hχc hf]
    exact h _ (Submodule.subset_span ⟨i, j, χ, hχ, hχc, MemLp.coeFn_toLp _⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, j, χ, hχ, hχc, hae⟩ := hu
      have he : u = (memLp_formFun (memLp_curlTest hφ i j hχ hχc)).toLp _ :=
        Lp.ext (hae.trans (MemLp.coeFn_toLp _).symm)
      rw [he, inner_curlTest hφ i j hχ hχc hf]
      exact h i j χ hχ hχc
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- A smooth closed form is weakly closed. -/
theorem integral_curl_of_isClosedForm {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (i j : Fin n) {χ : Cn n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ z, (g z (cbasis j) * conjWirtingerDeriv χ z (cbasis i) -
      g z (cbasis i) * conjWirtingerDeriv χ z (cbasis j)) = 0 := by
  have hint : ∀ a b : Fin n,
      Integrable fun z ↦ g z (cbasis a) * conjWirtingerDeriv χ z (cbasis b) := fun a b ↦
    ((hg.contDiff_apply _).continuous.mul
      ((contDiff_infty.1 hχ 1).continuous_conjWirtingerDeriv_apply _))
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_conjWirtingerDeriv_apply hχc _).mul_left
  have h1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hg1 : ∀ w : Cn n, ContDiff ℝ 1 fun z ↦ g z w := fun w ↦
    contDiff_infty.1 (hg.contDiff_apply w) 1
  rw [integral_sub (hint j i) (hint i j), integral_mul_conjWirtingerDeriv (hg1 _) h1 hχc,
    integral_mul_conjWirtingerDeriv (hg1 _) h1 hχc]
  simp only [hg.closed _ (cbasis i) (cbasis j), sub_self]

/-- The estimate for the projection of a test form on the weakly closed forms. -/
theorem norm_sq_starProjection_le {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ}
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {α : Fin n → Cn n → ℂ}
    (hα : ∀ j, ContDiff ℝ ∞ (α j)) (hαc : ∀ j, HasCompactSupport (α j))
    (ha : MemLp (formFun α) 2 (wMeas φ)) (hb : MemLp (dbarAdj φ α) 2 (wMeas φ)) :
    c * ‖(closedForms φ).starProjection (ha.toLp _)‖ ^ 2 ≤ ‖hb.toLp _‖ ^ 2 := by
  have hφ' := hφ.continuous
  have := isLocallyFiniteMeasure_wMeas hφ'
  set P := (closedForms φ).starProjection (ha.toLp _) with hP
  set β : Fin n → Cn n → ℂ := fun j z ↦ P z j
  have hβ : ∀ j, MemLp (β j) 2 (wMeas φ) := fun j ↦ MemLp.eval_piLp (Lp.memLp P) j
  have hβF : MemLp (formFun β) 2 (wMeas φ) := memLp_formFun hβ
  have hPβ : hβF.toLp _ = P := Lp.ext hβF.coeFn_toLp
  have hmem : hβF.toLp _ ∈ closedForms φ := by
    rw [hPβ]; exact Submodule.starProjection_apply_mem _ _
  have hδ : ∀ w : Cn n → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∫ z, (∑ j, conjWirtingerDeriv w z (cbasis j) * conj (β j z)) * Real.exp (-φ z) =
        ∫ z, w z * conj (dbarAdj φ α z) * Real.exp (-φ z) := by
    intro w hw hwc
    have hdw : ∀ j : Fin n,
        MemLp (fun z ↦ conjWirtingerDeriv w z (cbasis j)) 2 (wMeas φ) := fun j ↦
      ((contDiff_infty.1 hw 1).continuous_conjWirtingerDeriv_apply _).memLp_of_hasCompactSupport
        (hasCompactSupport_conjWirtingerDeriv_apply hwc _)
    have hD := memLp_formFun hdw
    have hDm : hD.toLp _ ∈ closedForms φ := (mem_closedForms_iff hφ' hD).2
      fun i j χ hχ hχc ↦ integral_curl_of_isClosedForm (isClosedForm_dbar hw) i j hχ hχc
    have h0 := Submodule.inner_left_of_mem_orthogonal hDm
      (Submodule.sub_starProjection_mem_orthogonal (K := closedForms φ) (ha.toLp _))
    rw [inner_sub_left, sub_eq_zero, ← hP, ← hPβ, inner_formFun hφ', inner_formFun hφ'] at h0
    rw [← h0, integral_dbarAdj hφ hα hαc hw]
  have h := weak_estimate hφ hφc hβ hb (fun i j ↦ (mem_closedForms_iff hφ' hβF).1 hmem i j) hδ
  rw [← hPβ, norm_sq_toLp_wMeas hφ', norm_sq_toLp_wMeas hφ']
  simpa only [formFun, EuclideanSpace.norm_sq_eq] using h

/-- The test forms. -/
def testForms (n : ℕ) : Submodule ℂ (Fin n → Cn n → ℂ) where
  carrier := {α | (∀ j, ContDiff ℝ ∞ (α j)) ∧ ∀ j, HasCompactSupport (α j)}
  add_mem' h h' := ⟨fun j ↦ (h.1 j).add (h'.1 j), fun j ↦ (h.2 j).add (h'.2 j)⟩
  zero_mem' := ⟨fun _ ↦ contDiff_const, fun _ ↦ HasCompactSupport.zero⟩
  smul_mem' a _ h := ⟨fun j ↦ (h.1 j).const_smul a, fun j ↦
    (h.2 j).comp_left (g := fun x : ℂ ↦ a • x) (smul_zero a)⟩

/-- `dbarAdj` is additive on test forms. -/
theorem dbarAdj_add {φ : Cn n → ℝ} {α α' : Fin n → Cn n → ℂ} (hα : α ∈ testForms n)
    (hα' : α' ∈ testForms n) (z : Cn n) :
    dbarAdj φ (α + α') z = dbarAdj φ α z + dbarAdj φ α' z := by
  have h : ∀ j, wirtingerDeriv (α j + α' j) z (cbasis j) =
      wirtingerDeriv (α j) z (cbasis j) + wirtingerDeriv (α' j) z (cbasis j) := by
    intro j
    rw [wirtingerDeriv_add ((hα.1 j).differentiable (by simp) z)
      ((hα'.1 j).differentiable (by simp) z)]
    rfl
  simp only [dbarAdj, h, Pi.add_apply, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `dbarAdj` commutes with complex scalars on test forms. -/
theorem dbarAdj_smul {φ : Cn n → ℝ} {α : Fin n → Cn n → ℂ} (hα : α ∈ testForms n) (a : ℂ)
    (z : Cn n) : dbarAdj φ (a • α) z = a * dbarAdj φ α z := by
  have h : ∀ j, wirtingerDeriv (a • α j) z (cbasis j) =
      a * wirtingerDeriv (α j) z (cbasis j) := by
    intro j
    have h1 := (((hα.1 j).differentiable (by simp) z).hasFDerivAt).const_smul a
    rw [wirtingerDeriv_apply, wirtingerDeriv_apply, h1.fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  simp only [dbarAdj, h, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The adjoint of a test form is in `L²(e^{-φ} dV)`. -/
theorem memLp_dbarAdj {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {α : Fin n → Cn n → ℂ}
    (hα : α ∈ testForms n) : MemLp (dbarAdj φ α) 2 (wMeas φ) := by
  have := isLocallyFiniteMeasure_wMeas hφ.continuous
  have hd : ∀ j, Continuous fun z ↦ wirtingerDeriv (α j) z (cbasis j) := fun j ↦
    (contDiff_infty.1 (hα.1 j) 1).continuous_wirtingerDeriv_apply _
  have hc : Continuous (dbarAdj φ α) :=
    (continuous_finsetSum _ fun j _ ↦ (hd j).sub
      ((continuous_wirtingerDeriv_ofReal hφ _).mul (hα.1 j).continuous)).neg
  refine hc.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun j ↦ (hα.2 j).isCompact) fun z hz ↦ ?_)
  by_contra h
  rw [mem_iUnion, not_exists] at h
  refine hz ?_
  simp [dbarAdj, wirtingerDeriv_apply, fderiv_of_notMem_tsupport ℝ (h _),
    image_eq_zero_of_notMem_tsupport (h _)]

/-- There is `v` with `‖v‖² ≤ c⁻¹‖g‖²` and `⟨v, δα⟩ = ⟨g, α⟩` for all test forms `α`. -/
theorem exists_weak_solution {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ v : Cn n → ℂ, MemLp v 2 (wMeas φ) ∧
      ∫ z, ‖v z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) ∧
      ∀ α : Fin n → Cn n → ℂ, (∀ j, ContDiff ℝ ∞ (α j)) → (∀ j, HasCompactSupport (α j)) →
        ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
          ∫ z, (∑ j, g z (cbasis j) * conj (α j z)) * Real.exp (-φ z) := by
  have hφ' := hφ.continuous
  have := isLocallyFiniteMeasure_wMeas hφ'
  have hgv : ∀ w : Cn n, Continuous fun z ↦ g z w := fun w ↦ (hg.contDiff_apply w).continuous
  have hsum : ∀ z, ∑ j, ‖g z (cbasis j)‖ ^ 2 = ‖g z‖ ^ 2 := fun z ↦ (norm_sq_antilinear _).symm
  have hgj : ∀ j : Fin n, MemLp (fun z ↦ g z (cbasis j)) 2 (wMeas φ) := by
    intro j
    rw [memLp_two_wMeas_iff hφ' (hgv _).aestronglyMeasurable]
    refine hint.mono' (Continuous.aestronglyMeasurable
      (((hgv _).norm.pow 2).mul hφ'.neg.rexp)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← hsum z]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j ↦ ‖g z (cbasis j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)) (Real.exp_pos _).le
  set G := (memLp_formFun hgj).toLp _ with hG
  have hGN : G ∈ closedForms φ := (mem_closedForms_iff hφ' _).2
    fun i j χ hχ hχc ↦ integral_curl_of_isClosedForm hg i j hχ hχc
  have ha : ∀ α ∈ testForms n, MemLp (formFun α) 2 (wMeas φ) := fun α hα ↦
    memLp_formFun fun j ↦ (hα.1 j).continuous.memLp_of_hasCompactSupport (hα.2 j)
  set A : testForms n →ₗ[ℂ] Lp ℂ 2 (wMeas φ) :=
    { toFun := fun α ↦ (memLp_dbarAdj hφ α.property).toLp _
      map_add' := fun α α' ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ dbarAdj_add α.property α'.property z)
      map_smul' := fun a α ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ dbarAdj_smul α.property a z) }
  set ℓ : testForms n →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦ inner ℂ G ((ha α α.property).toLp _)
      map_add' := fun α α' ↦ by
        rw [← inner_add_right, ← MemLp.toLp_add]
        rfl
      map_smul' := fun a α ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← inner_smul_right, ← MemLp.toLp_const_smul]
        rfl }
  have hbound : ∀ α : testForms n, ‖ℓ α‖ ≤ ‖G‖ / Real.sqrt c * ‖A α‖ := by
    intro α
    set a := (ha α α.property).toLp _
    set P := (closedForms φ).starProjection a
    have h0 : inner ℂ G (a - P) = 0 := Submodule.inner_right_of_mem_orthogonal hGN
      (Submodule.sub_starProjection_mem_orthogonal _)
    rw [inner_sub_right, sub_eq_zero] at h0
    have h1 : c * ‖P‖ ^ 2 ≤ ‖A α‖ ^ 2 :=
      norm_sq_starProjection_le hφ hφc α.property.1 α.property.2 (ha α α.property)
        (memLp_dbarAdj hφ α.property)
    have h2 : Real.sqrt c * ‖P‖ ≤ ‖A α‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rwa [mul_pow, Real.sq_sqrt hc.le]
    change ‖inner ℂ G a‖ ≤ _
    rw [h0, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc)]
    refine (mul_le_mul_of_nonneg_right (norm_inner_le_norm G P) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm ‖P‖]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  obtain ⟨v, hv, hvA⟩ := exists_inner_eq_of_bound A ℓ
    (div_nonneg (norm_nonneg G) (Real.sqrt_nonneg c)) hbound
  have hvL : MemLp v 2 (wMeas φ) := Lp.memLp v
  have hvv : hvL.toLp _ = v := Lp.toLp_coeFn v hvL
  refine ⟨v, hvL, ?_, fun α hα hαc ↦ ?_⟩
  · rw [← norm_sq_toLp_wMeas hφ' hvL, hvv]
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hc.le, div_eq_inv_mul, hG, norm_sq_toLp_wMeas hφ']
    simp only [formFun, EuclideanSpace.norm_sq_eq, hsum]
  · have hα' : α ∈ testForms n := ⟨hα, hαc⟩
    have h : inner ℂ G ((ha α hα').toLp _) = inner ℂ v ((memLp_dbarAdj hφ hα').toLp _) :=
      hvA ⟨α, hα'⟩
    have h' := congrArg conj h
    rw [inner_conj_symm, inner_conj_symm] at h'
    conv_rhs at h' => rw [← hvv]
    rw [hG, inner_formFun hφ', inner_toLp_wMeas hφ'] at h'
    exact h'.symm

end FH

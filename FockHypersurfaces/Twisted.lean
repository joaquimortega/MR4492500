/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Hormander
import FockHypersurfaces.Hormander.Weighted

/-!
# Exponentially localised estimates for the canonical solution of `∂̄u = g`

See `blueprint/M06_Twisted.md`. This replaces the theorem of Berndtsson quoted in Section 5 of the
paper, and it covers all exponents `p`.

## Implementation notes

The space of the classes `h e^{-φ/2}`, `h` entire, is realised inside unweighted `L²` as the
orthogonal complement of the functions `conj (∂̄χ / e^{-φ/2})`, `χ` a test function, so it is closed
by construction and Weyl's lemma identifies its elements. The constants are
`κ = min c (√c / 2)` and `C = 16 / (3 c)`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The closed subspace of `L²` formed by the classes of the functions `h e^{-φ/2}`, `h` entire. -/
private theorem exists_entire_subspace {φ : Cn n → ℝ} (hφ : Continuous φ) :
    ∃ K : Submodule ℂ (Lp ℂ 2 (volume : Measure (Cn n))), K.HasOrthogonalProjection ∧
      (∀ p ∈ K, ∃ H : Cn n → ℂ, Differentiable ℂ H ∧
        p =ᵐ[volume] fun z ↦ H z * (Real.exp (-φ z / 2) : ℂ)) ∧
      ∀ h : Cn n → ℂ, Differentiable ℂ h →
        ∀ f : Lp ℂ 2 (volume : Measure (Cn n)),
          f =ᵐ[volume] (fun z ↦ h z * (Real.exp (-φ z / 2) : ℂ)) → f ∈ K := by
  set w : Cn n → ℝ := fun z ↦ Real.exp (-φ z / 2)
  have hwc : Continuous w := (hφ.neg.div_const 2).rexp
  have hw0 (z : Cn n) : (w z : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_ne_zero _)
  -- the closed subspace of the classes `f` with `f e^{φ/2}` weakly holomorphic
  let S : Set (Lp ℂ 2 (volume : Measure (Cn n))) :=
    {s | ∃ χ : Cn n → ℂ, ∃ v : Cn n, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      s =ᵐ[volume] fun z ↦ conj (conjWirtingerDeriv χ z v / w z)}
  let K := (Submodule.span ℂ S)ᗮ
  refine ⟨K, inferInstance, fun p hpK ↦ ?_, fun h hh f hf ↦ ?_⟩
  · set q : Cn n → ℂ := fun z ↦ p z / w z with hq
    have hqloc : LocallyIntegrable q := by
      have h1 : LocallyIntegrable (p : Cn n → ℂ) := (Lp.memLp p).locallyIntegrable one_le_two
      have h2 : Continuous fun z ↦ (w z : ℂ)⁻¹ := (continuous_ofReal.comp hwc).inv₀ hw0
      have h3 := h1.locallyIntegrableOn univ
      exact locallyIntegrableOn_univ.1
        (h3.mul_continuousOn h2.continuousOn isOpen_univ.isLocallyClosed)
    have htest (χ : Cn n → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (v : Cn n) :
        MemLp (fun z ↦ conj (conjWirtingerDeriv χ z v / w z)) 2 volume := by
      have h1 := (contDiff_infty.1 hχ 1).continuous_conjWirtingerDeriv_apply v
      have h2 := hasCompactSupport_conjWirtingerDeriv_apply hχc v
      refine Continuous.memLp_of_hasCompactSupport
        (continuous_conj.comp (h1.div (continuous_ofReal.comp hwc) hw0)) ?_
      exact (h2.mul_right (f' := fun z ↦ (w z : ℂ)⁻¹)).comp_left (g := conj) (map_zero _)
    have hweak : ∀ χ : Cn n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
        ∫ z, q z * conjWirtingerDeriv χ z v = 0 := by
      intro χ hχ hχc v
      have hm := htest χ hχ hχc v
      have hs : hm.toLp _ ∈ Submodule.span ℂ S :=
        Submodule.subset_span ⟨χ, v, hχ, hχc, hm.coeFn_toLp⟩
      have h0 := (Submodule.mem_orthogonal _ _).1 hpK _ hs
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae (hm.coeFn_toLp.mono fun z hz ↦ ?_)
      simp only [hq, hz, RCLike.inner_apply, conj_conj]
      ring
    obtain ⟨H, hH, hqH⟩ := exists_differentiable_ae_eq hqloc hweak
    refine ⟨H, hH, hqH.mono fun z hz ↦ ?_⟩
    change p z = H z * w z
    rw [← hz, hq, div_mul_cancel₀ _ (hw0 z)]
  · refine (Submodule.mem_orthogonal _ _).2 fun s hs ↦ ?_
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨χ, v, hχ, hχc, hs⟩ := hs
      have hhs : ContDiff ℝ ∞ h :=
        (hh.contDiff_of_finiteDimensional (n := (⊤ : ℕ∞))).restrict_scalars ℝ
      have h1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
      have h0 := integral_mul_conjWirtingerDeriv (hhs.of_le h1) (hχ.of_le h1) hχc v
      have h2 (z : Cn n) : conjWirtingerDeriv h z v = 0 := by
        rw [(differentiableAt_iff_conjWirtingerDeriv_eq_zero
          ((hhs.differentiable (by simp)) z)).1 (hh z)]
        rfl
      simp only [h2, zero_mul, integral_zero, neg_zero] at h0
      rw [L2.inner_def, ← h0]
      refine integral_congr_ae ?_
      filter_upwards [hs, hf] with z h3 h4
      rw [h3, h4, RCLike.inner_apply, conj_conj,
        show (Real.exp (-φ z / 2) : ℂ) = w z from rfl, mul_assoc, mul_div_cancel₀ _ (hw0 z)]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [inner_smul_left, hb, mul_zero]

/-- The solution of `∂̄u = g` which is orthogonal in `L²(e^{-φ})` to the entire functions. -/
private theorem exists_canonical_solution {c : ℝ} (hc : 0 < c) {φ : Cn n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v)
    {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∀ h : Cn n → ℂ, Differentiable ℂ h → Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) →
        ∫ z, u z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0 := by
  obtain ⟨u₁, hu₁, hdu₁, hi₁, -⟩ := hormander hφ hc hφc hg hint
  set w : Cn n → ℝ := fun z ↦ Real.exp (-φ z / 2) with hw
  have hw2 (z : Cn n) : w z ^ 2 = Real.exp (-φ z) := by
    rw [hw, sq, ← Real.exp_add]; ring_nf
  obtain ⟨K, hKi, hKe, hKm⟩ := exists_entire_subspace hφ.continuous
  have hf₁ := memLp_two_mul_exp_neg_half hφ.continuous hu₁.continuous.aestronglyMeasurable hi₁
  set f₁ := hf₁.toLp _ with hf₁def
  set p := K.starProjection f₁
  obtain ⟨H, hH, hpH⟩ := hKe p (K.starProjection_apply_mem f₁)
  have hHs : ContDiff ℝ ∞ H := (hH.contDiff_of_finiteDimensional (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  set u : Cn n → ℂ := fun z ↦ u₁ z - H z with hu
  have hus : ContDiff ℝ ∞ u := hu₁.sub hHs
  have hdu (z : Cn n) : conjWirtingerDeriv u z = g z := by
    rw [hu, conjWirtingerDeriv_fun_sub (hu₁.differentiable (by simp) z)
      (hHs.differentiable (by simp) z), (hH z).conjWirtingerDeriv_eq_zero, sub_zero, hdu₁]
  have hae : (f₁ - p : Lp ℂ 2 (volume : Measure (Cn n))) =ᵐ[volume] fun z ↦ u z * w z := by
    filter_upwards [Lp.coeFn_sub f₁ p, hf₁.coeFn_toLp, hpH] with z h1 h2 h4
    rw [h1, Pi.sub_apply, hf₁def, h2, h4, hu]
    ring
  have hui : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z) := by
    have h := (Lp.memLp (f₁ - p)).ae_eq hae
    refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).congr
      (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hw2]
  refine ⟨u, hus, hdu, hui, fun h hh hhi ↦ ?_⟩
  have hm := memLp_two_mul_exp_neg_half hφ.continuous hh.continuous.aestronglyMeasurable hhi
  have hhK : hm.toLp _ ∈ K := hKm h hh _ hm.coeFn_toLp
  have h0 : inner ℂ (hm.toLp _) (f₁ - p) = (0 : ℂ) :=
    K.sub_starProjection_mem_orthogonal f₁ _ hhK
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hae, hm.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, map_mul, conj_ofReal, ← hw2, ofReal_pow,
    show (Real.exp (-φ z / 2) : ℂ) = w z from rfl]
  ring

/-- The weight `√(1 + ‖z - z₀‖²)`: smoothness, upper bound of its Levi form and of its `∂̄`. -/
private theorem sqrt_weight (z₀ : Cn n) :
    ContDiff ℝ ∞ (fun z ↦ √(1 + ‖z - z₀‖ ^ 2)) ∧
      (∀ z v, levi (fun z ↦ √(1 + ‖z - z₀‖ ^ 2)) z v ≤ ‖v‖ ^ 2 / 2) ∧
      ∀ z v, ‖conjWirtingerDeriv (fun z ↦ (√(1 + ‖z - z₀‖ ^ 2) : ℂ)) z v‖ ≤ ‖v‖ / 2 := by
  set s : Cn n → ℝ := fun z ↦ 1 + ‖z - z₀‖ ^ 2 with hs
  set q : Cn n → ℝ := fun z ↦ √(s z)
  have hsc : ContDiff ℝ ∞ s := contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hs1 (z : Cn n) : 1 ≤ s z := le_add_of_nonneg_right (sq_nonneg _)
  have hq1 (z : Cn n) : 1 ≤ q z := Real.one_le_sqrt.2 (hs1 z)
  have hq0 (z : Cn n) : 0 < q z := one_pos.trans_le (hq1 z)
  have hqc : ContDiff ℝ ∞ q := hsc.sqrt fun z ↦ (one_pos.trans_le (hs1 z)).ne'
  have hqd (z : Cn n) : HasFDerivAt q (fderiv ℝ q z) z :=
    (hqc.differentiable (by simp) z).hasFDerivAt
  have hs' (z v : Cn n) : fderiv ℝ s z v = 2 * inner ℝ (z - z₀) v := by
    have h : HasFDerivAt s (2 • (innerSL ℝ (z - z₀)).comp (.id ℝ (Cn n))) z :=
      (((hasFDerivAt_id z).sub_const z₀).norm_sq).const_add 1
    rw [h.fderiv]
    simp [inner_sub_left, two_mul]
  have hqq : (fun z ↦ q z * q z) = s :=
    funext fun z ↦ Real.mul_self_sqrt (zero_le_one.trans (hs1 z))
  -- first derivative: `2 q Dq = Ds`
  have hD1 : (fun z ↦ (2 * q z) • fderiv ℝ q z) = fderiv ℝ s := by
    funext z
    have h := ((hqd z).mul (hqd z)).fderiv
    rw [show q * q = s from hqq] at h
    rw [h, two_mul, add_smul]
  have hD1' (z v : Cn n) : fderiv ℝ q z v = inner ℝ (z - z₀) v / q z := by
    have h := DFunLike.congr_fun (congrFun hD1 z) v
    rw [smul_apply, hs', smul_eq_mul] at h
    rw [eq_div_iff (hq0 z).ne']
    linear_combination h / 2
  have hD2 (z v : Cn n) : 2 * q z * fderiv ℝ (fderiv ℝ q) z v v ≤
      fderiv ℝ (fderiv ℝ s) z v v := by
    have hdq : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) z) z :=
      (((hqc.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z).hasFDerivAt
    have h := ((hqd z).const_mul 2).smul hdq
    rw [show ((fun y ↦ 2 * q y) • fderiv ℝ q) = fderiv ℝ s from hD1] at h
    rw [h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    nlinarith [sq_nonneg (fderiv ℝ q z v)]
  refine ⟨hqc, fun z v ↦ ?_, fun z v ↦ ?_⟩
  · have hl : levi s z v = ‖v‖ ^ 2 := by
      have h2 : ContDiffAt ℝ 2 (fun x : Cn n ↦ ‖x - z₀‖ ^ 2) z :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
      rw [hs, levi_add contDiffAt_const h2, levi_norm_sub_sq]
      simp [levi]
    have h : 2 * q z * levi q z v ≤ levi s z v := by
      have h1 := hD2 z v
      have h2 := hD2 z (I • v)
      unfold levi
      linarith
    change levi q z v ≤ _
    nlinarith [hq1 z, sq_nonneg ‖v‖]
  · have h : HasFDerivAt (fun z ↦ (q z : ℂ)) (ofRealCLM.comp (fderiv ℝ q z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hqd z)
    have hR (a b : Cn n) : inner ℝ a b = (inner ℂ a b).re := by
      simp [PiLp.inner_apply, Complex.inner]
    have hI : inner ℝ (z - z₀) (I • v) = -(inner ℂ (z - z₀) v).im := by
      rw [hR, inner_smul_right]
      simp
    have heq : conjWirtingerDeriv (fun z ↦ (q z : ℂ)) z v =
        conj (inner ℂ (z - z₀) v) / (2 * q z) := by
      rw [conjWirtingerDeriv_apply, h.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, hD1', hI, hR, smul_eq_mul]
      have := ofReal_ne_zero.2 (hq0 z).ne'
      have h1 : (inner ℂ v (z - z₀)).re = (inner ℂ (z - z₀) v).re := inner_re_symm (𝕜 := ℂ) _ _
      have h2 : (inner ℂ v (z - z₀)).im = -(inner ℂ (z - z₀) v).im := inner_im_symm (𝕜 := ℂ) _ _
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, normSq, h1, h2] <;> field_simp
    have hzq : ‖z - z₀‖ ≤ q z := by
      refine Real.le_sqrt_of_sq_le ?_
      simp [hs]
    change ‖conjWirtingerDeriv (fun z ↦ (q z : ℂ)) z v‖ ≤ _
    rw [heq, norm_div, RCLike.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hq0 z).le, RCLike.norm_ofNat, div_le_iff₀ (by have := hq0 z; positivity)]
    calc ‖inner ℂ (z - z₀) v‖ ≤ ‖z - z₀‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ q z * ‖v‖ := by gcongr
      _ = ‖v‖ / 2 * (2 * q z) := by ring

/-- The pointwise bound of `∂̄(u e^{-κq})`. -/
private theorem norm_dbar_mul_exp_le {κ : ℝ} (hκ : 0 < κ) {u : Cn n → ℂ} {q : Cn n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hqc : ContDiff ℝ ∞ q)
    (hqd : ∀ z v, ‖conjWirtingerDeriv (fun z ↦ (q z : ℂ)) z v‖ ≤ ‖v‖ / 2) (z : Cn n) :
    ‖conjWirtingerDeriv (fun z ↦ u z * (Real.exp (-κ * q z) : ℂ)) z‖ ≤
      Real.exp (-κ * q z) * (‖conjWirtingerDeriv u z‖ + κ / 2 * ‖u z‖) := by
  set e : Cn n → ℝ := fun z ↦ Real.exp (-κ * q z)
  set U : Cn n → ℂ := fun z ↦ u z * e z
  have he0 (z : Cn n) : 0 < e z := Real.exp_pos _
  change ‖conjWirtingerDeriv U z‖ ≤ e z * (‖conjWirtingerDeriv u z‖ + κ / 2 * ‖u z‖)
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := he0 z; positivity) fun v ↦ ?_
  have hqz := (hqc.differentiable (by simp) z).hasFDerivAt
  have hQ : HasFDerivAt (fun z ↦ (q z : ℂ)) (ofRealCLM.comp (fderiv ℝ q z)) z :=
    ofRealCLM.hasFDerivAt.comp z hqz
  have hE : HasFDerivAt (fun z ↦ (e z : ℂ))
      (ofRealCLM.comp (e z • (-κ) • fderiv ℝ q z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hqz.const_mul (-κ)).exp
  have hmul : HasFDerivAt U _ z := (hu.differentiable (by simp) z).hasFDerivAt.mul hE
  have heq : conjWirtingerDeriv U z v =
      e z * (conjWirtingerDeriv u z v - κ * u z * conjWirtingerDeriv (fun z ↦ (q z : ℂ)) z v) := by
    rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply,
      hmul.fderiv, hQ.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
      smul_eq_mul]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 z).le, mul_assoc (e z)]
  refine mul_le_mul_of_nonneg_left ?_ (he0 z).le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  have h1 : ‖conjWirtingerDeriv u z v‖ ≤ ‖conjWirtingerDeriv u z‖ * ‖v‖ :=
    (conjWirtingerDeriv u z).le_opNorm v
  have h2 : κ * ‖u z‖ * ‖conjWirtingerDeriv (fun z ↦ (q z : ℂ)) z v‖ ≤
      κ * ‖u z‖ * (‖v‖ / 2) := mul_le_mul_of_nonneg_left (hqd z v) (by positivity)
  linarith

/-- If `U - V` is orthogonal to `U` in `L²(e^{-ψ})`, then `‖U‖ ≤ ‖V‖`. -/
private theorem integral_sq_le_of_orthogonal {ψ : Cn n → ℝ} {U V h : Cn n → ℂ}
    (hψ : Continuous ψ) (hUc : Continuous U) (hhc : Continuous h) (hV : ∀ z, V z = U z - h z)
    (hUi : Integrable fun z ↦ ‖U z‖ ^ 2 * Real.exp (-ψ z))
    (hVi : Integrable fun z ↦ ‖V z‖ ^ 2 * Real.exp (-ψ z))
    (hhi : Integrable fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z))
    (h0 : ∫ z, U z * conj (h z) * (Real.exp (-ψ z) : ℂ) = 0) :
    ∫ z, ‖U z‖ ^ 2 * Real.exp (-ψ z) ≤ ∫ z, ‖V z‖ ^ 2 * Real.exp (-ψ z) := by
  have hci : Integrable fun z ↦ U z * conj (h z) * (Real.exp (-ψ z) : ℂ) := by
    refine (hUi.add hhi).mono' ((hUc.mul (continuous_conj.comp hhc)).mul
      (continuous_ofReal.comp hψ.neg.rexp)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply, ← add_mul]
    gcongr
    nlinarith [sq_nonneg (‖U z‖ - ‖h z‖), norm_nonneg (U z), norm_nonneg (h z)]
  have hre : ∫ z, (U z * conj (h z) * (Real.exp (-ψ z) : ℂ)).re = 0 := by
    have h := integral_re hci
    simp only [RCLike.re_to_complex] at h
    rw [h, h0, zero_re]
  have hcr : Integrable fun z ↦ (U z * conj (h z) * (Real.exp (-ψ z) : ℂ)).re := hci.re
  have hpt (z : Cn n) : ‖U z‖ ^ 2 * Real.exp (-ψ z)
      - 2 * (U z * conj (h z) * (Real.exp (-ψ z) : ℂ)).re ≤ ‖V z‖ ^ 2 * Real.exp (-ψ z) := by
    rw [re_mul_ofReal, hV z, Complex.sq_norm, Complex.sq_norm, normSq_sub]
    nlinarith [mul_nonneg (normSq_nonneg (h z)) (Real.exp_pos (-ψ z)).le]
  have h := integral_mono (hUi.sub (hcr.const_mul 2)) hVi hpt
  simp only [Pi.sub_apply] at h
  rw [integral_sub hUi (hcr.const_mul 2), integral_const_mul, hre] at h
  linarith

/-- The Levi form of `φ - κq` is still bounded from below. -/
private theorem le_levi_sub_weight {c κ : ℝ} (hκ : 0 < κ) (hκc : κ ≤ c) {φ q : Cn n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) (hqc : ContDiff ℝ ∞ q)
    (hql : ∀ z v, levi q z v ≤ ‖v‖ ^ 2 / 2) (z v : Cn n) :
    c / 2 * ‖v‖ ^ 2 ≤ levi (fun z ↦ φ z - κ * q z) z v := by
  set ψ : Cn n → ℝ := fun z ↦ φ z - κ * q z
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hq2 : ContDiffAt ℝ 2 q z := (hqc.of_le h2).contDiffAt
  have h : levi ψ z v = levi φ z v + -κ * levi q z v := by
    rw [← levi_const_mul _ hq2, ← levi_add (hφ.of_le h2).contDiffAt
      (contDiffAt_const.mul hq2)]
    congr 1
    funext x
    ring
  have h1 := mul_le_mul_of_nonneg_left (hql z v) hκ.le
  have h3 := mul_le_mul_of_nonneg_right hκc (sq_nonneg ‖v‖)
  have h4 := hφc z v
  rw [h]
  linarith

/-- Square integrability and norm of the data of the twisted `∂̄` problem. -/
private theorem integral_dbar_twisted_le {κ : ℝ} {φ ψ e : Cn n → ℝ} {u : Cn n → ℂ}
    {g G : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hψ : Continuous ψ) (hG : Continuous G)
    (hdU : ∀ z, ‖G z‖ ≤ e z * (‖g z‖ + κ / 2 * ‖u z‖)) (he0 : ∀ z, 0 ≤ e z)
    (hexp : ∀ z, e z ^ 2 * Real.exp (-ψ z) = Real.exp (-φ z) * e z)
    (hIi : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z) * e z)
    (hJi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) * e z) :
    Integrable (fun z ↦ ‖G z‖ ^ 2 * Real.exp (-ψ z)) ∧
      ∫ z, ‖G z‖ ^ 2 * Real.exp (-ψ z) ≤
        2 * (∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * e z) +
          κ ^ 2 / 2 * ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * e z := by
  have hGb (z : Cn n) : ‖G z‖ ^ 2 * Real.exp (-ψ z) ≤
      2 * (‖g z‖ ^ 2 * Real.exp (-φ z) * e z) +
        κ ^ 2 / 2 * (‖u z‖ ^ 2 * Real.exp (-φ z) * e z) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdU z) 2
    have h2 : (‖g z‖ + κ / 2 * ‖u z‖) ^ 2 ≤ 2 * ‖g z‖ ^ 2 + κ ^ 2 / 2 * ‖u z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g z‖ - κ / 2 * ‖u z‖)]
    calc ‖G z‖ ^ 2 * Real.exp (-ψ z)
        ≤ (e z * (‖g z‖ + κ / 2 * ‖u z‖)) ^ 2 * Real.exp (-ψ z) := by gcongr
      _ = (‖g z‖ + κ / 2 * ‖u z‖) ^ 2 * (Real.exp (-φ z) * e z) := by
          rw [← hexp z]; ring
      _ ≤ (2 * ‖g z‖ ^ 2 + κ ^ 2 / 2 * ‖u z‖ ^ 2) * (Real.exp (-φ z) * e z) := by
          have := he0 z
          gcongr
      _ = _ := by ring
  have hBi : Integrable fun z ↦ 2 * (‖g z‖ ^ 2 * Real.exp (-φ z) * e z) +
      κ ^ 2 / 2 * (‖u z‖ ^ 2 * Real.exp (-φ z) * e z) :=
    (hJi.const_mul 2).add (hIi.const_mul (κ ^ 2 / 2))
  have hGi : Integrable fun z ↦ ‖G z‖ ^ 2 * Real.exp (-ψ z) := by
    refine hBi.mono' ((hG.norm.pow 2).mul
      hψ.neg.rexp).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hGb z
  refine ⟨hGi, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hJi.const_mul 2) (hIi.const_mul _)]
  exact integral_mono hGi hBi hGb

/-- The difference of two functions of `L²(e^{-ψ})` belongs to `L²(e^{-ψ})`. -/
private theorem integrable_sq_sub {ψ : Cn n → ℝ} {U V : Cn n → ℂ} (hψ : Continuous ψ)
    (hU : Continuous U) (hV : Continuous V)
    (hUi : Integrable fun z ↦ ‖U z‖ ^ 2 * Real.exp (-ψ z))
    (hVi : Integrable fun z ↦ ‖V z‖ ^ 2 * Real.exp (-ψ z)) :
    Integrable fun z ↦ ‖U z - V z‖ ^ 2 * Real.exp (-ψ z) := by
  refine ((hUi.const_mul 2).add (hVi.const_mul 2)).mono' (((hU.sub hV).norm.pow 2).mul
    hψ.neg.rexp).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U z) (V z)) 2
  have h2 : (‖U z‖ + ‖V z‖) ^ 2 ≤ 2 * ‖U z‖ ^ 2 + 2 * ‖V z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U z‖ - ‖V z‖)]
  simp only [Pi.add_apply]
  calc ‖U z - V z‖ ^ 2 * Real.exp (-ψ z)
      ≤ (2 * ‖U z‖ ^ 2 + 2 * ‖V z‖ ^ 2) * Real.exp (-ψ z) := by
        gcongr; exact h1.trans h2
    _ = _ := by ring

/-- The estimate around one point for a solution orthogonal to the entire functions. -/
private theorem localized_estimate {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hκc : κ ≤ c)
    (hκ2 : κ ^ 2 ≤ c / 4) {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) {u : Cn n → ℂ}
    (hu : ContDiff ℝ ∞ u) (hdu : ∀ z, conjWirtingerDeriv u z = g z)
    (hui : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z))
    (horth : ∀ h : Cn n → ℂ, Differentiable ℂ h →
      Integrable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) →
      ∫ z, u z * conj (h z) * (Real.exp (-φ z) : ℂ) = 0) (z₀ : Cn n) :
    ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
      16 / (3 * c) *
        ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
  obtain ⟨hqc, hql, hqd⟩ := sqrt_weight z₀
  set q : Cn n → ℝ := fun z ↦ √(1 + ‖z - z₀‖ ^ 2)
  set e : Cn n → ℝ := fun z ↦ Real.exp (-κ * q z) with he
  set ψ : Cn n → ℝ := fun z ↦ φ z - κ * q z with hψdef
  set U : Cn n → ℂ := fun z ↦ u z * e z with hU
  have hec : ContDiff ℝ ∞ e := (contDiff_const.mul hqc).exp
  have he1 (z : Cn n) : e z ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ κ * q z := mul_nonneg hκ.le (Real.sqrt_nonneg _)
    linarith)
  have he0 (z : Cn n) : 0 < e z := Real.exp_pos _
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hqc)
  have hUs : ContDiff ℝ ∞ U := hu.mul (ofRealCLM.contDiff.comp hec)
  have hexp (z : Cn n) : e z ^ 2 * Real.exp (-ψ z) = Real.exp (-φ z) * e z := by
    simp only [he, hψdef, sq, ← Real.exp_add]; ring_nf
  have hψl := le_levi_sub_weight hκ hκc hφ hφc hqc hql
  have hdU (z : Cn n) : ‖conjWirtingerDeriv U z‖ ≤ e z * (‖g z‖ + κ / 2 * ‖u z‖) := by
    rw [← hdu z]
    exact norm_dbar_mul_exp_le hκ hu hqc hqd z
  have hGcl := isClosedForm_dbar hUs
  have hIi : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z) * e z := by
    refine hui.mono' (((hu.continuous.norm.pow 2).mul hφ.continuous.neg.rexp).mul
      hec.continuous).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by have := he0 z; positivity)]
    exact mul_le_of_le_one_right (by positivity) (he1 z)
  have hJi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) * e z := by
    refine hint.mono' (((hg.contDiff.continuous.norm.pow 2).mul hφ.continuous.neg.rexp).mul
      hec.continuous).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by have := he0 z; positivity)]
    exact mul_le_of_le_one_right (by positivity) (he1 z)
  obtain ⟨hGi, hGI⟩ := integral_dbar_twisted_le (ψ := ψ) hψ.continuous hGcl.contDiff.continuous
    hdU (fun z ↦ (he0 z).le) hexp hIi hJi
  obtain ⟨V, hVs, hdV, hVi, hVb⟩ := hormander hψ (half_pos hc) hψl hGcl hGi
  set h : Cn n → ℂ := fun z ↦ U z - V z
  have hh : Differentiable ℂ h := differentiable_sub_of_conjWirtingerDeriv_eq
    (hUs.differentiable (by simp)) (hVs.differentiable (by simp)) fun z ↦ (hdV z).symm
  have hUi : Integrable fun z ↦ ‖U z‖ ^ 2 * Real.exp (-ψ z) := by
    refine hIi.congr (.of_forall fun z ↦ ?_)
    simp only [hU]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 z).le, mul_pow,
      mul_assoc _ (e z ^ 2), hexp, ← mul_assoc]
  have hUI : ∫ z, ‖U z‖ ^ 2 * Real.exp (-ψ z) = ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * e z := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hU]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 z).le, mul_pow, mul_assoc, hexp]
    ring
  have hhc : Continuous h := hh.continuous
  have hhi := integrable_sq_sub hψ.continuous hUs.continuous hVs.continuous hUi hVi
  have hhφ : Integrable fun z ↦ ‖h z‖ ^ 2 * Real.exp (-φ z) := by
    refine hhi.mono' ((hhc.norm.pow 2).mul
      hφ.continuous.neg.rexp).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    have : 0 ≤ κ * q z := mul_nonneg hκ.le (Real.sqrt_nonneg _)
    simp only [hψdef]; linarith
  have h0 : ∫ z, U z * conj (h z) * (Real.exp (-ψ z) : ℂ) = 0 := by
    rw [← horth h hh hhφ]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have : e z * Real.exp (-ψ z) = Real.exp (-φ z) := by
      simp only [he, hψdef, ← Real.exp_add]; ring_nf
    simp only [hU, ← this]
    push_cast
    ring
  have hle : ∫ z, ‖U z‖ ^ 2 * Real.exp (-ψ z) ≤ ∫ z, ‖V z‖ ^ 2 * Real.exp (-ψ z) :=
    integral_sq_le_of_orthogonal hψ.continuous hUs.continuous hhc
      (fun z ↦ (sub_sub_cancel _ _).symm) hUi hVi hhi h0
  change ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * e z ≤
    16 / (3 * c) * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * e z
  have hI0 : 0 ≤ ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * e z :=
    integral_nonneg fun z ↦ by have := he0 z; positivity
  have key := (hUI ▸ hle).trans (hVb.trans (mul_le_mul_of_nonneg_left hGI (by positivity)))
  set I₀ := ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * e z
  set J := ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * e z
  rw [inv_div, div_mul_eq_mul_div, le_div_iff₀ hc] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hκ2 hI0]

/-- The canonical solution of `∂̄u = g` in `L²(e^{-φ})` satisfies estimates localised around every
point `z₀`, with constants depending only on the lower bound of the Levi form of `φ`. -/
theorem exists_localized_solution (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ φ : Cn n → ℝ, ContDiff ℝ ∞ φ →
      (∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) → ∀ g : Cn n → (Cn n →L⋆[ℂ] ℂ), IsClosedForm g →
      Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) →
      ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
        Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
        ∀ z₀, ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
          C * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) := by
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  set κ := min c (√c / 2)
  have hκ : 0 < κ := lt_min hc (half_pos hsc)
  have hκ2 : κ ^ 2 ≤ c / 4 := by
    refine (pow_le_pow_left₀ hκ.le (min_le_right _ _) 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hc.le]; norm_num
  refine ⟨κ, 16 / (3 * c), hκ, by positivity, fun φ hφ hφc g hg hint ↦ ?_⟩
  obtain ⟨u, hu, hdu, hui, horth⟩ := exists_canonical_solution hc hφ hφc hg hint
  exact ⟨u, hu, hdu, hui, fun z₀ ↦
    localized_estimate hc hκ (min_le_left _ _) hκ2 hφ hφc hg hint hu hdu hui horth z₀⟩

end FH

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.MaximumPrinciple
public import FockHypersurfaces.Area
public import FockHypersurfaces.Norms

/-!
# Theorem 2: sampling

See `blueprint/M18_Sampling.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- The average of `‖z + ζ‖²` against a measure invariant under `ζ ↦ -ζ`. -/
private lemma integral_norm_add_sq {μ : Measure (Cn n)} [IsProbabilityMeasure μ] {ρ : ℝ}
    (hμ : ∀ᵐ ζ ∂μ, ζ ∈ closedBall 0 ρ) (hneg : μ.map (fun ζ ↦ (-1 : ℂ) • ζ) = μ) (z : Cn n) :
    ∫ ζ, ‖z + ζ‖ ^ 2 ∂μ = ‖z‖ ^ 2 + ∫ ζ, ‖ζ‖ ^ 2 ∂μ := by
  have hsi (w : Cn n) : Integrable (fun ζ ↦ ‖w + ζ‖ ^ 2) μ :=
    integrable_comp_add_of_ae_mem_closedBall hμ (continuous_norm.pow 2) w
  have h0i : Integrable (fun ζ : Cn n ↦ ‖ζ‖ ^ 2) μ := by simpa using hsi 0
  have hsymm : ∫ ζ, ‖z + ζ‖ ^ 2 ∂μ = ∫ ζ, ‖z - ζ‖ ^ 2 ∂μ := by
    conv_lhs => rw [← hneg]
    rw [integral_map (measurable_const_smul _).aemeasurable
      (by fun_prop : Continuous fun ζ : Cn n ↦ ‖z + ζ‖ ^ 2).aestronglyMeasurable]
    simp [sub_eq_add_neg]
  have hsi' : Integrable (fun ζ ↦ ‖z - ζ‖ ^ 2) μ := by
    refine (((hsi z).const_mul (-1)).add ((h0i.const_mul 2).add
      (integrable_const (2 * ‖z‖ ^ 2)))).congr (ae_of_all _ fun ζ ↦ ?_)
    have := parallelogram_law_with_norm ℂ z ζ
    simp only [Pi.add_apply]
    linear_combination -this
  have h1 : ∫ ζ, (‖z + ζ‖ ^ 2 + ‖z - ζ‖ ^ 2) ∂μ = ∫ ζ, (2 * ‖z‖ ^ 2 + 2 * ‖ζ‖ ^ 2) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    have := parallelogram_law_with_norm ℂ z ζ
    linear_combination this
  rw [integral_add (hsi z) hsi', ← hsymm, integral_add (integrable_const _)
    (h0i.const_mul 2), integral_const, probReal_univ, one_smul] at h1
  simp only [integral_const_mul] at h1
  linarith

/-- The domination hypothesis persists after adding `(c / 2) ‖z‖²` to the weight. -/
private theorem isDominating_add_norm_sq {m M c C ρ : ℝ} {T : Cn n → ℂ} {φ Λ : Cn n → ℝ}
    {μ : Measure (Cn n)} (hφ : IsWeight m M φ) (h : IsDominating c C ρ T φ Λ μ) :
    IsWeight (m + c / 2) (M + c / 2) (fun z ↦ φ z + c / 2 * ‖z - 0‖ ^ 2) ∧
      IsDominating (c / 2) (C + c / 2 * ρ ^ 2) ρ T (fun z ↦ φ z + c / 2 * ‖z - 0‖ ^ 2) Λ μ := by
  have := h.isProbabilityMeasure
  have hc := h.pos
  have hsq : ContDiff ℝ 2 (fun x : Cn n ↦ ‖x - 0‖ ^ 2) := contDiff_norm_sub_sq 0
  refine ⟨hφ.add_mul_norm_sub_sq (by linarith [hφ.pos]) 0,
    { h with
      contDiff_weight := h.contDiff_weight.add (contDiff_const.mul hsq)
      pos := half_pos hc
      integral_le := fun z ↦ ?_
      exists_levi := fun z ↦ ?_ }⟩
  · have hφi := integrable_comp_add_of_ae_mem_closedBall h.ae_mem h.contDiff_weight.continuous z
    have hsi : Integrable (fun ζ ↦ ‖z + ζ‖ ^ 2) μ :=
      integrable_comp_add_of_ae_mem_closedBall h.ae_mem (continuous_norm.pow 2) z
    have h0 : ∫ ζ, ‖ζ‖ ^ 2 ∂μ ≤ ρ ^ 2 := by
      have h0i : Integrable (fun ζ : Cn n ↦ ‖ζ‖ ^ 2) μ := by
        simpa using integrable_comp_add_of_ae_mem_closedBall h.ae_mem
          (continuous_norm.pow 2 : Continuous fun ζ : Cn n ↦ ‖ζ‖ ^ 2) 0
      have := integral_mono_ae h0i (integrable_const (ρ ^ 2)) <| by
        filter_upwards [h.ae_mem] with ζ hζ
        rw [mem_closedBall_zero_iff] at hζ
        exact pow_le_pow_left₀ (norm_nonneg _) hζ 2
      simpa using this
    simp only [sub_zero]
    rw [integral_add hφi (hsi.const_mul _), integral_const_mul,
      integral_norm_add_sq h.ae_mem (h.circled _ (by simp)) z]
    have := h.integral_le z
    have := mul_le_mul_of_nonneg_left h0 (half_pos hc).le
    linarith
  · obtain ⟨v, hv, hlev⟩ := h.exists_levi z
    refine ⟨v, hv, ?_⟩
    rw [levi_add_const_mul_norm_sub_sq h.contDiff_weight.contDiffAt, hv]
    linarith

/-- A function in `BF^p_φ` is bounded with respect to the weight. -/
private theorem fockNorm_top_lt_top {m M : ℝ} {φ : Cn n → ℝ} (hφ : IsWeight m M φ)
    (hφ2 : ContDiff ℝ 2 φ) (hlevi : ∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ⊤) {F : Cn n → ℂ} (hF : MemFock φ p F) : fockNorm φ ⊤ F < ⊤ := by
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hk0 : 0 < ∫ ζ, k ζ := hk.integral_pos (by norm_num)
  set a : Cn n → ℝ := fun z ↦ ‖F z‖ * Real.exp (-φ z)
  have ha0 (z) : 0 ≤ a z := by positivity
  have hac : Continuous a :=
    hF.1.continuous.norm.mul (Real.continuous_exp.comp hφ.continuous.neg)
  have haq : Continuous fun z ↦ a z ^ q := hac.rpow_const fun _ ↦ Or.inr hq0.le
  have haqi : Integrable fun z ↦ a z ^ q := by
    refine ⟨haq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ Real.rpow_nonneg (ha0 z) _),
      ← fockNorm_rpow hp hp' hF.1.continuous hφ.continuous]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le hF.2.ne
  set A := Real.exp (q * max M 0 * 1 ^ 2) * (∫ z, a z ^ q) / ∫ ζ, k ζ with hA
  have hb (z) : a z ≤ A ^ q⁻¹ := by
    have h := weighted_submean (R := 1) (M := max M 0) (p := q) (z := z) (F := F)
      (le_max_right _ _) hq0 hk.isCircledKernel hF.1.differentiableOn hφ2.contDiffOn
      fun x _ v ↦ (hlevi x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h1 : ∫ ζ, k ζ * a (z + ζ) ^ q ≤ ∫ z, a z ^ q := by
      rw [← integral_add_left_eq_self (fun z ↦ a z ^ q) z]
      refine integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ mul_nonneg (hk.mem_Icc ζ).1
        (Real.rpow_nonneg (ha0 _) _)) (haqi.comp_add_left z) (ae_of_all _ fun ζ ↦ ?_)
      exact mul_le_of_le_one_left (Real.rpow_nonneg (ha0 _) _) (hk.mem_Icc ζ).2
    have h2 : a z ^ q ≤ A := by
      rw [hA, le_div_iff₀ hk0]
      exact h.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (ha0 z) _) h2 (inv_nonneg.2 hq0.le)
    rwa [Real.rpow_rpow_inv (ha0 z) hq0.ne'] at h3
  rw [fockNorm_top]
  exact (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hb z)).trans_lt ENNReal.ofReal_lt_top

/-- The pointwise bound at `z` of `F` by a Gaussian average of `F` over `W`: apply the estimate
for `p = ∞` to `F(w) e^{c⟨z, w⟩ - (c/2)|z|²}`. -/
private theorem ofReal_le_lintegral_gaussian {T F : Cn n → ℂ} {φ : Cn n → ℝ}
    (hF : Differentiable ℂ F) (hFb : fockNorm φ ⊤ F < ⊤) {e q : ℝ}
    (he : 0 < e) (hq : 0 < q) {K Cs : ℝ≥0}
    (hK : ∀ G : Cn n → ℂ, MemFock (fun z ↦ φ z + e * ‖z - 0‖ ^ 2) ⊤ G →
      fockNorm (fun z ↦ φ z + e * ‖z - 0‖ ^ 2) ⊤ G ≤
        K * traceNorm (fun z ↦ φ z + e * ‖z - 0‖ ^ 2) ⊤ T G)
    (hCs : ∀ w ∈ zeroSet T, ENNReal.ofReal ((‖F w‖ * Real.exp (-φ w)) ^ q) ≤
      Cs * ∫⁻ x in ball w 1, ENNReal.ofReal ((‖F x‖ * Real.exp (-φ x)) ^ q) ∂area T) (z : Cn n) :
    ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ q) ≤
      (K : ℝ≥0∞) ^ q * (Cs * ENNReal.ofReal (Real.exp (q * e))) *
        ∫⁻ ζ, ENNReal.ofReal ((‖F ζ‖ * Real.exp (-φ ζ)) ^ q) *
          ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖z - ζ‖ ^ 2)) ∂area T := by
  set a : Cn n → ℝ := fun z ↦ ‖F z‖ * Real.exp (-φ z) with ha
  have ha0 (z) : 0 ≤ a z := by positivity
  set ψ : Cn n → ℝ := fun z ↦ φ z + e * ‖z - 0‖ ^ 2 with hψ
  set G : Cn n → ℂ := fun w ↦ F w * cexp (2 * e * inner ℂ z w - e * ‖z‖ ^ 2) with hG
  set I := ∫⁻ ζ, ENNReal.ofReal (a ζ ^ q) *
    ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖z - ζ‖ ^ 2)) ∂area T with hI
  set X : ℝ≥0∞ := Cs * ENNReal.ofReal (Real.exp (q * e)) * I with hX
  have hGa (w : Cn n) : ‖G w‖ * Real.exp (-ψ w) = a w * Real.exp (-e * ‖z - w‖ ^ 2) := by
    have h1 : (2 * e * inner ℂ z w - e * ‖z‖ ^ 2 : ℂ).re =
        2 * e * RCLike.re (inner ℂ z w) - e * ‖z‖ ^ 2 := by
      simp [← ofReal_pow]
    simp only [hG, ha, hψ, sub_zero, norm_mul, Complex.norm_exp, h1]
    simp only [mul_assoc, ← Real.exp_add]
    rw [norm_sub_sq (𝕜 := ℂ)]
    congr 2
    ring
  have hGd : Differentiable ℂ G := by
    have : Differentiable ℂ fun w : Cn n ↦ inner ℂ z w := (innerSL ℂ z).differentiable
    exact hF.mul (((this.const_mul _).sub_const _).cexp)
  have hGm : MemFock ψ ⊤ G := by
    refine ⟨hGd, lt_of_le_of_lt ?_ hFb⟩
    rw [fockNorm_top, fockNorm_top]
    refine iSup_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hGa]
    refine mul_le_of_le_one_right (ha0 w) (Real.exp_le_one_iff.2 ?_)
    nlinarith [sq_nonneg ‖z - w‖]
  have htr : traceNorm ψ ⊤ T G ≤ X ^ q⁻¹ := by
    rw [traceNorm_top]
    refine iSup₂_le fun w hw ↦ ?_
    rw [hGa, ENNReal.le_rpow_inv_iff hq,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (ha0 w) (Real.exp_pos _).le) hq.le,
      Real.mul_rpow (ha0 w) (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 w) _),
      ← Real.exp_mul]
    refine le_trans (mul_le_mul' (hCs w hw) le_rfl) ?_
    rw [hX, mul_assoc (Cs : ℝ≥0∞), mul_assoc (Cs : ℝ≥0∞)]
    refine mul_le_mul' le_rfl ?_
    rw [hI, mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_)
      (setLIntegral_le_lintegral _ _)
    rw [mul_left_comm (ENNReal.ofReal (Real.exp (q * e))),
      mul_comm (ENNReal.ofReal (Real.exp (-e * ‖z - w‖ ^ 2 * q))),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [mem_ball, dist_comm, dist_eq_norm] at hx
    have h1 : ‖z - x‖ ≤ ‖z - w‖ + 1 :=
      (norm_sub_le_norm_sub_add_norm_sub z w x).trans (add_le_add le_rfl hx.le)
    have h2 : ‖z - x‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖z - w‖ - 1)]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q * e / 2 by positivity)
    linarith
  have hz : ENNReal.ofReal (a z) ≤ K * X ^ q⁻¹ := by
    refine le_trans ?_ ((hK G hGm).trans (mul_le_mul_right htr _))
    refine le_trans (le_of_eq ?_) (ofReal_le_fockNorm_top ψ G z)
    rw [hGa]; simp
  have h1 := ENNReal.rpow_le_rpow hz hq.le
  rw [ENNReal.ofReal_rpow_of_nonneg (ha0 z) hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.rpow_inv_rpow hq.ne'] at h1
  exact h1.trans_eq (by rw [hX]; ring)

/-- The lower sampling inequality for `p < ∞`. -/
private theorem exists_fockNorm_le_traceNorm (n : ℕ) {m M ε c C ρ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ) (μ : Measure (Cn n)), IsWeight m M φ →
      IsDefining T → IsUniformlyFlat ε T → IsDominating c C ρ T φ Λ μ →
      ∀ F : Cn n → ℂ, MemFock φ p F → fockNorm φ p F ≤ D * traceNorm φ p T F := by
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  obtain ⟨K, hK⟩ := fockNorm_top_le n (m := m + c / 2) (M := M + c / 2) (c := c / 2)
    (C := C + c / 2 * ρ ^ 2) (ρ := ρ) hε (half_pos hc)
  obtain ⟨Cs, hCs⟩ := trace_submean n (M := M) (p := q) hε hq0
  set e : ℝ := c / 2
  have he0 : 0 < e := half_pos hc
  set I := ∫⁻ ζ : Cn n, ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖ζ‖ ^ 2)) with hI
  have hItop : I ≠ ⊤ :=
    (integrable_exp_neg_mul_norm_sq (by positivity)).lintegral_lt_top.ne
  set D : ℝ≥0∞ := (K : ℝ≥0∞) ^ q * (Cs * ENNReal.ofReal (Real.exp (q * e))) * I with hD
  have hKtop : (K : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top
  have hCtop : (Cs : ℝ≥0∞) * ENNReal.ofReal (Real.exp (q * e)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hKtop hCtop) hItop
  refine ⟨D ^ q⁻¹, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le) hDtop,
    fun φ Λ T μ hφ hT hflat hdom F hF ↦ ?_⟩
  have := isLocallyFiniteMeasure_area hε hT hflat
  have hlevi := ((isWeight_iff_of_contDiff hdom.contDiff_weight).1 hφ).2
  have hFh : IsHolomorphicOn T F := isHolomorphicOn_of_differentiable hF.1
  have hFb := fockNorm_top_lt_top hφ hdom.contDiff_weight (fun z v ↦ (hlevi z v).2) hp hp' hF
  obtain ⟨hψw, hψd⟩ := isDominating_add_norm_sq hφ hdom
  have hpt := ofReal_le_lintegral_gaussian (T := T) hF.1 hFb he0 hq0 (K := K)
    (Cs := Cs) (hK _ Λ T μ hψw hT hflat hψd)
    fun w hw ↦ hCs T hT hflat φ hdom.contDiff_weight (fun z v ↦ (hlevi z v).2) F hFh w hw
  have haq : AEMeasurable (fun w ↦ ENNReal.ofReal ((‖F w‖ * Real.exp (-φ w)) ^ q)) (area T) :=
    ((hFh.aestronglyMeasurable hT hφ.continuous).aemeasurable.pow_const q).ennreal_ofReal
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
    fockNorm_rpow hp hp' hF.1.continuous hφ.continuous,
    traceNorm_rpow hp hp' hT hFh hφ.continuous]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hKtop hCtop), hD, mul_assoc _ I]
  congr 1
  have hm : AEMeasurable (Function.uncurry fun z ζ : Cn n ↦
      ENNReal.ofReal ((‖F ζ‖ * Real.exp (-φ ζ)) ^ q) *
        ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖z - ζ‖ ^ 2))) (volume.prod (area T)) :=
    haq.comp_snd.mul (by fun_prop : Measurable fun x : Cn n × Cn n ↦
      ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖x.1 - x.2‖ ^ 2))).aemeasurable
  rw [lintegral_lintegral_swap hm, ← lintegral_const_mul'' _ haq]
  refine lintegral_congr fun w ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm, hI,
    lintegral_sub_right_eq_self (fun ζ : Cn n ↦
      ENNReal.ofReal (Real.exp (-(q * e / 2) * ‖ζ‖ ^ 2))) w]

/-- Both sampling inequalities, for all exponents, under the domination hypothesis. -/
theorem sampling_of_isDominating (n : ℕ) {m M ε c C ρ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ K : ℝ≥0, ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ) (μ : Measure (Cn n)), IsWeight m M φ →
      IsDefining T → IsUniformlyFlat ε T → IsDominating c C ρ T φ Λ μ →
      ∀ F : Cn n → ℂ, MemFock φ p F →
        fockNorm φ p F ≤ K * traceNorm φ p T F ∧ traceNorm φ p T F ≤ K * fockNorm φ p F := by
  obtain ⟨D, hDtop, hD⟩ : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (φ Λ : Cn n → ℝ) (T : Cn n → ℂ)
      (μ : Measure (Cn n)), IsWeight m M φ → IsDefining T → IsUniformlyFlat ε T →
      IsDominating c C ρ T φ Λ μ → ∀ F : Cn n → ℂ, MemFock φ p F →
      fockNorm φ p F ≤ D * traceNorm φ p T F := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · obtain ⟨K, hK⟩ := fockNorm_top_le n (m := m) (M := M) (C := C) (ρ := ρ) hε hc
      exact ⟨K, ENNReal.coe_ne_top, hK⟩
    · exact exists_fockNorm_le_traceNorm n hε hc hp hp'
  obtain ⟨D', hD'top, hD'⟩ : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ),
      IsWeight m M φ → IsDefining T → IsUniformlyFlat ε T → ContDiff ℝ 2 φ →
      ∀ F : Cn n → ℂ, Differentiable ℂ F → traceNorm φ p T F ≤ D * fockNorm φ p F := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · exact ⟨1, ENNReal.one_ne_top, fun φ T _ _ _ _ F _ ↦
        (traceNorm_top_le_fockNorm_top φ T F).trans_eq (one_mul _).symm⟩
    have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    obtain ⟨Ca, hCa⟩ := lintegral_area_le n (M := M) hε hq0
    refine ⟨(Ca : ℝ≥0∞) ^ p.toReal⁻¹, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le)
      ENNReal.coe_ne_top, fun φ T hφ hT hflat h2 F hF ↦ ?_⟩
    have hlevi := ((isWeight_iff_of_contDiff h2).1 hφ).2
    refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
      fockNorm_rpow hp hp' hF.continuous hφ.continuous,
      traceNorm_rpow hp hp' hT (isHolomorphicOn_of_differentiable hF) hφ.continuous]
    exact hCa T hT hflat φ h2 (fun z v ↦ (hlevi z v).2) F hF
  have htop : max D D' ≠ ⊤ := (max_lt hDtop.lt_top hD'top.lt_top).ne
  refine ⟨(max D D').toNNReal, fun φ Λ T μ hφ hT hflat hdom F hF ↦ ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  exact ⟨(hD φ Λ T μ hφ hT hflat hdom F hF).trans (mul_le_mul_left (le_max_left _ _) _),
    (hD' φ T hφ hT hflat hdom.contDiff_weight F hF.1).trans
      (mul_le_mul_left (le_max_right _ _) _)⟩

/-- **Theorem 2, quantitative form.** The density condition is needed at one scale `r` only. -/
theorem exists_sampling_constant (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ K : ℝ≥0, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ → IsDefining T →
      IsUniformlyFlat ε T →
      (∀ z, ∃ v ≠ 0, ENNReal.ofReal (1 + c) * leviMass φ z r v ≤
        leviMass (fun x ↦ Real.log ‖T x‖) z r v) →
      ∀ F : Cn n → ℂ, MemFock φ p F →
        fockNorm φ p F ≤ K * traceNorm φ p T F ∧ traceNorm φ p T F ≤ K * fockNorm φ p F := by
  obtain ⟨c', C, C₁, ρ, hc', _, H⟩ := exists_isDominating n (m := m) (M := M) hr hc
  obtain ⟨K, hK⟩ := sampling_of_isDominating n (m := m) (M := M) (C := C) (ρ := ρ) hε hc' hp
  set E := ENNReal.ofReal (Real.exp C₁)
  have htop : E * K * E ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine ⟨(E * K * E).toNNReal, fun φ T hφ hT hflat hdens F hF ↦ ?_⟩
  obtain ⟨φ', Λ, μ, hdom, hφ', hφφ⟩ := H φ T hφ hT hdens
  have hFh : IsHolomorphicOn T F := isHolomorphicOn_of_differentiable hF.1
  have hφφ' : ∀ z, |φ z - φ' z| ≤ C₁ := fun z ↦ abs_sub_comm (φ z) _ ▸ hφφ z
  have h1 : fockNorm φ' p F ≤ E * fockNorm φ p F :=
    fockNorm_le_of_abs_sub_le hφ'.continuous hφ.continuous hφφ hF.1.continuous p
  have h2 : fockNorm φ p F ≤ E * fockNorm φ' p F :=
    fockNorm_le_of_abs_sub_le hφ.continuous hφ'.continuous hφφ' hF.1.continuous p
  have h3 : traceNorm φ' p T F ≤ E * traceNorm φ p T F :=
    traceNorm_le_of_abs_sub_le hφ'.continuous hφ.continuous hφφ hT hFh p
  have h4 : traceNorm φ p T F ≤ E * traceNorm φ' p T F :=
    traceNorm_le_of_abs_sub_le hφ.continuous hφ'.continuous hφφ' hT hFh p
  have hF' : MemFock φ' p F :=
    ⟨hF.1, h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2)⟩
  obtain ⟨h5, h6⟩ := hK φ' Λ T μ hφ' hT hflat hdom F hF'
  rw [ENNReal.coe_toNNReal htop]
  constructor
  · calc fockNorm φ p F ≤ E * (K * (E * traceNorm φ p T F)) :=
          h2.trans (mul_le_mul_right (h5.trans (mul_le_mul_right h3 _)) _)
      _ = E * K * E * traceNorm φ p T F := by ring
  · calc traceNorm φ p T F ≤ E * (K * (E * fockNorm φ p F)) :=
          h4.trans (mul_le_mul_right (h6.trans (mul_le_mul_right h1 _)) _)
      _ = E * K * E * fockNorm φ p F := by ring

/-- **Theorem 2** (p. 81). A uniformly flat hypersurface with `D⁻(W) > 1` is a sampling
hypersurface, for all `0 < p ≤ ∞`. -/
theorem theorem2 {m M ε : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ} (hφ : IsWeight m M φ)
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) (hD : 1 < lowerDensity φ T) {p : ℝ≥0∞}
    (hp : p ≠ 0) : IsSampling φ p T := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hD
  have h1 := eventually_lt_of_lt_liminf hb2
  obtain ⟨r, hr, hr0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hbt : b ≠ ⊤ := (hb2.trans_le le_top).ne
  have hb' : 1 < b.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbt).2 hb1; simpa using this
  obtain ⟨K, hK⟩ := exists_sampling_constant n (m := m) (M := M) hW.pos hr0 (sub_pos.2 hb') hp
  refine ⟨K, hK φ T hφ hT hW fun z ↦ ?_⟩
  have h2 : b < density φ T z r := hr.trans_le (iInf_le _ z)
  obtain ⟨v, h3⟩ := lt_iSup_iff.1 h2
  obtain ⟨hv, h4⟩ := lt_iSup_iff.1 h3
  refine ⟨v, hv, ?_⟩
  rw [add_sub_cancel, ENNReal.ofReal_toReal hbt]
  exact (ENNReal.mul_le_of_le_div h4.le)

end FH

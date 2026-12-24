/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Patching
public import FockHypersurfaces.Twisted
public import FockHypersurfaces.Area
public import FockHypersurfaces.Norms
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Theorem 1: interpolation

See `blueprint/M16_Interpolation.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- Exponential decay is integrable on `ℂⁿ`. -/
theorem integrable_exp_neg_mul_norm {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : Cn n ↦ Real.exp (-κ * ‖x‖)) := by
  simpa only [neg_mul] using TauCeti.integrable_exp_neg_mul_norm volume hκ

/-- A Gaussian is integrable on `ℂⁿ`. -/
theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Cn n ↦ Real.exp (-a * ‖x‖ ^ 2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Cn n)
    (b := (a : ℂ)) (by simpa using ha) 0 0).norm
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp [Complex.norm_exp, ← ofReal_pow]

/-- A bounded majorant is square integrable against an exponential kernel. -/
private lemma integrable_sq_mul_exp_neg_norm_sub {B : Cn n → ℝ} {S κ : ℝ} (hBm : Measurable B)
    (hB0 : ∀ z, 0 ≤ B z) (hBS : ∀ z, B z ≤ S) (hκ : 0 < κ) (z : Cn n) :
    Integrable (fun ζ ↦ B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖)) := by
  refine (((integrable_exp_neg_mul_norm (n := n) hκ).comp_sub_left z).const_mul (S ^ 2)).mono'
    (by fun_prop) (ae_of_all _ fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exacts [hB0 ζ, hBS ζ]

/-- The Levi form of the weight `2(φ - L) + 2e‖z‖²`. -/
private theorem two_mul_le_levi_weight {φ L : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hL : ContDiff ℝ ∞ L) {c e : ℝ} (he : 0 < e)
    (hc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v - levi L z v) (z v : Cn n) :
    2 * c * ‖v‖ ^ 2 ≤ levi (fun z ↦ 2 * (φ z - L z) + 2 * e * ‖z - 0‖ ^ 2) z v := by
  have hd : ContDiffAt ℝ 2 (fun x ↦ φ x - L x) z := (contDiff_infty.1 (hφ.sub hL) 2).contDiffAt
  rw [levi_add_const_mul_norm_sub_sq (u := fun x ↦ 2 * (φ x - L x)) (contDiffAt_const.mul hd),
    levi_const_mul 2 hd, levi_sub hφ hL]
  have := hc z v
  have : 0 ≤ 2 * e * ‖v‖ ^ 2 := by positivity
  linarith

/-- The sub-mean value property of `(|F| e^{-φ})²` on the unit ball. -/
private theorem sq_weighted_mul_integral_le {k φ : Cn n → ℝ} (hk : IsCutoff (1 / 2) 1 k)
    {F : Cn n → ℂ} (hF : Differentiable ℂ F) (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : 0 ≤ M)
    (hlevi : ∀ x v, levi φ x v ≤ M * ‖v‖ ^ 2) (z₀ : Cn n) :
    (‖F z₀‖ * Real.exp (-φ z₀)) ^ 2 * ∫ ζ, k ζ ≤
      Real.exp (2 * M) * ∫ z in ball z₀ 1, (‖F z‖ * Real.exp (-φ z)) ^ 2 := by
  set W : Cn n → ℝ := fun z ↦ (‖F z‖ * Real.exp (-φ z)) ^ 2
  have hWc : Continuous W :=
    (hF.continuous.norm.mul (Real.continuous_exp.comp hφ.continuous.neg)).pow 2
  have h := weighted_submean (R := 1) (M := M) (p := 2) (z := z₀) (F := F) hM two_pos
    hk.isCircledKernel hF.differentiableOn hφ.contDiffOn fun x _ v ↦ hlevi x v
  simp only [Real.rpow_two, one_pow, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hWi : IntegrableOn W (ball z₀ 1) :=
    (hWc.continuousOn.integrableOn_compact (isCompact_closedBall z₀ 1)).mono_set
      ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball z₀ 1).indicator W) z₀]
  refine integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ mul_nonneg (hk.mem_Icc ζ).1
    (sq_nonneg _)) ((hWi.integrable_indicator measurableSet_ball).comp_add_left z₀)
    (ae_of_all _ fun ζ ↦ ?_)
  by_cases hζ : ζ ∈ tsupport k
  · have : z₀ + ζ ∈ ball z₀ 1 := by simpa using hk.isTest.tsupport_subset hζ
    simp only [indicator_of_mem this]
    exact mul_le_of_le_one_left (sq_nonneg _) (hk.mem_Icc ζ).2
  · simp only [image_eq_zero_of_notMem_tsupport hζ, zero_mul]
    exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

/-- The pointwise estimate behind `setIntegral_sub_mul_le`, for the values `F`, `T`, `u` of the
functions at a point, with `t` the value of `e ‖z‖²` and `s ≤ 2` that of `√(1 + ‖z - z₀‖²)`. -/
private lemma sq_norm_sub_mul_exp_le {F T u : ℂ} {φ L t κ s : ℝ} (hT : ‖T‖ ≤ Real.exp L)
    (ht : 0 ≤ t) (hκ : 0 ≤ κ) (hs : s ≤ 2) :
    (‖F - T * u‖ * Real.exp (-(φ + t))) ^ 2 ≤
      2 * (‖F‖ * Real.exp (-φ)) ^ 2 + 2 * Real.exp (2 * κ) *
        (‖u‖ ^ 2 * Real.exp (-(2 * (φ - L) + 2 * t)) * Real.exp (-κ * s)) := by
  set w := Real.exp (-(φ + t)) with hw
  have h1 : ‖F - T * u‖ * w ≤ ‖F‖ * Real.exp (-φ) + ‖T‖ * ‖u‖ * w := by
    have h2 : ‖F‖ * w ≤ ‖F‖ * Real.exp (-φ) := by
      gcongr
      rw [hw, Real.exp_le_exp]
      linarith
    refine le_trans ?_ (add_le_add h2 le_rfl)
    rw [← add_mul, ← norm_mul]
    gcongr
    exact norm_sub_le _ _
  have h3 : (‖T‖ * ‖u‖ * w) ^ 2 ≤ ‖u‖ ^ 2 * Real.exp (-(2 * (φ - L) + 2 * t)) := by
    have h4 : ‖T‖ * w ≤ Real.exp (L - (φ + t)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
    have h5 : Real.exp (L - (φ + t)) ^ 2 = Real.exp (-(2 * (φ - L) + 2 * t)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← h5, mul_right_comm, mul_comm (‖u‖ ^ 2), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) 2
  have h6 : 1 ≤ Real.exp (2 * κ) * Real.exp (-κ * s) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have h7 : (‖T‖ * ‖u‖ * w) ^ 2 ≤ Real.exp (2 * κ) *
      (‖u‖ ^ 2 * Real.exp (-(2 * (φ - L) + 2 * t)) * Real.exp (-κ * s)) :=
    (h3.trans (le_mul_of_one_le_right (by positivity) h6)).trans_eq (by ring)
  have h8 := pow_le_pow_left₀ (by positivity) h1 2
  have h9 := add_sq_le (a := ‖F‖ * Real.exp (-φ)) (b := ‖T‖ * ‖u‖ * w)
  linarith

/-- The local `L²` estimate of the corrected extension `F₀ - T u`. -/
private theorem setIntegral_sub_mul_le {F₀ T u : Cn n → ℂ} {φ L B : Cn n → ℝ}
    (hF₀ : Continuous F₀) (hTc : Continuous T) (hu : Continuous u) (hφ : Continuous φ)
    (hL : Continuous L) (hTL : ∀ z, ‖T z‖ ≤ Real.exp (L z)) {C₁ C₂ κ e : ℝ} (hκ : 0 < κ)
    (he : 0 < e) (hF₀B : ∀ z, ‖F₀ z‖ * Real.exp (-φ z) ≤ C₁ * B z)
    (z₀ : Cn n) (hJint : Integrable fun ζ ↦ B ζ ^ 2 * Real.exp (-κ * ‖z₀ - ζ‖))
    (huint : Integrable fun z ↦
      ‖u z‖ ^ 2 * Real.exp (-(2 * (φ z - L z) + 2 * e * ‖z - 0‖ ^ 2)))
    (hbJ : ∫ z, ‖u z‖ ^ 2 * Real.exp (-(2 * (φ z - L z) + 2 * e * ‖z - 0‖ ^ 2)) *
        Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
      C₂ * C₁ ^ 2 * ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z₀ - ζ‖)) :
    ∫ z in ball z₀ 1, (‖F₀ z - T z * u z‖ * Real.exp (-(φ z + e * ‖z‖ ^ 2))) ^ 2 ≤
      (2 * (C₁ ^ 2 * Real.exp κ) + 2 * (Real.exp (2 * κ) * (C₂ * C₁ ^ 2))) *
        ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z₀ - ζ‖) := by
  set ψ : Cn n → ℝ := fun z ↦ 2 * (φ z - L z) + 2 * e * ‖z - 0‖ ^ 2 with hψ
  have hψc : Continuous ψ := by rw [hψ]; fun_prop
  set J := ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z₀ - ζ‖) with hJ
  set W : Cn n → ℝ := fun z ↦ (‖F₀ z - T z * u z‖ * Real.exp (-(φ z + e * ‖z‖ ^ 2))) ^ 2 with hW
  have hWc : Continuous W := by rw [hW]; fun_prop
  set a : Cn n → ℝ := fun z ↦ (‖F₀ z‖ * Real.exp (-φ z)) ^ 2 with ha
  set b : Cn n → ℝ := fun z ↦ ‖u z‖ ^ 2 * Real.exp (-ψ z) *
    Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) with hb
  have hac : Continuous a := by rw [ha]; fun_prop
  have hbint : Integrable b := by
    refine huint.mono' (by rw [hb]; fun_prop : Continuous b).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := Real.sqrt_nonneg (1 + ‖z - z₀‖ ^ 2)
    nlinarith
  have haJ : ∫ z in ball z₀ 1, a z ≤ C₁ ^ 2 * Real.exp κ * J := by
    rw [hJ, ← integral_const_mul]
    refine le_trans (setIntegral_mono_on ((hac.continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ 1)).mono_set ball_subset_closedBall) (hJint.const_mul _).integrableOn
      measurableSet_ball fun z hz ↦ ?_) (setIntegral_le_integral (hJint.const_mul _)
      (ae_of_all _ fun z ↦ by positivity))
    have h1 : a z ≤ C₁ ^ 2 * B z ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hF₀B z) 2
    have h2 : 1 ≤ Real.exp κ * Real.exp (-κ * ‖z₀ - z‖) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      nlinarith
    calc a z ≤ C₁ ^ 2 * B z ^ 2 * 1 := by rw [mul_one]; exact h1
      _ ≤ C₁ ^ 2 * B z ^ 2 * (Real.exp κ * Real.exp (-κ * ‖z₀ - z‖)) := by gcongr
      _ = C₁ ^ 2 * Real.exp κ * (B z ^ 2 * Real.exp (-κ * ‖z₀ - z‖)) := by ring
  have hWab : ∀ z ∈ ball z₀ 1, W z ≤ 2 * a z + 2 * Real.exp (2 * κ) * b z := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hs : √(1 + ‖z - z₀‖ ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [norm_nonneg (z - z₀)]
    have hψz : ψ z = 2 * (φ z - L z) + 2 * (e * ‖z‖ ^ 2) := by
      simp only [hψ, sub_zero]; ring
    simp only [hW, ha, hb, hψz]
    exact sq_norm_sub_mul_exp_le (hTL z) (by positivity) hκ.le hs
  have haint : IntegrableOn a (ball z₀ 1) :=
    (hac.continuousOn.integrableOn_compact (isCompact_closedBall z₀ 1)).mono_set
      ball_subset_closedBall
  have h1 := setIntegral_mono_on ((hWc.continuousOn.integrableOn_compact
    (isCompact_closedBall z₀ 1)).mono_set ball_subset_closedBall)
    ((haint.const_mul 2).add (hbint.integrableOn.const_mul (2 * Real.exp (2 * κ))))
    measurableSet_ball hWab
  simp only [Pi.add_apply] at h1
  rw [integral_add (haint.const_mul 2) (hbint.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have h2 : ∫ z in ball z₀ 1, b z ≤ C₂ * C₁ ^ 2 * J :=
    (setIntegral_le_integral hbint (ae_of_all _ fun z ↦ by positivity)).trans hbJ
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.exp (2 * κ) by positivity)
  linarith

/-- The approximate solutions: the estimate with the additional weight `e‖z‖²`, with a constant
which does not depend on `e`. -/
private theorem exists_approx_extension (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ η > 0, ∀ c C₀ : ℝ, 0 < c → ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ L : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → IsRegularPair c M C₀ η T φ L →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ B : Cn n → ℝ, Measurable B → (∀ z, 0 ≤ B z) →
        BddAbove (range B) →
        (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
        ∀ e : ℝ, 0 < e → e ≤ 1 →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          ∀ z, (‖F z‖ * Real.exp (-(φ z + e * ‖z‖ ^ 2))) ^ 2 ≤
            C * ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖) := by
  obtain ⟨η, hη, H1⟩ := exists_patching n hε M
  obtain ⟨k, hk⟩ := exists_isCutoff n (r₁ := 1 / 2) (r₂ := 1) (by norm_num) (by norm_num)
  have hk0 : 0 < ∫ ζ, k ζ := hk.integral_pos (by norm_num)
  refine ⟨η, hη, fun c C₀ hc ↦ ?_⟩
  obtain ⟨C₁, _, H2⟩ := H1 c C₀
  obtain ⟨κ, C₂, hκ, hC₂, H3⟩ := exists_localized_solution n (c := 2 * c) (by positivity)
  set M' : ℝ := max M 0 + 1 with hM'
  set A : ℝ := Real.exp (2 * M') / (∫ ζ, k ζ) *
    (2 * (C₁ ^ 2 * Real.exp κ) + 2 * (Real.exp (2 * κ) * (C₂ * C₁ ^ 2))) with hA
  refine ⟨κ, A, hκ, by positivity,
    fun T φ L hT hflat hP f hf B hBm hB0 hBb hBf e he he1 ↦ ?_⟩
  obtain ⟨F₀, g, hF₀, hg, hF₀f, hF₀g, hF₀B, hgB⟩ := H2 T φ L hT hflat hP f hf B hB0 hBf
  obtain ⟨S, hS⟩ := hBb
  have hBS (z : Cn n) : B z ≤ S := hS (mem_range_self z)
  have ⟨hφ, hL⟩ := And.intro hP.contDiff_weight hP.contDiff_log
  set ψ : Cn n → ℝ := fun z ↦ 2 * (φ z - L z) + 2 * e * ‖z - 0‖ ^ 2 with hψ
  have hψd : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (hφ.sub hL)).add (contDiff_const.mul (contDiff_norm_sub_sq 0))
  have hψlevi := two_mul_le_levi_weight hφ hL he hP.le_sub
  -- the two weights
  have hexp (z : Cn n) : Real.exp (-ψ z) =
      Real.exp (L z - φ z) ^ 2 * Real.exp (-(2 * e) * ‖z‖ ^ 2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [hψ, sub_zero]; ring
  have hgψ (z : Cn n) : ‖g z‖ ^ 2 * Real.exp (-ψ z) ≤
      C₁ ^ 2 * B z ^ 2 * Real.exp (-(2 * e) * ‖z‖ ^ 2) := by
    rw [hexp, ← mul_assoc, ← mul_pow, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hgB z) 2)
      (Real.exp_pos _).le
  have hgint : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-ψ z)) := by
    refine ((integrable_exp_neg_mul_norm_sq (mul_pos two_pos he)).const_mul (C₁ ^ 2 * S ^ 2)).mono'
      ((hg.contDiff.continuous.norm.pow 2).mul
        (Real.continuous_exp.comp hψd.continuous.neg)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (hgψ z).trans ?_
    gcongr
    exacts [hB0 z, hBS z]
  obtain ⟨u, hu, hug, huint, hloc⟩ := H3 ψ hψd hψlevi g hg hgint
  set F : Cn n → ℂ := fun z ↦ F₀ z - T z * u z with hF
  have hF₀d : Differentiable ℝ F₀ := hF₀.differentiable (by simp)
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hFd : Differentiable ℂ F := by
    have hTd := hT.differentiable.restrictScalars ℝ
    refine differentiable_sub_of_conjWirtingerDeriv_eq hF₀d (hTd.mul hud) fun z ↦ ?_
    rw [hF₀g, conjWirtingerDeriv_fun_mul (hTd z) (hud z),
      (hT.differentiable z).conjWirtingerDeriv_eq_zero, hug]
    simp
  refine ⟨F, hFd, fun z hz ↦ ?_, fun z₀ ↦ ?_⟩
  · have : T z = 0 := hz
    simp [hF, this, hF₀f z hz]
  -- the local `L²` estimate
  set J := ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z₀ - ζ‖) with hJ
  have hJint := integrable_sq_mul_exp_neg_norm_sub hBm hB0 hBS hκ z₀
  have hbJ : ∫ z, ‖u z‖ ^ 2 * Real.exp (-ψ z) * Real.exp (-κ * √(1 + ‖z - z₀‖ ^ 2)) ≤
      C₂ * C₁ ^ 2 * J := by
    refine (hloc z₀).trans ?_
    rw [mul_assoc, hJ, ← integral_const_mul (C₁ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ by positivity)
      (hJint.const_mul _) (ae_of_all _ fun z ↦ ?_)
    simp only
    rw [← mul_assoc (C₁ ^ 2), norm_sub_rev z₀]
    refine mul_le_mul ((hgψ z).trans ?_) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
    · refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      nlinarith [norm_nonneg z]
    · have : ‖z - z₀‖ ≤ √(1 + ‖z - z₀‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith
  have hWJ := setIntegral_sub_mul_le hF₀.continuous hT.differentiable.continuous hu.continuous
    hφ.continuous hL.continuous hP.norm_le hκ he hF₀B z₀ hJint huint hbJ
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hφ 2
  have hφe : ContDiff ℝ 2 (fun z ↦ φ z + e * ‖z - 0‖ ^ 2) :=
    hφ2.add (contDiff_const.mul (contDiff_norm_sub_sq 0))
  have hlevi (x v : Cn n) : levi (fun z ↦ φ z + e * ‖z - 0‖ ^ 2) x v ≤ M' * ‖v‖ ^ 2 := by
    rw [levi_add_const_mul_norm_sub_sq hφ2.contDiffAt, hM', add_mul, one_mul]
    refine add_le_add ((hP.weight_mem x v).2.trans ?_) (mul_le_of_le_one_left (sq_nonneg _) he1)
    gcongr
    exact le_max_left _ _
  have hsub := sq_weighted_mul_integral_le hk hFd hφe (M := M') (by positivity) hlevi z₀
  simp only [sub_zero] at hsub
  rw [hA, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hk0, mul_assoc]
  exact hsub.trans (mul_le_mul_of_nonneg_left hWJ (Real.exp_pos _).le)

/-- Pointwise form of the interpolation theorem: the extension is controlled at `z` by the size of
`f` near `z`, with exponential decay. -/
theorem exists_extension_pointwise (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ η > 0, ∀ c C₀ : ℝ, 0 < c → ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ L : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → IsRegularPair c M C₀ η T φ L →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ B : Cn n → ℝ, Measurable B → (∀ z, 0 ≤ B z) →
        BddAbove (range B) →
        (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          ∀ z, (‖F z‖ * Real.exp (-φ z)) ^ 2 ≤
            C * ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖) := by
  obtain ⟨η, hη, H1⟩ := exists_approx_extension n hε M
  refine ⟨η, hη, fun c C₀ hc ↦ ?_⟩
  obtain ⟨κ, C, hκ, hC, H2⟩ := H1 c C₀ hc
  refine ⟨κ, C, hκ, hC, fun T φ L hT hflat hP f hf B hBm hB0 hBb hBf ↦ ?_⟩
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) with he
  have he0 (j : ℕ) : 0 < e j := by positivity
  have he1 (j : ℕ) : e j ≤ 1 := by
    rw [he]
    exact (div_le_one (by positivity)).2 (by simp)
  choose F hFd hFf hFb using fun j ↦
    H2 T φ L hT hflat hP f hf B hBm hB0 hBb hBf (e j) (he0 j) (he1 j)
  set J : Cn n → ℝ := fun z ↦ ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖)
  obtain ⟨S, hS⟩ := hBb
  have hJS (z : Cn n) : J z ≤ S ^ 2 * ∫ ζ : Cn n, Real.exp (-κ * ‖ζ‖) := by
    rw [← integral_sub_left_eq_self (fun ζ : Cn n ↦ Real.exp (-κ * ‖ζ‖)) volume z,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ by positivity)
      (((integrable_exp_neg_mul_norm (n := n) hκ).comp_sub_left z).const_mul _)
      (ae_of_all _ fun ζ ↦ ?_)
    simp only
    gcongr
    exacts [hB0 ζ, hS (mem_range_self ζ)]
  have hφc : Continuous φ := hP.contDiff_weight.continuous
  have hbdd : IsLocallyBoundedOn F univ := by
    refine isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    set R := √(C * (S ^ 2 * ∫ ζ : Cn n, Real.exp (-κ * ‖ζ‖)))
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
      (f := fun z : Cn n ↦ Real.exp (φ z + ‖z‖ ^ 2)) (by fun_prop)
    refine ⟨R * D, fun j z hz ↦ ?_⟩
    have h1 : ‖F j z‖ * Real.exp (-(φ z + e j * ‖z‖ ^ 2)) ≤ R :=
      Real.le_sqrt_of_sq_le ((hFb j z).trans (mul_le_mul_of_nonneg_left (hJS z) hC))
    have h2 : Real.exp (φ z + e j * ‖z‖ ^ 2) ≤ D := by
      refine le_trans ?_ ((Real.le_norm_self _).trans (hD z hz))
      exact Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (he1 j)))
    calc ‖F j z‖
        = ‖F j z‖ * Real.exp (-(φ z + e j * ‖z‖ ^ 2)) * Real.exp (φ z + e j * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ R * D := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
  obtain ⟨σ, G, hσ, hG, hlim⟩ := montel isOpen_univ (fun j ↦ (hFd j).differentiableOn) hbdd
  have hpt (z : Cn n) : Tendsto (fun j ↦ F (σ j) z) atTop (𝓝 (G z)) :=
    hlim.tendsto_at (mem_univ z)
  refine ⟨G, differentiableOn_univ.1 hG, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · exact tendsto_nhds_unique (hpt z) (by simp [hFf _ z hz])
  have he_lim : Tendsto (fun j ↦ e (σ j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have h3 : Tendsto (fun j ↦ (‖F (σ j) z‖ * Real.exp (-(φ z + e (σ j) * ‖z‖ ^ 2))) ^ 2) atTop
      (𝓝 ((‖G z‖ * Real.exp (-(φ z + 0 * ‖z‖ ^ 2))) ^ 2)) :=
    ((hpt z).norm.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.add (he_lim.mul_const _)).neg)).pow 2
  rw [zero_mul, add_zero] at h3
  exact le_of_tendsto' h3 fun j ↦ hFb (σ j) z

/-- The pointwise estimate of the extension against every admissible majorant `B` of `f`. -/
private def HasPointwiseExtension (κ C : ℝ) (T : Cn n → ℂ) (φ : Cn n → ℝ) (f : Cn n → ℂ) :
    Prop :=
  ∀ B : Cn n → ℝ, Measurable B → (∀ z, 0 ≤ B z) → BddAbove (range B) →
    (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
    ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
      ∀ z, (‖F z‖ * Real.exp (-φ z)) ^ 2 ≤ C * ∫ ζ, B ζ ^ 2 * Real.exp (-κ * ‖z - ζ‖)

/-- From the pointwise estimate to the norm estimate, `p = ∞`. -/
private theorem exists_top_norm_le (n : ℕ) (κ C : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (T : Cn n → ℂ) (φ : Cn n → ℝ) (f : Cn n → ℂ),
      traceNorm φ ⊤ T f < ⊤ → HasPointwiseExtension κ C T φ f →
      ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
        fockNorm φ ⊤ F ≤ D * traceNorm φ ⊤ T f := by
  set I := ∫ ζ : Cn n, Real.exp (-κ * ‖ζ‖) with hI
  refine ⟨ENNReal.ofReal √(C * I), ENNReal.ofReal_ne_top, fun T φ f hfin H ↦ ?_⟩
  set S := (traceNorm φ ⊤ T f).toReal
  have hfS : ∀ w ∈ zeroSet T, ‖f w‖ * Real.exp (-φ w) ≤ S := by
    intro w hw
    refine (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 ?_
    rw [traceNorm_top]
    exact le_iSup₂ (f := fun z (_ : z ∈ zeroSet T) ↦
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) w hw
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  obtain ⟨F, hF, hFf, hFb⟩ := H (fun _ ↦ S) measurable_const (fun _ ↦ hS0)
    (by simp)
    fun _ w hw ↦ hfS w hw.1
  refine ⟨F, hF, hFf, ?_⟩
  have h1 (z : Cn n) : ‖F z‖ * Real.exp (-φ z) ≤ √(C * I) * S := by
    have h2 := hFb z
    rw [integral_const_mul, integral_sub_left_eq_self (fun ζ : Cn n ↦ Real.exp (-κ * ‖ζ‖)) volume z,
      ← hI] at h2
    rw [← Real.sqrt_sq hS0, ← Real.sqrt_mul' _ (sq_nonneg S)]
    exact Real.le_sqrt_of_sq_le (h2.trans_eq (by ring))
  have h3 : traceNorm φ ⊤ T f = ENNReal.ofReal S := (ENNReal.ofReal_toReal hfin.ne).symm
  rw [h3, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), fockNorm_top]
  exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (h1 z)

/-- The integral of `aᵠ` over `W` against an exponential kernel centred at `z`. -/
private def decayIntegral (T : Cn n → ℂ) (a : Cn n → ℝ) (q κ : ℝ) (z : Cn n) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (a w ^ q * Real.exp (-κ * ‖w - z‖)) ∂area T

private theorem decayIntegral_le {T : Cn n → ℂ} {a : Cn n → ℝ} (ha0 : ∀ w, 0 ≤ a w) {q κ : ℝ}
    (hκ : 0 ≤ κ) (z : Cn n) :
    decayIntegral T a q κ z ≤ ∫⁻ w, ENNReal.ofReal (a w ^ q) ∂area T := by
  refine lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
  refine mul_le_of_le_one_right (Real.rpow_nonneg (ha0 w) _) (Real.exp_le_one_iff.2 ?_)
  have := norm_nonneg (w - z)
  nlinarith

private theorem toReal_decayIntegral_le {T : Cn n → ℂ} {a : Cn n → ℝ} (ha0 : ∀ w, 0 ≤ a w)
    {q κ : ℝ} (hκ : 0 ≤ κ) (htop : ∀ z, decayIntegral T a q κ z ≠ ⊤) (z ζ : Cn n) :
    (decayIntegral T a q κ z).toReal ≤
      Real.exp (κ * ‖z - ζ‖) * (decayIntegral T a q κ ζ).toReal := by
  have h1 : decayIntegral T a q κ z ≤
      ENNReal.ofReal (Real.exp (κ * ‖z - ζ‖)) * decayIntegral T a q κ ζ := by
    rw [decayIntegral, decayIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (ha0 w) _)
    have := norm_sub_le_norm_sub_add_norm_sub w z ζ
    nlinarith
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop ζ)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2

private theorem continuous_toReal_decayIntegral {T : Cn n → ℂ} {a : Cn n → ℝ}
    (ha0 : ∀ w, 0 ≤ a w) {q κ : ℝ} (hκ : 0 ≤ κ) (htop : ∀ z, decayIntegral T a q κ z ≠ ⊤) :
    Continuous fun z ↦ (decayIntegral T a q κ z).toReal := by
  set j : Cn n → ℝ := fun z ↦ (decayIntegral T a q κ z).toReal
  have hjj : ∀ z ζ, j z ≤ Real.exp (κ * ‖z - ζ‖) * j ζ := toReal_decayIntegral_le ha0 hκ htop
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hlim (s : ℝ) : Tendsto (fun x ↦ Real.exp (s * ‖x - z‖) * j z) (𝓝 z) (𝓝 (j z)) := by
    have : Continuous fun x ↦ Real.exp (s * ‖x - z‖) * j z := by fun_prop
    simpa using this.tendsto z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim (-κ)) (hlim κ) (fun x ↦ ?_)
    fun x ↦ hjj x z
  have h := mul_le_mul_of_nonneg_left (hjj z x) (Real.exp_pos (-κ * ‖x - z‖)).le
  rwa [← mul_assoc, ← Real.exp_add, norm_sub_rev z x, neg_mul, neg_add_cancel, Real.exp_zero,
    one_mul, ← neg_mul] at h

/-- Tonelli for `decayIntegral`. -/
private theorem lintegral_decayIntegral {T : Cn n → ℂ} [SFinite (area T)] {a : Cn n → ℝ}
    (ha0 : ∀ w, 0 ≤ a w) {q : ℝ} (κ : ℝ)
    (haq : AEMeasurable (fun w ↦ ENNReal.ofReal (a w ^ q)) (area T)) :
    ∫⁻ z, decayIntegral T a q κ z =
      (∫⁻ ζ : Cn n, ENNReal.ofReal (Real.exp (-κ * ‖ζ‖))) *
        ∫⁻ w, ENNReal.ofReal (a w ^ q) ∂area T := by
  have hm : AEMeasurable (Function.uncurry fun z w : Cn n ↦
      ENNReal.ofReal (a w ^ q) * ENNReal.ofReal (Real.exp (-κ * ‖w - z‖)))
      (volume.prod (area T)) :=
    haq.comp_snd.mul (by fun_prop : Measurable fun x : Cn n × Cn n ↦
      ENNReal.ofReal (Real.exp (-κ * ‖x.2 - x.1‖))).aemeasurable
  have hJ (z) : decayIntegral T a q κ z = ∫⁻ w, ENNReal.ofReal (a w ^ q) *
      ENNReal.ofReal (Real.exp (-κ * ‖w - z‖)) ∂area T :=
    lintegral_congr fun w ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 w) _)
  simp only [hJ]
  rw [lintegral_lintegral_swap hm, ← lintegral_const_mul'' _ haq]
  refine lintegral_congr fun w ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm,
    lintegral_sub_left_eq_self (fun ζ : Cn n ↦ ENNReal.ofReal (Real.exp (-κ * ‖ζ‖))) w]

/-- The sub-mean value inequality on `W` gives an admissible majorant in terms of
`decayIntegral`. -/
private theorem le_rpow_decayIntegral {T : Cn n → ℂ} {a : Cn n → ℝ} (ha0 : ∀ w, 0 ≤ a w)
    {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) {Cs : ℝ≥0} {w z : Cn n} (hw : w ∈ ball z 2)
    (htop : decayIntegral T a q κ z ≠ ⊤)
    (hs : ENNReal.ofReal (a w ^ q) ≤ Cs * ∫⁻ x in ball w 1, ENNReal.ofReal (a x ^ q) ∂area T) :
    a w ≤ (Cs * Real.exp (3 * κ) * (decayIntegral T a q κ z).toReal) ^ q⁻¹ := by
  have h1 : ∫⁻ x in ball w 1, ENNReal.ofReal (a x ^ q) ∂area T ≤
      ENNReal.ofReal (Real.exp (3 * κ)) * decayIntegral T a q κ z := by
    rw [decayIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_)
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (Real.rpow_nonneg (ha0 x) _) (Real.one_le_exp ?_)
    have h2 := dist_triangle x w z
    rw [mem_ball] at hx hw
    rw [dist_eq_norm x z] at h2
    nlinarith
  have hK0 : 0 ≤ (Cs : ℝ) * Real.exp (3 * κ) := by positivity
  have h4 := hs.trans (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hK0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 ENNReal.toReal_nonneg)] at h4
  have h5 := Real.rpow_le_rpow (Real.rpow_nonneg (ha0 w) _) h4 (inv_nonneg.2 hq.le)
  rwa [Real.rpow_rpow_inv (ha0 w) hq.ne'] at h5

/-- The `q`-th power of the extension, from the pointwise estimate with a slowly varying
majorant. -/
private theorem rpow_le_of_sq_le_integral {κ κ' C q K x : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hq : 0 < q) (hκ' : κ' ≤ κ * q / 4) (hK : 0 ≤ K) {j : Cn n → ℝ} (hj0 : ∀ z, 0 ≤ j z)
    (hjj : ∀ z ζ, j z ≤ Real.exp (κ' * ‖z - ζ‖) * j ζ) (hx : 0 ≤ x) (z : Cn n)
    (h : x ^ 2 ≤ C * ∫ ζ, ((K * j ζ) ^ q⁻¹) ^ 2 * Real.exp (-κ * ‖z - ζ‖)) :
    x ^ q ≤ (C * ∫ ζ : Cn n, Real.exp (-(κ / 2) * ‖ζ‖)) ^ (q / 2) * K * j z := by
  set I₂ := ∫ ζ : Cn n, Real.exp (-(κ / 2) * ‖ζ‖) with hI₂
  have hKj : 0 ≤ K * j z := mul_nonneg hK (hj0 z)
  have h1 : ∫ ζ, ((K * j ζ) ^ q⁻¹) ^ 2 * Real.exp (-κ * ‖z - ζ‖) ≤
      (K * j z) ^ (2 / q) * I₂ := by
    rw [hI₂, ← integral_sub_left_eq_self (fun ζ : Cn n ↦ Real.exp (-(κ / 2) * ‖ζ‖)) volume z,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ by positivity)
      (((integrable_exp_neg_mul_norm (n := n) (half_pos hκ)).comp_sub_left z).const_mul _)
      (ae_of_all _ fun ζ ↦ ?_)
    have h2 : ((K * j ζ) ^ q⁻¹) ^ 2 = (K * j ζ) ^ (2 / q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hK (hj0 ζ)), inv_mul_eq_div]
      norm_num
    have h3 : (K * j ζ) ^ (2 / q) ≤
        (K * j z) ^ (2 / q) * Real.exp (κ' * ‖z - ζ‖ * (2 / q)) := by
      rw [Real.exp_mul, ← Real.mul_rpow hKj (Real.exp_pos _).le]
      refine Real.rpow_le_rpow (mul_nonneg hK (hj0 ζ)) ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left (hjj ζ z) hK
      rw [norm_sub_rev] at this
      exact this.trans_eq (by ring)
    simp only
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hKj _)
    have h4 : κ' * (2 / q) ≤ κ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hq]
      linarith
    have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (z - ζ))
    linarith
  have h5 := h.trans (mul_le_mul_of_nonneg_left h1 hC)
  have h6 := Real.rpow_le_rpow (sq_nonneg _) h5 (show 0 ≤ q / 2 by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_left_comm,
    Real.mul_rpow (Real.rpow_nonneg hKj _) (by positivity), ← Real.rpow_mul hKj] at h6
  have e1 : ((2 : ℕ) : ℝ) * (q / 2) = q := by push_cast; ring
  have e2 : 2 / q * (q / 2) = 1 := by field_simp
  rw [e1, e2, Real.rpow_one] at h6
  exact h6.trans_eq (by ring)

/-- From the pointwise estimate to the norm estimate, `p < ∞`. -/
private theorem exists_lt_norm_le (n : ℕ) {ε M κ C : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hC : 0 ≤ C)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (T : Cn n → ℂ) (φ : Cn n → ℝ), IsDefining T → IsUniformlyFlat ε T →
      ContDiff ℝ 2 φ → (∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) → ∀ f : Cn n → ℂ,
      IsHolomorphicOn T f → traceNorm φ p T f < ⊤ → HasPointwiseExtension κ C T φ f →
      ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
        fockNorm φ p F ≤ D * traceNorm φ p T f := by
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp hp'
  set κ' := min (κ * q / 4) 1
  have hκ'0 : 0 < κ' := lt_min (by positivity) one_pos
  obtain ⟨Cs, hCs⟩ := trace_submean n (M := M) (p := q) hε hq0
  set K : ℝ := Cs * Real.exp (3 * κ')
  have hK0 : 0 ≤ K := by positivity
  set I₂ := ∫ ζ : Cn n, Real.exp (-(κ / 2) * ‖ζ‖)
  set I₃ := ∫⁻ ζ : Cn n, ENNReal.ofReal (Real.exp (-κ' * ‖ζ‖))
  have hI₃top : I₃ ≠ ⊤ := (integrable_exp_neg_mul_norm (n := n) hκ'0).lintegral_lt_top.ne
  set D : ℝ≥0∞ := ENNReal.ofReal ((C * I₂) ^ (q / 2) * K) * I₃ with hD
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₃top
  refine ⟨D ^ (1 / q), ENNReal.rpow_ne_top_of_nonneg (by positivity) hDtop,
    fun T φ hT hflat hφ hlevi f hf hfin H ↦ ?_⟩
  have := isLocallyFiniteMeasure_area hε hT hflat
  set a : Cn n → ℝ := fun w ↦ ‖f w‖ * Real.exp (-φ w)
  have ha0 (w) : 0 ≤ a w := by positivity
  set N := ∫⁻ w, ENNReal.ofReal (a w ^ q) ∂area T
  have hNt : traceNorm φ p T f ^ q = N := traceNorm_rpow hp hp' hT hf hφ.continuous
  have hNtop : N ≠ ⊤ := hNt ▸ ENNReal.rpow_ne_top_of_nonneg hq0.le hfin.ne
  have haq : AEMeasurable (fun w ↦ ENNReal.ofReal (a w ^ q)) (area T) :=
    ((hf.aestronglyMeasurable hT hφ.continuous).aemeasurable.pow_const q).ennreal_ofReal
  set J : Cn n → ℝ≥0∞ := decayIntegral T a q κ'
  have hJN (z) : J z ≤ N := decayIntegral_le ha0 hκ'0.le z
  have hJtop (z) : J z ≠ ⊤ := ((hJN z).trans_lt hNtop.lt_top).ne
  set j : Cn n → ℝ := fun z ↦ (J z).toReal
  have hj0 (z) : 0 ≤ j z := ENNReal.toReal_nonneg
  have hjj : ∀ z ζ, j z ≤ Real.exp (κ' * ‖z - ζ‖) * j ζ :=
    toReal_decayIntegral_le ha0 hκ'0.le hJtop
  have hjc : Continuous j := continuous_toReal_decayIntegral ha0 hκ'0.le hJtop
  set B : Cn n → ℝ := fun z ↦ (K * j z) ^ q⁻¹
  have hB0 (z) : 0 ≤ B z := Real.rpow_nonneg (mul_nonneg hK0 (hj0 z)) _
  have hBc : Continuous B :=
    (continuous_const.mul hjc).rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hq0.le)
  have hBb : BddAbove (range B) := by
    refine ⟨(K * N.toReal) ^ q⁻¹, forall_mem_range.2 fun z ↦ ?_⟩
    exact Real.rpow_le_rpow (mul_nonneg hK0 (hj0 z))
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hNtop (hJN z)) hK0) (inv_nonneg.2 hq0.le)
  have hBf : ∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, a w ≤ B z := fun z w hw ↦
    le_rpow_decayIntegral ha0 hq0 hκ'0.le hw.2 (hJtop z)
      (hCs T hT hflat φ hφ hlevi f hf w hw.1)
  obtain ⟨F, hF, hFf, hFb⟩ := H B hBc.measurable hB0 hBb hBf
  refine ⟨F, hF, hFf, ?_⟩
  have hFq (z : Cn n) : (‖F z‖ * Real.exp (-φ z)) ^ q ≤ (C * I₂) ^ (q / 2) * K * j z :=
    rpow_le_of_sq_le_integral hκ hC hq0 (min_le_left _ _) hK0 hj0 hjj (by positivity) z (hFb z)
  have hswap : ∫⁻ z, J z = I₃ * N := lintegral_decayIntegral ha0 κ' haq
  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one, hNt, fockNorm_rpow hp hp' hF.continuous hφ.continuous, hD, mul_assoc,
    ← hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  rw [← ENNReal.ofReal_toReal (hJtop z), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hFq z)

/-- **Theorem 1, quantitative form.** The density condition is needed at one scale `r` only, and
the norm of the extension is bounded by a constant depending only on the parameters. -/
theorem exists_extension (n : ℕ) {m M ε r c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ (φ : Cn n → ℝ) (T : Cn n → ℂ), IsWeight m M φ → IsDefining T →
      IsUniformlyFlat ε T →
      (∀ z v, leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
        ENNReal.ofReal (1 - c) * leviMass φ z r v) →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → traceNorm φ p T f < ⊤ →
        ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
          fockNorm φ p F ≤ C * traceNorm φ p T f := by
  obtain ⟨c', M', C₁, hc', H⟩ := exists_isRegularPair n (m := m) (M := M) hε hr hc
  obtain ⟨η, hη, H2⟩ := exists_extension_pointwise n hε M'
  obtain ⟨C₀, H3⟩ := H η hη
  obtain ⟨κ, C, hκ, hC, H4⟩ := H2 c' C₀ hc'
  obtain ⟨D, hDtop, hD⟩ : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (T : Cn n → ℂ) (φ : Cn n → ℝ),
      IsDefining T → IsUniformlyFlat ε T → ContDiff ℝ 2 φ →
      (∀ z v, levi φ z v ≤ M' * ‖v‖ ^ 2) → ∀ f : Cn n → ℂ, IsHolomorphicOn T f →
      traceNorm φ p T f < ⊤ → HasPointwiseExtension κ C T φ f →
      ∃ F : Cn n → ℂ, Differentiable ℂ F ∧ (∀ z ∈ zeroSet T, F z = f z) ∧
        fockNorm φ p F ≤ D * traceNorm φ p T f := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · obtain ⟨D, hD, h⟩ := exists_top_norm_le n κ C
      exact ⟨D, hD, fun T φ _ _ _ _ f _ hfin hP ↦ h T φ f hfin hP⟩
    · exact exists_lt_norm_le n hε hκ hC hp hp'
  set E := ENNReal.ofReal (Real.exp C₁)
  have htop : E * D * E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDtop) ENNReal.ofReal_ne_top
  refine ⟨(E * D * E).toNNReal, fun φ T hφ hT hflat hdens f hf hfin ↦ ?_⟩
  obtain ⟨φ', L, hP, hφφ⟩ := H3 φ T hφ hT hflat hdens
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hφ'c : Continuous φ' := hP.contDiff_weight.continuous
  have htr : traceNorm φ' p T f ≤ E * traceNorm φ p T f :=
    traceNorm_le_of_abs_sub_le hφ'c hφ.continuous hφφ hT hf p
  obtain ⟨F, hF, hFf, hFn⟩ := hD T φ' hT hflat (hP.contDiff_weight.of_le h2)
    (fun z v ↦ (hP.weight_mem z v).2) f hf
    (htr.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
    (H4 T φ' L hT hflat hP f hf)
  refine ⟨F, hF, hFf, ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  have hfo : fockNorm φ p F ≤ E * fockNorm φ' p F :=
    fockNorm_le_of_abs_sub_le hφ.continuous hφ'c (fun z ↦ abs_sub_comm (φ z) _ ▸ hφφ z)
      hF.continuous p
  calc fockNorm φ p F ≤ E * (D * (E * traceNorm φ p T f)) :=
        hfo.trans (mul_le_mul_right (hFn.trans (mul_le_mul_right htr _)) _)
    _ = E * D * E * traceNorm φ p T f := by ring

/-- The mass in the direction `0` vanishes. -/
theorem leviMass_zero (u : Cn n → ℝ) (z : Cn n) (r : ℝ) : leviMass u z r 0 = 0 := by
  simp [leviMass, levi]

/-- **Theorem 1** (p. 81). A uniformly flat hypersurface with `D⁺(W) < 1` is an interpolation
hypersurface, for all `0 < p ≤ ∞`. -/
theorem theorem1 {m M ε : ℝ} {φ : Cn n → ℝ} {T : Cn n → ℂ} (hφ : IsWeight m M φ)
    (hT : IsDefining T) (hW : IsUniformlyFlat ε T) (hD : upperDensity φ T < 1) {p : ℝ≥0∞}
    (hp : p ≠ 0) : IsInterpolating φ p T := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hD
  have h1 := eventually_lt_of_limsup_lt hb1
  obtain ⟨r, hr, hr0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hbt : b ≠ ⊤ := (hb2.trans ENNReal.one_lt_top).ne
  have hb' : b.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hbt ENNReal.one_ne_top).2 hb2; simpa using this
  obtain ⟨C, hC⟩ := exists_extension n (m := m) (M := M) hW.pos hr0 (sub_pos.2 hb') hp
  intro f hf hfin
  obtain ⟨F, hF, hFf, hFn⟩ := hC φ T hφ hT hW (by
    intro z v
    rw [sub_sub_cancel, ENNReal.ofReal_toReal hbt]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [leviMass_zero]
    have hm := hφ.leviMass_mem z v r
    have hpos : leviMass φ z r v ≠ 0 := by
      refine (lt_of_lt_of_le ?_ hm.1).ne'
      have := norm_pos_iff.2 hv
      have := hφ.pos
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (measure_ball_pos _ _ hr0).ne'
    have hfi : leviMass φ z r v ≠ ⊤ := hφ.leviMass_ne_top z v r
    have : leviMass (fun x ↦ Real.log ‖T x‖) z r v / leviMass φ z r v ≤ b := by
      refine le_trans ?_ hr.le
      refine le_trans ?_ (le_iSup _ z)
      exact le_iSup₂ (f := fun (v : Cn n) (_ : v ≠ 0) ↦
        leviMass (fun x ↦ Real.log ‖T x‖) z r v / leviMass φ z r v) v hv
    exact (ENNReal.div_le_iff hpos hfi).1 this) f hf hfin
  exact ⟨F, ⟨hF, hFn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)⟩, hFf⟩

end FH

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Defs

/-!
# The incomplete gamma function (Section 3 and the appendix)

Lemma 2.1, Proposition 3.1 and the zero order asymptotics of `Γ(n + 1, n + √n τ) / n!`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### Lemma 2.1 -/

/-- `(c + t)ᵏ e^{-t} → 0` as `t → ∞`. -/
private lemma tendsto_add_pow_mul_exp_neg (c : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ (c + t) ^ k * Real.exp (-t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_atTop_add_const_left atTop c tendsto_id)).mul_const (Real.exp c)
  rw [zero_mul] at h
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply, id_eq]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `(c + t)ᵏ e^{-t}` is integrable on every half-line. -/
private lemma integrableOn_add_pow_mul_exp_neg (c a : ℝ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (c + t) ^ k * Real.exp (-t)) (Ioi a) := by
  refine integrable_of_isBigO_exp_neg (b := 1 / 2) (by norm_num) (by fun_prop) ?_
  have h : Tendsto (fun t : ℝ ↦ 2 ^ k * ((c / 2 + t / 2) ^ k * Real.exp (-(t / 2))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_add_pow_mul_exp_neg (c / 2) k).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul ((2 : ℝ) ^ k)
  refine ((h.isBigO_one ℝ).mul
    (Asymptotics.isBigO_refl (fun t : ℝ ↦ Real.exp (-(1 / 2) * t)) atTop)).congr
    (fun t ↦ ?_) (fun t ↦ one_mul _)
  have h1 : (2 : ℝ) ^ k * (c / 2 + t / 2) ^ k = (c + t) ^ k := by
    rw [← mul_pow]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(1 / 2) * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← h1, ← h2]
  ring

/-- The integrand of the incomplete gamma function is integrable on every half-line. -/
private lemma integrableOn_pow_mul_exp_neg (a : ℝ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Ioi a) := by
  simpa using integrableOn_add_pow_mul_exp_neg 0 a k

/-- Translation of an integral over a half-line. -/
private lemma setIntegral_Ioi_comp_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c a : ℝ) : ∫ t in Ioi a, f (c + t) = ∫ t in Ioi (c + a), f t := by
  have h := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) f (Ioi (c + a))
  rwa [preimage_const_add_Ioi, add_sub_cancel_left] at h

/-- The derivative of `e^{-z} ∑_{k ≤ n} zᵏ / k!` is `-e^{-z} zⁿ / n!`. -/
private lemma hasDerivAt_exp_neg_mul_sum (n : ℕ) (z : ℂ) :
    HasDerivAt (fun z : ℂ ↦ Complex.exp (-z) * ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial)
      (-(Complex.exp (-z) * (z ^ n / n.factorial))) z := by
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (-Complex.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).cexp
  induction n with
  | zero => simpa using hexp
  | succ n ih =>
    have hterm := hexp.mul ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ))
    refine ((ih.add hterm).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.mul_apply]
      rw [Finset.sum_range_succ _ (n + 1), mul_add]
    · have h0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- The formula for `Γ(n + 1, ζ)` in the complex plane. -/
theorem incGammaC_eq (n : ℕ) (ζ : ℂ) :
    incGammaC n ζ =
      n.factorial * Complex.exp (-ζ) * ∑ k ∈ Finset.range (n + 1), ζ ^ k / k.factorial := by
  set F : ℂ → ℂ := fun z ↦
    -(n.factorial * (Complex.exp (-z) * ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial)) with hF
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ F (ζ + s))
      ((ζ + t) ^ n * Complex.exp (-(ζ + t))) t := by
    intro t
    have h := ((hasDerivAt_exp_neg_mul_sum n (ζ + t)).const_mul (n.factorial : ℂ)).neg
    have h' := HasDerivAt.comp_const_add ζ (t : ℂ) (f := F) h
    refine h'.comp_ofReal.congr_deriv ?_
    have h0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    field_simp
  have hnorm : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ‖(ζ + t) ^ k * Complex.exp (-(ζ + t))‖ ≤
      Real.exp (-ζ.re) * ((‖ζ‖ + t) ^ k * Real.exp (-t)) := by
    intro k t ht
    have h1 : ‖ζ + t‖ ≤ ‖ζ‖ + t := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ht]
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      neg_add, Real.exp_add]
    calc ‖ζ + t‖ ^ k * (Real.exp (-ζ.re) * Real.exp (-t))
        ≤ (‖ζ‖ + t) ^ k * (Real.exp (-ζ.re) * Real.exp (-t)) := by gcongr
      _ = _ := by ring
  have hint : IntegrableOn (fun t : ℝ ↦ (ζ + t) ^ n * Complex.exp (-(ζ + t))) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_add_pow_mul_exp_neg ‖ζ‖ 0 n).const_mul
      (Real.exp (-ζ.re))) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm n t (le_of_lt ht)
  have hzero : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ (ζ + t) ^ k * Complex.exp (-(ζ + t))) atTop (𝓝 0) := by
    intro k
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_add_pow_mul_exp_neg ‖ζ‖ k).const_mul (Real.exp (-ζ.re)))
    filter_upwards [eventually_ge_atTop 0] with t ht using hnorm k t ht
  have hlim : Tendsto (fun s : ℝ ↦ F (ζ + s)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ -((n.factorial : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (ζ + t) ^ k * Complex.exp (-(ζ + t)) / k.factorial)) atTop (𝓝 0) := by
      simpa using ((tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
        (hzero k).div_const (k.factorial : ℂ)).const_mul (n.factorial : ℂ)).neg
    refine h.congr fun t ↦ ?_
    simp only [hF]
    rw [Finset.mul_sum (s := Finset.range (n + 1)) (a := Complex.exp (-(ζ + t)))]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [incGammaC, integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint hlim]
  simp only [hF, Complex.ofReal_zero, add_zero]
  ring

/-- `incGammaC` extends `incGamma`. -/
theorem incGammaC_ofReal (n : ℕ) (x : ℝ) : incGammaC n x = incGamma n x := by
  have h := setIntegral_Ioi_comp_add_left (fun t : ℝ ↦ t ^ n * Real.exp (-t)) x 0
  rw [add_zero] at h
  rw [incGamma, ← h, incGammaC, ← integral_complex_ofReal]
  push_cast
  rfl

/-- `Γ(n + 1, x) = n! e^{-x} ∑_{k ≤ n} xᵏ / k!`. -/
theorem incGamma_eq (n : ℕ) (x : ℝ) :
    incGamma n x =
      n.factorial * Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial := by
  have h := incGammaC_eq n x
  rw [incGammaC_ofReal] at h
  exact_mod_cast h

/-- **Lemma 2.1.** `kₙ(z, w) = e^{π z w̄} Γ(n + 1, π z w̄) / n!`. -/
theorem lemma2_1 (n : ℕ) (z w : ℂ) :
    fockKernelN n z w =
      Complex.exp (Real.pi * z * conj w) * (incGammaC n (Real.pi * z * conj w) / n.factorial) := by
  rw [incGammaC_eq, fockKernelN, mul_assoc (n.factorial : ℂ), mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.2 n.factorial_ne_zero), ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

/-- **Lemma 2.1** on the diagonal: `kₙ(z, z) = e^{π|z|²} Γ(n + 1, π|z|²) / n!`. -/
theorem lemma2_1_diag (n : ℕ) (z : ℂ) :
    fockKernelN n z z = (Real.exp (Real.pi * ‖z‖ ^ 2) *
      (incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial) : ℝ) := by
  have h : (Real.pi : ℂ) * z * conj z = (Real.pi * ‖z‖ ^ 2 : ℝ) := by
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    ring
  rw [lemma2_1, h, incGammaC_ofReal]
  push_cast
  ring

/-! ### Elementary properties -/

/-- `γ(n + 1, x) + Γ(n + 1, x) = n!`. -/
theorem lowerGamma_add_incGamma (n : ℕ) (x : ℝ) : lowerGamma n x + incGamma n x = n.factorial := by
  have h0 : incGamma n 0 = n.factorial := by
    simp [incGamma_eq, Finset.sum_range_succ', zero_pow]
  rw [← h0, lowerGamma, incGamma, incGamma]
  exact intervalIntegral.integral_interval_add_Ioi (integrableOn_pow_mul_exp_neg 0 n)
    (integrableOn_pow_mul_exp_neg x n)

/-- `Γ(n + 1, x) > 0` for `x ≥ 0`. -/
theorem incGamma_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < incGamma n x := by
  rw [incGamma_eq]
  have h : 0 < ∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial :=
    Finset.sum_pos' (fun k _ ↦ by positivity) ⟨0, by simp, by simp⟩
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

/-- `Γ(n + 1, x) ≤ n!` for `x ≥ 0`. -/
theorem incGamma_le_factorial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : incGamma n x ≤ n.factorial := by
  rw [incGamma_eq, mul_assoc]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `x ↦ Γ(n + 1, x)` is decreasing on `[0, ∞)`. -/
theorem incGamma_antitoneOn (n : ℕ) : AntitoneOn (incGamma n) (Ici 0) := by
  intro x hx y _ hxy
  refine setIntegral_mono_set (integrableOn_pow_mul_exp_neg x n) ?_
    (Eventually.of_forall (Ioi_subset_Ioi hxy))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have : (0 : ℝ) ≤ t := le_trans hx (le_of_lt ht)
  exact mul_nonneg (pow_nonneg this _) (Real.exp_pos _).le

/-- `x^{n-N} Γ(N + 1, x) ≤ Γ(n + 1, x)`, used in the proof of Theorem 5.1. -/
theorem pow_mul_incGamma_le {N n : ℕ} (h : N ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (n - N) * incGamma N x ≤ incGamma n x := by
  rw [incGamma, incGamma, ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_pow_mul_exp_neg x N).const_mul _)
    (integrableOn_pow_mul_exp_neg x n) measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := hx.trans (le_of_lt ht)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc x ^ (n - N) * t ^ N ≤ t ^ (n - N) * t ^ N := by
        gcongr
        exact le_of_lt ht
    _ = t ^ n := by rw [← pow_add, Nat.sub_add_cancel h]

/-- `Γ(n + 1, x) → 0` as `x → ∞`. -/
theorem tendsto_incGamma_atTop (n : ℕ) : Tendsto (incGamma n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
      x ^ k * Real.exp (-x) / k.factorial) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ)).const_mul
        (n.factorial : ℝ)
  refine h.congr fun x ↦ ?_
  rw [incGamma_eq, mul_assoc, Finset.mul_sum (s := Finset.range (n + 1)) (a := Real.exp (-x))]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Stirling's inequality `n! ≤ e √n (n/e)ⁿ` of the appendix. -/
theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : Stirling.stirlingSeq (m + 1) ≤ Real.exp 1 / √2 := by
    rw [← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  field_simp

/-- `k ↦ Γ(k + 1, x) / k!` is increasing, so that `k ↦ γ(k + 1, x) / k!` is decreasing. -/
theorem incGamma_div_factorial_monotone {x : ℝ} (hx : 0 ≤ x) :
    Monotone fun k : ℕ ↦ incGamma k x / k.factorial := by
  have h : ∀ k : ℕ, incGamma k x / k.factorial =
      Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / j.factorial := by
    intro k
    rw [incGamma_eq, mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [h, h, Finset.sum_range_succ _ (k + 1)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le

/-- The derivative of `Γ(n + 1, ζ)` is `-ζⁿ e^{-ζ}`. -/
theorem hasDerivAt_incGammaC (n : ℕ) (ζ : ℂ) :
    HasDerivAt (incGammaC n) (-(ζ ^ n * Complex.exp (-ζ))) ζ := by
  have h0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h := (hasDerivAt_exp_neg_mul_sum n ζ).const_mul (n.factorial : ℂ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [incGammaC_eq, mul_assoc]
  · field_simp

/-! ### Proposition 3.1 -/

/-- The complementary error function is positive. -/
theorem erfc_pos (y : ℝ) : 0 < erfc y := by
  have h : 0 < ∫ t in Ioi y, Real.exp (-t ^ 2) := by
    have hint : Integrable fun t : ℝ ↦ Real.exp (-t ^ 2) := by
      simpa using integrable_exp_neg_mul_sq one_pos
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t ↦ (Real.exp_pos _).le) hint.integrableOn]
    have hs : Function.support (fun t : ℝ ↦ Real.exp (-t ^ 2)) = univ :=
      Function.support_eq_univ fun t ↦ (Real.exp_pos _).ne'
    simp [hs]
  rw [erfc]
  have := Real.pi_pos
  positivity

/-- `log (1 - a) ≤ -a - a² / 2` for `0 ≤ a < 1`. -/
private lemma log_one_sub_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Real.log (1 - a) ≤ -a - a ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := a) (by rwa [abs_of_nonneg ha])
  have h2 := sum_le_hasSum (Finset.range 2) (fun k _ ↦ by positivity) h
  norm_num [Finset.sum_range_succ] at h2
  linarith

/-- `log (1 + u) ≤ u - u² / 6` for `0 ≤ u ≤ 1`. -/
private lemma log_one_add_le_sq {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.log (1 + u) ≤ u - u ^ 2 / 6 := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hw : 0 ≤ u - u ^ 2 / 6 := by nlinarith
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hw)
  have h3 : 0 ≤ u ^ 2 * (1 - u / 2) := mul_nonneg (sq_nonneg u) (by linarith)
  nlinarith [sq_nonneg (u ^ 2)]

/-- `log (1 + u) ≤ u log 2` for `u ≥ 1`. -/
private lemma log_one_add_le_mul_log_two {u : ℝ} (hu : 1 ≤ u) :
    Real.log (1 + u) ≤ u * Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (x := (1 + u) / 2) (by linarith)
  rw [Real.log_div (by linarith) two_ne_zero] at h
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- The majorant used in the dominated convergence. -/
private lemma one_add_div_pow_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < 1 + v / √n) :
    (1 + v / √n) ^ n * Real.exp (-(√n * v)) ≤
      Real.exp (-(1 / 6) * v ^ 2) + Real.exp (-(1 - Real.log 2) * |v|) := by
  have hs : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hs2 : √n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  obtain ⟨u, hu⟩ : ∃ u, u = v / √n := ⟨_, rfl⟩
  have hvu : v = √n * u := by rw [hu]; field_simp
  rw [← hu] at hv ⊢
  have hsv : √n * v = n * u := by rw [hvu, ← mul_assoc, ← sq, hs2]
  have hv2 : v ^ 2 = n * u ^ 2 := by rw [hvu, mul_pow, hs2]
  have hg : (1 + u) ^ n * Real.exp (-(√n * v)) = Real.exp (n * (Real.log (1 + u) - u)) := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hv, hsv]
  rw [hg]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total u 0 with h0 | h0
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have h := log_one_sub_le (a := -u) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at h
    nlinarith [mul_le_mul_of_nonneg_left h hn0, mul_nonneg hn0 (sq_nonneg u)]
  rcases le_total u 1 with h1 | h1
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left (log_one_add_le_sq h0 h1) hn0]
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    have hv0 : 0 ≤ v := by rw [hvu]; positivity
    have hl : 0 ≤ 1 - Real.log 2 := by
      have := Real.log_two_lt_d9
      linarith
    have huv : v ≤ n * u := hsv ▸ le_mul_of_one_le_left hv0 hs
    rw [abs_of_nonneg hv0]
    nlinarith [mul_le_mul_of_nonneg_left (log_one_add_le_mul_log_two h1) hn0,
      mul_le_mul_of_nonneg_left huv hl]

/-- The pointwise limit `(1 + v/√n)ⁿ e^{-√n v} → e^{-v²/2}`. -/
private lemma tendsto_one_add_div_pow_mul_exp (v : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + v / √n) ^ n * Real.exp (-(√n * v))) atTop
      (𝓝 (Real.exp (-(1 / 2) * v ^ 2))) := by
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ ↦ v / √n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hsmall : ∀ᶠ n : ℕ in atTop, |v / √n| < 1 := by
    have := hu.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const one_pos
  have hexp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log (1 + v / √n) - v / √n)) atTop
      (𝓝 (-(1 / 2) * v ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n : ℕ ↦ v ^ 2 * (|v / √n| / (1 - |v / √n|))) atTop (𝓝 0) := by
      have := (hu.abs.div (hu.abs.const_sub 1) (by simp)).const_mul (v ^ 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    have h := Real.abs_log_sub_add_sum_range_le (x := -(v / √n)) (by rwa [abs_neg]) 2
    rw [abs_neg, sub_neg_eq_add] at h
    obtain ⟨u, hudef⟩ : ∃ u, u = v / √n := ⟨_, rfl⟩
    rw [← hudef] at h hn ⊢
    have hv2 : v ^ 2 = n * u ^ 2 := by
      have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
      rw [hudef, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
    have hsum : ∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1) = -u + u ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at h
    have heq : n * (Real.log (1 + u) - u) - -(1 / 2) * v ^ 2 =
        n * (-u + u ^ 2 / 2 + Real.log (1 + u)) := by rw [hv2]; ring
    rw [heq, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq ?_
    rw [hv2, pow_succ, sq_abs]
    ring
  refine ((Real.continuous_exp.tendsto _).comp hexp).congr' ?_
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
  have h1 : 0 < 1 + v / √n := by linarith [(abs_lt.1 hn).1]
  have hsv : √n * v = n * (v / √n) := by
    have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
  rw [Function.comp_apply, mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul,
    Real.exp_log h1, hsv]

/-- The substitution `t = n + √n v` in `Γ(n + 1, n + √n τ)`. -/
private lemma incGamma_add_sqrt_mul {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    incGamma n (n + √n * τ) = √n * (n : ℝ) ^ n * Real.exp (-n) *
      ∫ v in Ioi τ, (1 + v / √n) ^ n * Real.exp (-(√n * v)) := by
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ (n + y) ^ n * Real.exp (-(n + y))) τ hs
  rw [setIntegral_Ioi_comp_add_left (fun t : ℝ ↦ t ^ n * Real.exp (-t)), smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ hs.ne'] at h1
  rw [incGamma, ← h1, mul_assoc, mul_assoc, ← integral_const_mul (Real.exp (-n)),
    ← integral_const_mul ((n : ℝ) ^ n)]
  congr 2 with v
  have h2 : (n : ℝ) + √n * v = n * (1 + v / √n) := by
    have h3 : √n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp
    linear_combination v * h3
  rw [neg_add, Real.exp_add, h2, mul_pow]
  ring

/-- `√n nⁿ e^{-n} / n! → 1 / √(2π)`. -/
private lemma tendsto_sqrt_mul_pow_div_factorial :
    Tendsto (fun n : ℕ ↦ √n * (n : ℝ) ^ n * Real.exp (-n) / n.factorial) atTop
      (𝓝 (1 / (√2 * √Real.pi))) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul √2).inv₀
    (by have := Real.pi_pos; positivity)
  rw [one_div]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h3 : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-n) := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  rw [Stirling.stirlingSeq, h3, Real.sqrt_mul zero_le_two]
  field_simp

/-- The Gaussian tail in terms of `erfc`. -/
private lemma integral_Ioi_exp_neg_half_sq (τ : ℝ) :
    ∫ v in Ioi τ, Real.exp (-(1 / 2) * v ^ 2) = √2 * ∫ s in Ioi (τ / √2), Real.exp (-s ^ 2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h := integral_comp_mul_left_Ioi (fun s : ℝ ↦ Real.exp (-s ^ 2)) τ (inv_pos.2 h2)
  rw [inv_inv, smul_eq_mul, inv_mul_eq_div (√2) τ] at h
  rw [← h]
  congr 1 with v
  rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  ring_nf

/-- The zero order term of the asymptotic expansion (9): `Γ(n + 1, n + √n τ) / n!` tends to
`erfc(τ/√2) / 2`. -/
theorem tendsto_incGamma_div_factorial (τ : ℝ) :
    Tendsto (fun n : ℕ ↦ incGamma n (n + √n * τ) / n.factorial) atTop
      (𝓝 (erfc (τ / √2) / 2)) := by
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ∀ v ∈ Ioi τ, 0 < 1 + v / √n := by
    filter_upwards [eventually_ge_atTop 1, hs.eventually_gt_atTop (-τ)] with n hn hτ
    refine ⟨hn, fun v hv ↦ ?_⟩
    have h0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h1 : -1 < v / √n := by
      rw [lt_div_iff₀ h0]
      linarith [mem_Ioi.1 hv]
    linarith
  have hmaj : IntegrableOn (fun v : ℝ ↦ Real.exp (-(1 / 6) * v ^ 2) +
      Real.exp (-(1 - Real.log 2) * |v|)) (Ioi τ) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)).integrableOn.add ?_
    refine integrable_of_isBigO_exp_neg (b := 1 - Real.log 2) ?_ (by fun_prop) ?_
    · have := Real.log_two_lt_d9
      linarith
    · refine (Asymptotics.isBigO_refl _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 0] with v hv
      rw [abs_of_nonneg hv]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ v in Ioi τ, (1 + v / √n) ^ n * Real.exp (-(√n * v))) atTop
      (𝓝 (∫ v in Ioi τ, Real.exp (-(1 / 2) * v ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n ↦ by fun_prop) ?_ hmaj
      (Eventually.of_forall fun v ↦ tendsto_one_add_div_pow_mul_exp v)
    filter_upwards [hpos] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hn.2 v hv).le _) (Real.exp_pos _).le)]
    exact one_add_div_pow_mul_exp_le hn.1 (hn.2 v hv)
  have h := tendsto_sqrt_mul_pow_div_factorial.mul hlim
  have heq : 1 / (√2 * √Real.pi) * ∫ v in Ioi τ, Real.exp (-(1 / 2) * v ^ 2) =
      erfc (τ / √2) / 2 := by
    have : (0 : ℝ) < √2 := by positivity
    have : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [integral_Ioi_exp_neg_half_sq, erfc]
    field_simp
  rw [heq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [incGamma_add_sqrt_mul hn]
  ring

/-- `erfc y → 0` as `y → ∞`. -/
private lemma tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ ↦ 2 / √Real.pi * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 / √Real.pi)
  refine squeeze_zero' (Eventually.of_forall fun y ↦ (erfc_pos y).le) ?_ h
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [erfc, ← integral_exp_neg_Ioi y]
  have hint : Integrable fun t : ℝ ↦ Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hint' : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi y) := by
    simpa using integrableOn_pow_mul_exp_neg y 0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on hint.integrableOn hint' measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 ≤ t := hy.trans (le_of_lt ht)
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **Proposition 3.1 (i).** -/
theorem proposition3_1_i {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ τ ≥ τ₀,
      incGamma n (n + √n * τ) / n.factorial < ε := by
  have h : Tendsto (fun τ : ℝ ↦ erfc (τ / √2) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_erfc_atTop.comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < √2))).div_const 2
  obtain ⟨τ₀, h1, h2⟩ := ((h.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_incGamma_div_factorial τ₀).eventually_lt_const h1)
  refine ⟨τ₀, h2, n₀, fun n hn τ hτ ↦ lt_of_le_of_lt ?_ (hn₀ n hn)⟩
  have h0 : 0 ≤ (n : ℝ) + √n * τ₀ := by positivity
  have hle : (n : ℝ) + √n * τ₀ ≤ n + √n * τ := by gcongr
  exact div_le_div_of_nonneg_right
    (incGamma_antitoneOn n h0 (h0.trans hle) hle) (Nat.cast_nonneg _)

/-- **Proposition 3.1 (ii)**, with the constant `C(τ) = erfc(τ/√2) / 4`. -/
theorem proposition3_1_ii (τ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, erfc (τ / √2) / 4 ≤ incGamma n (n + √n * τ) / n.factorial := by
  have h := erfc_pos (τ / √2)
  exact eventually_atTop.1 ((tendsto_incGamma_div_factorial τ).eventually_const_le
    (by linarith : erfc (τ / √2) / 4 < erfc (τ / √2) / 2))

/-- `γ(n + 1, n - √n τ) ≤ nⁿ⁺¹ e^{-n} n^{-1/2} ∫_τ^∞ e^{-v²/2} dv`. -/
private lemma lowerGamma_sub_sqrt_le {n : ℕ} (hn0 : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hn : τ ≤ √n) :
    lowerGamma n (n - √n * τ) ≤ n * ((n : ℝ) ^ n * Real.exp (-n)) *
      ((√n)⁻¹ * ∫ v in Ioi τ, Real.exp (-(1 / 2) * v ^ 2)) := by
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hs2 : √n * √n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set a : ℝ := τ / √n with ha
  have ha1 : a ≤ 1 := (div_le_one hs).2 hn
  have ha0 : 0 ≤ a := by positivity
  have hsub := intervalIntegral.integral_comp_sub_mul
    (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (a := a) (b := 1) hn' n
  have h1 : (n : ℝ) - n * 1 = 0 := by ring
  have h2 : (n : ℝ) - n * a = n - √n * τ := by
    rw [ha]
    field_simp
    linear_combination τ * hs2
  rw [h1, h2, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hn'] at hsub
  rw [lowerGamma, ← hsub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hpt : ∀ u ∈ Icc a 1, (n - n * u : ℝ) ^ n * Real.exp (-(n - n * u)) ≤
      ((n : ℝ) ^ n * Real.exp (-n)) * Real.exp (-(1 / 2) * (√n * u) ^ 2) := by
    intro u hu
    have hu0 : 0 ≤ u := ha0.trans hu.1
    have hkey : (1 - u) * Real.exp u ≤ Real.exp (-(u ^ 2 / 2)) := by
      rcases hu.2.lt_or_eq with h | h
      · have := log_one_sub_le hu0 h
        rw [Real.log_le_iff_le_exp (by linarith)] at this
        refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
      · rw [h, sub_self, zero_mul]
        exact (Real.exp_pos _).le
    have h3 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hu.2) (Real.exp_pos _).le) hkey n
    have h4 : (n - n * u : ℝ) ^ n * Real.exp (-(n - n * u)) =
        ((n : ℝ) ^ n * Real.exp (-n)) * ((1 - u) * Real.exp u) ^ n := by
      rw [← mul_one_sub, mul_pow, mul_pow, ← Real.exp_natCast_mul, mul_assoc,
        mul_assoc ((n : ℝ) ^ n), mul_left_comm (Real.exp (-n)), ← Real.exp_add]
      congr 3
      ring
    have h5 : Real.exp (-(u ^ 2 / 2)) ^ n = Real.exp (-(1 / 2) * (√n * u) ^ 2) := by
      rw [← Real.exp_natCast_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      congr 1
      ring
    rw [h4, ← h5]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (intervalIntegral.integral_mono_on ha1
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun v ↦ Real.exp (-(1 / 2) * v ^ 2)) hs.ne',
    smul_eq_mul]
  have h6 : √n * a = τ := by rw [ha]; field_simp
  rw [h6, mul_one, intervalIntegral.integral_of_le hn]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    (Eventually.of_forall fun v ↦ (Real.exp_pos _).le) (Eventually.of_forall Ioc_subset_Ioi_self)

/-- `∫_τ^∞ e^{-v²/2} dv ≤ e^{-τ²/2} √(2π) / 2` for `τ ≥ 0`. -/
private lemma integral_Ioi_exp_neg_half_sq_le {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ v in Ioi τ, Real.exp (-(1 / 2) * v ^ 2) ≤
      Real.exp (-(τ ^ 2 / 2)) * (√(2 * Real.pi) / 2) := by
  have hint : Integrable fun v : ℝ ↦ Real.exp (-(1 / 2) * v ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h := setIntegral_Ioi_comp_add_left (fun v : ℝ ↦ Real.exp (-(1 / 2) * v ^ 2)) τ 0
  rw [add_zero] at h
  have hg : ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2) * s ^ 2) = √(2 * Real.pi) / 2 := by
    rw [integral_gaussian_Ioi]
    congr 2
    ring
  rw [← h, ← hg, ← integral_const_mul]
  refine setIntegral_mono_on (hint.comp_add_left τ).integrableOn (hint.integrableOn.const_mul _)
    measurableSet_Ioi fun s hs ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg hτ (le_of_lt (mem_Ioi.1 hs))]

/-- **Proposition 3.1 (iii)**, with a factor `1/2`. The condition `τ ≤ √n` is not in the paper;
see `proposition3_1_iii_printed_false`. -/
theorem proposition3_1_iii {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hn : τ ≤ √n) :
    1 - incGamma n (n - √n * τ) / n.factorial ≤ Real.exp (-(τ ^ 2 / 2)) / 2 := by
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Nat.cast_zero, Real.sqrt_zero] at hn
      linarith
    · exact h
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hlow : 1 - incGamma n (n - √n * τ) / n.factorial =
      lowerGamma n (n - √n * τ) / n.factorial := by
    rw [eq_div_iff hf.ne', sub_mul, one_mul, div_mul_cancel₀ _ hf.ne',
      ← lowerGamma_add_incGamma n (n - √n * τ), add_sub_cancel_right]
  rw [hlow, div_le_iff₀ hf]
  have : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hst : √(2 * Real.pi * n) * ((n : ℝ) ^ n * Real.exp (-n)) ≤ n.factorial := by
    have h := Stirling.le_factorial_stirling n
    rwa [div_pow, ← Real.exp_natCast_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg] at h
  refine (lowerGamma_sub_sqrt_le hn0 hτ hn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hst (by positivity))
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hI := integral_Ioi_exp_neg_half_sq_le hτ.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity))
    (by positivity)).trans_eq ?_
  have h3 : (n : ℝ) * (√n)⁻¹ = √n := by rw [← div_eq_mul_inv, Real.div_sqrt]
  linear_combination ((n : ℝ) ^ n * Real.exp (-n) *
    (Real.exp (-(τ ^ 2 / 2)) * (√(2 * Real.pi) / 2))) * h3

/-- Proposition 3.1 (iii) is false for some `τ > √n`. -/
theorem proposition3_1_iii_printed_false :
    ∃ (n : ℕ) (τ : ℝ), 0 < τ ∧
      Real.exp (-(τ ^ 2 / 2)) < 1 - incGamma n (n - √n * τ) / n.factorial := by
  refine ⟨1, 2, two_pos, ?_⟩
  have h : incGamma 1 (((1 : ℕ) : ℝ) - √((1 : ℕ) : ℝ) * 2) = 0 := by
    have h1 : ((1 : ℕ) : ℝ) - √((1 : ℕ) : ℝ) * 2 = -1 := by norm_num
    rw [h1, incGamma_eq]
    norm_num [Finset.sum_range_succ]
  rw [h, zero_div, sub_zero, Real.exp_lt_one_iff]
  norm_num

/-- Proposition 3.1 (iii) in terms of `x = n - √n τ`: the convergence in (iv) is exponentially
fast. -/
theorem one_sub_incGamma_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : x ≤ n) :
    1 - incGamma n x / n.factorial ≤ Real.exp (-((n - x) ^ 2 / (2 * n))) := by
  rcases hn.lt_or_eq with h | h
  swap
  · rw [h, sub_self, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
    exact sub_le_self _ (div_nonneg (incGamma_pos n (Nat.cast_nonneg n)).le (Nat.cast_nonneg _))
  have hn0 : (0 : ℝ) < n := hx.trans_lt h
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  set τ : ℝ := (n - x) / √n with hτ
  have hτ0 : 0 < τ := div_pos (sub_pos.2 h) hs
  have hτn : τ ≤ √n := by
    rw [hτ, div_le_iff₀ hs, Real.mul_self_sqrt hn0.le]
    linarith
  have hx' : (n : ℝ) - √n * τ = x := by
    rw [hτ, mul_div_cancel₀ _ hs.ne', sub_sub_cancel]
  have hτ2 : τ ^ 2 / 2 = (n - x) ^ 2 / (2 * n) := by
    rw [hτ, div_pow, Real.sq_sqrt hn0.le, div_div, mul_comm (n : ℝ)]
  have h3 := proposition3_1_iii hτ0 hτn
  rw [hx', hτ2] at h3
  exact h3.trans (half_le_self (Real.exp_pos _).le)

/-- **Proposition 3.1 (iv).** -/
theorem proposition3_1_iv (R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ incGamma n x / n.factorial) 1 atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) / 8))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  filter_upwards [h.eventually_lt_const hε,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * R),
    eventually_ge_atTop 1] with n hn hR hn1 x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hxn : x ≤ n := by linarith [hx.1, hx.2]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hle : incGamma n x / n.factorial ≤ 1 := (div_le_one hf).2 (incGamma_le_factorial n hx.1)
  rw [Pi.one_apply, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
  refine lt_of_le_of_lt ((one_sub_incGamma_le hx.1 hxn).trans (Real.exp_le_exp.2 ?_)) hn
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have h1 : (n : ℝ) / 2 ≤ n - x := by linarith [hx.2]
  nlinarith [pow_le_pow_left₀ (by positivity) h1 2]

/-- `(n - s)ⁿ e^{-(n - s)} ≤ (n + s)ⁿ e^{-(n + s)}` for `0 ≤ s ≤ n`. -/
private lemma sub_pow_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    ((n : ℝ) - s) ^ n * Real.exp (-(n - s)) ≤ (n + s) ^ n * Real.exp (-(n + s)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, hu⟩ : ∃ u, u = s / n := ⟨_, rfl⟩
  have hsu : s = n * u := by rw [hu]; field_simp
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu]; exact (div_le_one hn0).2 hsn
  have hkey : (1 - u) * Real.exp u ≤ (1 + u) * Real.exp (-u) := by
    rcases hu1.lt_or_eq with h | h
    swap
    · rw [h, sub_self, zero_mul]
      positivity
    have h1 := Real.hasSum_log_sub_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu0])
    have h2 := le_hasSum h1 0 (fun k _ ↦ by positivity)
    norm_num at h2
    have h3 : Real.log (1 - u) + u ≤ Real.log (1 + u) + -u := by linarith
    have h4 := Real.exp_le_exp.2 h3
    rwa [Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by linarith)] at h4
  have h5 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hu1) (Real.exp_pos _).le) hkey n
  have h6 : ∀ v : ℝ, ((n : ℝ) + n * v) ^ n * Real.exp (-(n + n * v)) =
      ((n : ℝ) ^ n * Real.exp (-n)) * ((1 + v) * Real.exp (-v)) ^ n := by
    intro v
    rw [← mul_one_add, mul_pow, mul_pow, ← Real.exp_natCast_mul, mul_assoc,
      mul_assoc ((n : ℝ) ^ n), mul_left_comm (Real.exp (-n)), ← Real.exp_add]
    congr 3
    ring
  have h7 := h6 (-u)
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, neg_neg] at h7
  rw [hsu, h6, h7]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- **Proposition 3.1 (v).** -/
theorem proposition3_1_v (n : ℕ) : 1 / 2 < incGamma n n / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [lt_div_iff₀ hf]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [incGamma_eq]
  set f : ℝ → ℝ := fun t ↦ t ^ n * Real.exp (-t)
  have hcont : Continuous f := by fun_prop
  have h1 : lowerGamma n n = ∫ s in (0 : ℝ)..n, f (n - s) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    rfl
  have h2 : ∫ t in (n : ℝ)..(2 * n), f t = ∫ s in (0 : ℝ)..n, f (n + s) := by
    rw [intervalIntegral.integral_comp_add_left, add_zero, two_mul]
  have h3 : lowerGamma n n ≤ ∫ t in (n : ℝ)..(2 * n), f t := by
    rw [h1, h2]
    refine intervalIntegral.integral_mono_on (Nat.cast_nonneg n)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
    exact sub_pow_mul_exp_le hn hs.1 hs.2
  have h4 : (∫ t in (n : ℝ)..(2 * n), f t) + incGamma n (2 * n) = incGamma n n :=
    intervalIntegral.integral_interval_add_Ioi (integrableOn_pow_mul_exp_neg _ n)
      (integrableOn_pow_mul_exp_neg _ n)
  have h5 := incGamma_pos n (x := 2 * n) (by positivity)
  linarith [lowerGamma_add_incGamma n n]

/-! ### The kernels -/

/-- `k(z, z) = e^{π|z|²}`. -/
theorem fockKernel_self (z : ℂ) : fockKernel z z = (Real.exp (Real.pi * ‖z‖ ^ 2) : ℝ) := by
  rw [fockKernel, mul_assoc, Complex.mul_conj', Complex.ofReal_exp]
  push_cast
  rfl

/-- The norm of the kernel on the diagonal. -/
theorem norm_fockKernelN_self (n : ℕ) (z : ℂ) : ‖fockKernelN n z z‖ =
    Real.exp (Real.pi * ‖z‖ ^ 2) * (incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial) := by
  have h : (0 : ℝ) ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  rw [lemma2_1_diag, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (incGamma_pos n h).le (Nat.cast_nonneg _))

/-- `kₙ(z, z) > 0`. -/
theorem norm_fockKernelN_self_pos (n : ℕ) (z : ℂ) : 0 < ‖fockKernelN n z z‖ := by
  have h : (0 : ℝ) ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [norm_fockKernelN_self]
  exact mul_pos (Real.exp_pos _) (div_pos (incGamma_pos n h) hf)

/-- The norm of `k(z, z)`. -/
private lemma norm_fockKernel_self (z : ℂ) :
    ‖fockKernel z z‖ = Real.exp (Real.pi * ‖z‖ ^ 2) := by
  rw [fockKernel_self, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `kₙ(z, z) ≤ k(z, z)`. -/
theorem norm_fockKernelN_self_le (n : ℕ) (z : ℂ) : ‖fockKernelN n z z‖ ≤ ‖fockKernel z z‖ := by
  have h : (0 : ℝ) ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [norm_fockKernelN_self, norm_fockKernel_self]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((div_le_one hf).2 (incGamma_le_factorial n h))

/-- `kₙ(z, z) ≥ k(z, z) / 2` for `π|z|² ≤ n`. -/
theorem half_mul_norm_fockKernel_self_le {n : ℕ} {z : ℂ} (hz : Real.pi * ‖z‖ ^ 2 ≤ n) :
    1 / 2 * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖ := by
  have h : (0 : ℝ) ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  rw [norm_fockKernelN_self, norm_fockKernel_self, mul_comm]
  refine mul_le_mul_of_nonneg_left ((proposition3_1_v n).le.trans ?_) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right
    (incGamma_antitoneOn n h (Nat.cast_nonneg n) hz) (Nat.cast_nonneg _)

/-- **Corollary 3.1.** The kernels `kₙ` and `k` are comparable on the diagonal for
`π|z|² ≤ n + √n τ`. -/
theorem corollary3_1 (τ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z : ℂ), Real.pi * ‖z‖ ^ 2 ≤ n + √n * τ →
      c * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖ ∧ ‖fockKernelN n z z‖ ≤ ‖fockKernel z z‖ := by
  obtain ⟨n₀, hn₀⟩ := proposition3_1_ii τ
  set m : ℕ → ℝ := fun n ↦ incGamma n (max (n + √n * τ) 0) / n.factorial with hm
  have hmpos : ∀ n, 0 < m n := fun n ↦
    div_pos (incGamma_pos n (le_max_right _ _)) (by exact_mod_cast n.factorial_pos)
  have hne : (Finset.range (n₀ + 1)).Nonempty := Finset.nonempty_range_add_one
  refine ⟨min (erfc (τ / √2) / 4) ((Finset.range (n₀ + 1)).inf' hne m), lt_min ?_ ?_,
    fun n z hz ↦ ⟨?_, norm_fockKernelN_self_le n z⟩⟩
  · have := erfc_pos (τ / √2)
    positivity
  · exact (Finset.lt_inf'_iff _).2 fun n _ ↦ hmpos n
  have h : (0 : ℝ) ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  have h' : (0 : ℝ) ≤ n + √n * τ := h.trans hz
  have hanti : incGamma n (n + √n * τ) / n.factorial ≤
      incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial :=
    div_le_div_of_nonneg_right (incGamma_antitoneOn n h h' hz) (Nat.cast_nonneg _)
  rw [norm_fockKernelN_self, norm_fockKernel_self, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hanti) (Real.exp_pos _).le
  rcases le_total n₀ n with hn | hn
  · exact (min_le_left _ _).trans (hn₀ n hn)
  · refine (min_le_right _ _).trans ((Finset.inf'_le m
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans_eq ?_)
    simp only [hm, max_eq_left h']

/-- `s ↦ sⁿ e^{-s}` is increasing on `[0, n]`. -/
private lemma pow_mul_exp_neg_le {n : ℕ} (hn : 1 ≤ n) {s S : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S)
    (hS : S ≤ n) : s ^ n * Real.exp (-s) ≤ S ^ n * Real.exp (-S) := by
  rcases (hs.trans hsS).lt_or_eq with hS0 | hS0
  swap
  · have : s = S := le_antisymm hsS (hS0 ▸ hs)
    rw [this]
  have h1 : s / S ≤ Real.exp (s / S - 1) := by
    have := Real.add_one_le_exp (s / S - 1)
    rwa [sub_add_cancel] at this
  have h2 := pow_le_pow_left₀ (div_nonneg hs hS0.le) h1 n
  have h3 : (n : ℝ) * (s / S - 1) ≤ s - S := by
    have h4 : (n : ℝ) * (s / S - 1) = n / S * (s - S) := by field_simp
    have h5 : 1 ≤ (n : ℝ) / S := (one_le_div hS0).2 hS
    nlinarith
  rw [← Real.exp_natCast_mul, div_pow, div_le_iff₀ (pow_pos hS0 n)] at h2
  have h6 : s ^ n ≤ Real.exp (s - S) * S ^ n :=
    h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) (pow_nonneg hS0.le n))
  refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- The mean value estimate in the proof of Lemma 3.1. -/
private lemma norm_incGammaC_sub_le (n : ℕ) {τ : ℝ} (z w : ℂ) (hzw : ‖z - w‖ ≤ τ) :
    ‖incGammaC n (Real.pi * z * conj w) / n.factorial -
        incGammaC n (Real.pi * ‖z‖ ^ 2 : ℝ) / n.factorial‖ ≤
      (Real.pi * ‖z‖ * τ) * (Real.pi * ‖z‖ ^ 2 + Real.pi * ‖z‖ * τ) ^ n *
        Real.exp (-(Real.pi * ‖z‖ ^ 2) + Real.pi * ‖z‖ * τ) / n.factorial := by
  set a : ℝ := Real.pi * ‖z‖ ^ 2 with ha
  set d : ℝ := Real.pi * ‖z‖ * τ
  have ha0 : 0 ≤ a := by positivity
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hzw
  have hd0 : 0 ≤ d := by positivity
  set ζ : ℂ := Real.pi * z * conj w with hζ
  have hdist : ‖ζ - (a : ℂ)‖ ≤ d := by
    have h1 : ζ - (a : ℂ) = Real.pi * z * conj (w - z) := by
      have h2 : (a : ℂ) = Real.pi * z * conj z := by
        rw [mul_assoc, Complex.mul_conj', ha]
        push_cast
        ring
      rw [h2, hζ, map_sub]
      ring
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      RCLike.norm_conj, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hzw (by positivity)
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hbound : ∀ t ∈ closedBall (a : ℂ) d,
      ‖-(t ^ n * Complex.exp (-t)) / n.factorial‖ ≤
        (a + d) ^ n * Real.exp (-a + d) / n.factorial := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have h1 : ‖t‖ ≤ a + d := by
      have := norm_le_norm_add_norm_sub' t (a : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ha0] at this
      linarith
    have h2 : -t.re ≤ -a + d := by
      have := (Complex.abs_re_le_norm (t - a)).trans ht
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith [(abs_le.1 this).1]
    rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re,
      Complex.norm_natCast]
    gcongr
  have h := (convex_closedBall (a : ℂ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ ((hasDerivAt_incGammaC n t).div_const (n.factorial : ℂ)).hasDerivWithinAt)
    hbound (mem_closedBall_self hd0) (mem_closedBall_iff_norm.2 hdist)
  refine h.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
  ring

/-- The bound for `Φ(R)` in the proof of Lemma 3.1, where `π R² = n x`. -/
private lemma mul_pow_mul_exp_div_factorial_le {n : ℕ} (hn : 1 ≤ n) {x τ : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hτ : 0 ≤ τ) :
    √(Real.pi * x * n) * τ * (n * x + √(Real.pi * x * n) * τ) ^ n *
        Real.exp (-(n * x) + √(Real.pi * x * n) * τ) / n.factorial ≤
      τ * Real.exp (n * (1 - x + Real.log x) +
        √n * (√(Real.pi / x) + √(Real.pi * x)) * τ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set b : ℝ := √(Real.pi * x * n) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbx : b = √n * √(Real.pi * x) := by
    rw [hb, mul_comm (Real.pi * x), Real.sqrt_mul hn0.le]
  have hbdiv : b / x = √n * √(Real.pi / x) := by
    rw [div_eq_iff hx.ne', hbx, mul_assoc]
    congr 1
    nth_rw 3 [← Real.sqrt_sq hx.le]
    rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le hx.le)]
    congr 1
    field_simp
  have hpow : (n * x + b * τ) ^ n ≤ (n : ℝ) ^ n * x ^ n * Real.exp (b * τ / x) := by
    have h1 : n * x + b * τ = n * x * (1 + b * τ / x / n) := by field_simp
    have h2 : (1 + b * τ / x / n) ^ n ≤ Real.exp (b * τ / x) := by
      have h3 := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp (b * τ / x / n) :
          1 + b * τ / x / n ≤ Real.exp (b * τ / x / n)) n
      rwa [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0.ne'] at h3
    rw [h1, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hst : √(2 * Real.pi * n) * ((n : ℝ) ^ n * Real.exp (-n)) ≤ n.factorial := by
    have h := Stirling.le_factorial_stirling n
    rwa [div_pow, ← Real.exp_natCast_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg] at h
  have hbs : b ≤ √(2 * Real.pi * n) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hn0.le)
    nlinarith [Real.pi_pos]
  have hE : Real.exp (n * (1 - x + Real.log x) + √n * (√(Real.pi / x) + √(Real.pi * x)) * τ) =
      Real.exp n * x ^ n * Real.exp (b * τ / x) * Real.exp (-(n * x) + b * τ) := by
    have h1 : x ^ n = Real.exp (n * Real.log x) := by rw [Real.exp_natCast_mul, Real.exp_log hx]
    rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_div_right_comm, hbdiv, hbx]
    congr 1
    ring
  rw [hE, div_le_iff₀ hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hst (by positivity))
  have h4 : Real.exp n * Real.exp (-n) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc b * τ * (n * x + b * τ) ^ n * Real.exp (-(n * x) + b * τ)
      ≤ √(2 * Real.pi * n) * τ * ((n : ℝ) ^ n * x ^ n * Real.exp (b * τ / x)) *
          Real.exp (-(n * x) + b * τ) := by gcongr
    _ = _ := by
      linear_combination (-(√(2 * Real.pi * n) * τ * (n : ℝ) ^ n * x ^ n *
        Real.exp (b * τ / x) * Real.exp (-(n * x) + b * τ))) * h4

/-- **Lemma 3.1.** The off-diagonal estimate for the kernel. The threshold `n₀` depends on `ε` and
on `τ`. -/
theorem lemma3_1 {ε τ : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z w : ℂ, Real.pi * ‖z‖ ^ 2 < n * (1 - ε) → ‖z - w‖ ≤ τ →
      ‖incGammaC n (Real.pi * z * conj w) / n.factorial -
        incGammaC n (Real.pi * ‖z‖ ^ 2 : ℝ) / n.factorial‖ ≤ Real.exp (-(ε ^ 2 * n / 4)) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, fun n _ z w hz _ ↦ absurd hz (not_lt.2 ?_)⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)).trans
      (by positivity)
  rcases lt_or_ge τ 0 with hτ | hτ
  · exact ⟨0, fun n _ z w _ hzw ↦ absurd ((norm_nonneg _).trans hzw) (not_le.2 hτ)⟩
  set x : ℝ := 1 - ε with hx
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (n * (ε ^ 2 / 8))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    (((hs.atTop_mul_const hε).eventually_ge_atTop (√(Real.pi * x) * τ)).and
    (((hs.atTop_mul_const (by positivity : 0 < ε ^ 2 / 8)).eventually_ge_atTop
      ((√(Real.pi / x) + √(Real.pi * x)) * τ)).and (hexp.eventually_ge_atTop τ))))
  refine ⟨n₀, fun n hn z w hz hzw ↦ ?_⟩
  obtain ⟨hn1, h1, h2, h3⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs2 : √n * √n = (n : ℝ) := Real.mul_self_sqrt hn0.le
  set b : ℝ := √(Real.pi * x * n) with hb
  have hbx : b = √n * √(Real.pi * x) := by
    rw [hb, mul_comm (Real.pi * x), Real.sqrt_mul hn0.le]
  -- `R` is the radius with `π R² = n x`
  set R : ℝ := √(n * x / Real.pi) with hR
  have hR2 : Real.pi * R ^ 2 = n * x := by
    rw [hR, Real.sq_sqrt (by positivity)]
    field_simp
  have hRb : Real.pi * R = b := by
    rw [hb, ← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * R)]
    congr 1
    linear_combination Real.pi * hR2
  have hrR : ‖z‖ ≤ R := by
    have : Real.pi * ‖z‖ ^ 2 ≤ Real.pi * R ^ 2 := hR2 ▸ hz.le
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
      (le_of_mul_le_mul_left this Real.pi_pos)
  have hSn : n * x + b * τ ≤ n := by
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg n)
    rw [← mul_assoc, ← mul_assoc, hs2, ← hbx] at h4
    have : (n : ℝ) * x = n - n * ε := by rw [hx]; ring
    linarith
  set r : ℝ := ‖z‖ with hr
  have : 0 ≤ r := norm_nonneg _
  have hdle : Real.pi * r * τ ≤ b * τ := by
    rw [← hRb]
    gcongr
  have hsS : Real.pi * r ^ 2 + Real.pi * r * τ ≤ n * x + b * τ :=
    add_le_add (hr ▸ hz.le) hdle
  have hmono := pow_mul_exp_neg_le hn1 (by positivity) hsS hSn
  have hsplit : ∀ p d : ℝ, Real.exp (-p + d) = Real.exp (-(p + d)) * Real.exp (2 * d) := by
    intro p d
    rw [← Real.exp_add]
    congr 1
    ring
  have hΦ : (Real.pi * r * τ) * (Real.pi * r ^ 2 + Real.pi * r * τ) ^ n *
        Real.exp (-(Real.pi * r ^ 2) + Real.pi * r * τ) ≤
      b * τ * (n * x + b * τ) ^ n * Real.exp (-(n * x) + b * τ) := by
    rw [hsplit, hsplit, mul_assoc, mul_assoc (b * τ),
      ← mul_assoc ((Real.pi * r ^ 2 + Real.pi * r * τ) ^ n),
      ← mul_assoc ((n * x + b * τ) ^ n)]
    have : 0 ≤ b := Real.sqrt_nonneg _
    gcongr
  refine (norm_incGammaC_sub_le n z w hzw).trans ?_
  refine (div_le_div_of_nonneg_right hΦ (Nat.cast_nonneg _)).trans ?_
  refine (mul_pow_mul_exp_div_factorial_le hn1 hx0 hx1 hτ).trans ?_
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlog : 1 - x + Real.log x ≤ -(ε ^ 2 / 2) := by
    have := log_one_sub_le hε.le hε1
    rw [← hx] at this
    linarith
  have h6 : √n * (√(Real.pi / x) + √(Real.pi * x)) * τ ≤ n * (ε ^ 2 / 8) := by
    have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg n)
    rwa [← mul_assoc, ← mul_assoc, hs2] at this
  nlinarith [mul_le_mul_of_nonneg_left hlog hn0.le]

end MZFock

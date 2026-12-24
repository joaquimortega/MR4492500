/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.SampleSum
public import MZFock.IncompleteGamma
import AnalysisToolkit.Complex.Polar

/-!
# The norm of the Fock space (Section 2)

The norm in terms of the Taylor coefficients, the mass of a polynomial in a disc, (6), Lemma 2.2
of Section 2 of Gröchenig and Ortega-Cerdà, and the density of the polynomials.

For a power series `f = ∑ a_k zᵏ` the integrals of `|f|² e^{-π|z|²}` over a disc and over the plane
are computed in polar coordinates: Parseval's identity on the circles and the substitution
`u = π s²` in the radial integral give the incomplete gamma function.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### Power series -/

-- The first lemmas are adapted from `MZPolynomials/BergmanNorm.lean` of MR4289270.

/-- The Taylor series of a polynomial is the finite sum of its monomials. -/
private lemma hasSum_coeff_mul_pow (p : ℂ[X]) (z : ℂ) :
    HasSum (fun k ↦ p.coeff k * z ^ k) (p.eval z) := by
  rw [p.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [p.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]

/-- A power series which converges in the whole plane is absolutely summable on every circle. -/
private lemma summable_norm_mul_pow_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun k ↦ ‖a k‖ * r ^ k :=
  (hf (r : ℂ)).summable.norm.congr fun k ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]

/-- A power series which converges in the whole plane is entire. -/
theorem differentiable_of_hasSum_mul_pow {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) : Differentiable ℂ f := by
  intro z
  set R : ℝ := ‖z‖ + 1 with hR
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' k, a k * w ^ k) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_norm_mul_pow_of_hasSum hf (by positivity : 0 ≤ R))
      (fun k ↦ by fun_prop) isOpen_ball fun k w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    gcongr
  have he : f = fun w ↦ ∑' k, a k * w ^ k := funext fun w ↦ (hf w).tsum_eq.symm
  rw [he]
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by simp [hR]))

/-- The Taylor series at `0` of an entire function converges to the function in the whole
plane. -/
theorem hasSum_taylorCoeff_mul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * z ^ k) (f z) := by
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun k ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **Parseval's identity** for a power series on a circle. -/
private lemma hasSum_sq_norm_circleAverage {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun k ↦ ‖a k‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  set c : ℕ → ℂ := fun k ↦ a k * (r : ℂ) ^ k with hc
  have hcn (k : ℕ) : ‖c k‖ = ‖a k‖ * r ^ k := by
    rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  set P : ℕ → ℂ[X] := fun N ↦ ∑ k ∈ Finset.range N, C (c k) * X ^ k with hP
  have heval (N : ℕ) (z : ℂ) : (P N).eval z = ∑ k ∈ Finset.range N, c k * z ^ k := by
    simp [hP, eval_finsetSum]
  have hcoeff (N k : ℕ) : (P N).coeff k = if k < N then c k else 0 := by
    simp [hP]
  have hpart (N : ℕ) : Real.circleAverage (fun z ↦ ‖(P N).eval z‖ ^ 2) 0 1 =
      ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * r ^ (2 * k) := by
    have hsupp : (P N).support ⊆ Finset.range N := fun k hk ↦ by
      rw [mem_support_iff, hcoeff] at hk
      exact Finset.mem_range.2 (not_not.1 fun h ↦ hk (ite_eq_right h))
    rw [← sum_sq_norm_coeff_eq_circleAverage,
      Finset.sum_subset hsupp fun k _ hk ↦ by simp [notMem_support_iff.1 hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff, ite_eq_left (Finset.mem_range.1 hk), hcn, mul_pow, ← pow_mul, mul_comm k]
  have hdil : Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r =
      Real.circleAverage (fun z ↦ ‖f (r * z)‖ ^ 2) 0 1 := by
    simp [Real.circleAverage_def, circleMap_zero]
  rw [hdil, hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  simp only [← hpart, Real.circleAverage_def]
  refine Tendsto.const_smul ?_ _
  have hsum : Summable fun k ↦ ‖c k‖ := by
    simpa only [hcn] using summable_norm_mul_pow_of_hasSum hf hr
  have hnorm (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (∑' k, ‖c k‖) ^ 2) (Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_)
    intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
  · exact (((P N).continuous.comp (continuous_circleMap 0 1)).norm.pow 2).aestronglyMeasurable
  · rw [norm_pow, norm_norm, heval]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    simp only [norm_mul, norm_pow, hnorm, one_pow, mul_one]
    exact hsum.sum_le_tsum _ fun k _ ↦ norm_nonneg _
  · simp only [heval]
    refine ((hf _).tendsto_sum_nat.congr fun N ↦ ?_).norm.pow 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_assoc]

/-- Parseval's identity on a circle, as an integral over the angle. -/
private lemma lintegral_circleMap_enorm_sq {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * k)) := by
  have h := hasSum_sq_norm_circleAverage hf hr
  have hint : IntegrableOn (fun θ ↦ ‖f (circleMap 0 r θ)‖ ^ 2) (Ioc 0 (2 * Real.pi)) :=
    ((((differentiable_of_hasSum_mul_pow hf).continuous.comp (continuous_circleMap 0 r)).norm.pow
      2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have havg : ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ 2 =
      2 * Real.pi * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
    rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hterm (k : ℕ) : ‖a k‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * k)) =
      ENNReal.ofReal (‖a k‖ ^ 2 * r ^ (2 * k)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr _))
      h.summable, h.tsum_eq, ← ENNReal.ofReal_mul Real.two_pi_pos.le, ← havg,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
  refine lintegral_congr fun θ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The norm in polar coordinates -/

/-- The weighted integral over the circles whose radii lie in `T`. -/
private lemma setLIntegral_circles {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : T ⊆ Ioi 0) :
    ∫⁻ s in T, ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi),
        ‖f (circleMap 0 s θ)‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(Real.pi * ‖circleMap 0 s θ‖ ^ 2))) =
      ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ∫⁻ s in T,
        ENNReal.ofReal (2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2)))) := by
  have hcirc : ∀ s ∈ T, ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi),
        ‖f (circleMap 0 s θ)‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(Real.pi * ‖circleMap 0 s θ‖ ^ 2))) =
      ∑' k : ℕ, ‖a k‖ₑ ^ 2 *
        ENNReal.ofReal (2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2)))) := by
    intro s hs
    have hs0 : 0 < s := hT0 hs
    simp only [norm_circleMap_zero, sq_abs]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_circleMap_enorm_sq hf hs0.le,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have h : 2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2))) =
        s * (2 * Real.pi * s ^ (2 * k) * Real.exp (-(Real.pi * s ^ 2))) := by ring
    rw [h, ENNReal.ofReal_mul hs0.le,
      ENNReal.ofReal_mul (p := 2 * Real.pi * s ^ (2 * k)) (by positivity),
      ENNReal.ofReal_mul (p := 2 * Real.pi) Real.two_pi_pos.le]
    ring
  rw [setLIntegral_congr_fun hT hcirc, lintegral_tsum fun k ↦ by fun_prop]
  exact tsum_congr fun k ↦ lintegral_const_mul _ (by fun_prop)

/-- The radial integral over `(0, ρ)`: the substitution `u = π s²`. -/
private lemma setLIntegral_Ioo_radial (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ s in Ioo 0 ρ,
        ENNReal.ofReal (2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2)))) =
      ENNReal.ofReal (lowerGamma k (Real.pi * ρ ^ 2) / Real.pi ^ k) := by
  have hsub : ∫ s in (0 : ℝ)..ρ,
        2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2))) =
      lowerGamma k (Real.pi * ρ ^ 2) / Real.pi ^ k := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := ρ)
      (f := fun s ↦ Real.pi * s ^ 2) (f' := fun s ↦ 2 * Real.pi * s)
      (g := fun t ↦ t ^ k * Real.exp (-t))
      (fun s _ ↦ by
        refine ((hasDerivAt_pow 2 s).const_mul Real.pi).congr_deriv ?_
        push_cast
        ring)
      (by fun_prop) (by fun_prop)
    rw [zero_pow two_ne_zero, mul_zero] at h
    rw [lowerGamma, ← h, eq_div_iff (pow_ne_zero _ Real.pi_ne_zero), mul_comm,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Function.comp_apply]
    ring
  rw [← hsub, intervalIntegral.integral_of_le hρ, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
    have : 0 ≤ s := hs.1.le
    positivity

/-- The radial integral over `(0, ∞)`. -/
private lemma setLIntegral_Ioi_radial (k : ℕ) :
    ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2)))) =
      ENNReal.ofReal (k.factorial / Real.pi ^ k) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * k + 1 : ℕ)) (b := Real.pi)
    two_pos (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) Real.pi_pos
  have hexp : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k + 1 : ℕ) := by
    push_cast
    ring
  simp only [neg_div, hexp, Real.rpow_natCast, Real.rpow_two, neg_mul] at h
  rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast, Nat.cast_add_one,
    Real.Gamma_nat_eq_factorial] at h
  have hval : ∫ s in Ioi (0 : ℝ),
        2 * Real.pi * (s ^ (2 * k + 1) * Real.exp (-(Real.pi * s ^ 2))) =
      k.factorial / Real.pi ^ k := by
    rw [integral_const_mul, h, pow_succ]
    field_simp
  rw [← hval, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_integral_ne_zero ?_
    rw [hval]
    positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_
    positivity

/-- The integrand of the Fock norm of a power series is measurable. -/
private lemma measurable_fockIntegrand {f : ℂ → ℂ} (hf : Continuous f) :
    Measurable fun z ↦ ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) :=
  (hf.measurable.eNorm.pow_const 2).mul (by fun_prop)

/-! ### The norm and the mass in a disc -/

/-- The disc `π|z|² ≤ x` is the closed disc of radius `√(x/π)`. -/
theorem fockDisc_eq_closedBall {x : ℝ} (hx : 0 ≤ x) :
    fockDisc x = closedBall 0 √(x / Real.pi) := by
  ext z
  rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) (by positivity),
    le_div_iff₀ Real.pi_pos, mul_comm]
  rfl

/-- The mass of an entire function in the disc `B_ρ`, `π ρ² = x`, in terms of its Taylor
coefficients, see (6). -/
theorem setLIntegral_fockDisc_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z in fockDisc x, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) =
      ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (lowerGamma k x / Real.pi ^ k) := by
  have hρ : 0 ≤ √(x / Real.pi) := Real.sqrt_nonneg _
  have hx' : Real.pi * √(x / Real.pi) ^ 2 = x := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_ne_zero]
  have hae : closedBall (0 : ℂ) √(x / Real.pi) =ᵐ[volume] ball (0 : ℂ) √(x / Real.pi) := by
    rw [← ball_union_sphere]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (Measure.addHaar_sphere _ _ _))
  rw [fockDisc_eq_closedBall hx, setLIntegral_congr hae,
    AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 _
      (measurable_fockIntegrand (differentiable_of_hasSum_mul_pow hf).continuous),
    setLIntegral_circles hf measurableSet_Ioo Ioo_subset_Ioi_self]
  exact tsum_congr fun k ↦ by rw [setLIntegral_Ioo_radial k hρ, hx']

/-- The norm of an entire function in terms of its Taylor coefficients:
`‖f‖² = ∑ |a_k|² k! / πᵏ`. -/
theorem fockSq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    fockSq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (k.factorial / Real.pi ^ k) := by
  rw [fockSq, AnalysisToolkit.lintegral_eq_lintegral_circleMap 0
      (measurable_fockIntegrand (differentiable_of_hasSum_mul_pow hf).continuous),
    setLIntegral_circles hf measurableSet_Ioi Subset.rfl]
  exact tsum_congr fun k ↦ by rw [setLIntegral_Ioi_radial k]

/-- The norm of a polynomial of degree at most `n`. -/
theorem fockSq_eval {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    fockSq (fun z ↦ p.eval z) = ENNReal.ofReal
      (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k)) := by
  rw [fockSq_of_hasSum (hasSum_coeff_mul_pow p),
    tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [p.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by simpa using hk))]; simp,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The constant function `1` has norm `1`. -/
theorem fockSq_eval_one : fockSq (fun z ↦ (1 : ℂ[X]).eval z) = 1 := by
  rw [fockSq_eval (n := 0) (by simp)]
  simp

/-- Polynomials belong to the Fock space. -/
theorem memFock_eval (p : ℂ[X]) : MemFock fun z ↦ p.eval z := by
  refine ⟨p.differentiable, ?_⟩
  rw [fockSq_eval le_rfl]
  exact ENNReal.ofReal_lt_top

/-- **(6).** `∫_{B_ρ} |z|^{2k} e^{-π|z|²} dm(z) = γ(k + 1, πρ²) / πᵏ`. -/
theorem integral_fockDisc_norm_pow (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z in closedBall (0 : ℂ) ρ, ‖z‖ ^ (2 * k) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      lowerGamma k (Real.pi * ρ ^ 2) / Real.pi ^ k := by
  set x := Real.pi * ρ ^ 2 with hxdef
  have hx : 0 ≤ x := by positivity
  have hdisc : closedBall (0 : ℂ) ρ = fockDisc x := by
    rw [fockDisc_eq_closedBall hx, hxdef, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      Real.sqrt_sq hρ]
  have hf (z : ℂ) : HasSum (fun j ↦ (Pi.single k 1 : ℕ → ℂ) j * z ^ j) (z ^ k) := by
    have h := hasSum_single (f := fun j ↦ (Pi.single k 1 : ℕ → ℂ) j * z ^ j) k
      fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul]
    rwa [Pi.single_eq_same, one_mul] at h
  have hγ : 0 ≤ lowerGamma k x := lowerGamma_nonneg k hx
  have h := setLIntegral_fockDisc_of_hasSum hf hx
  rw [tsum_eq_single k fun j hj ↦ by simp [Pi.single_eq_of_ne hj], Pi.single_eq_same, eNorm_one,
    one_pow, one_mul] at h
  rw [hdisc, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ by positivity)
      (Continuous.aestronglyMeasurable (by fun_prop)),
    ← ENNReal.toReal_ofReal (div_nonneg hγ (pow_nonneg Real.pi_pos.le k)), ← h]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), pow_mul', ← norm_pow,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The energy of a polynomial on the disc `B_ρ`, `π ρ² = x`. -/
theorem lowerGamma_mul_fockSq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (lowerGamma n x / n.factorial) * fockSq (fun z ↦ p.eval z) ≤
      ∫⁻ z in fockDisc x, ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  have hsupp : ∀ k ∉ Finset.range (n + 1), p.coeff k = 0 := fun k hk ↦
    p.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by simpa using hk))
  rw [setLIntegral_fockDisc_of_hasSum (hasSum_coeff_mul_pow p) hx,
    fockSq_of_hasSum (hasSum_coeff_mul_pow p), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hk : k ∈ Finset.range (n + 1)
  swap
  · simp [hsupp k hk]
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have hγ : 0 ≤ lowerGamma n x / n.factorial :=
    div_nonneg (lowerGamma_nonneg n hx) (Nat.cast_nonneg _)
  have hmono : lowerGamma n x / n.factorial ≤ lowerGamma k x / k.factorial := by
    rw [lowerGamma_div_factorial, lowerGamma_div_factorial]
    exact sub_le_sub_left (incGamma_div_factorial_monotone hx hkn) 1
  rw [mul_left_comm, ← ENNReal.ofReal_mul hγ]
  gcongr
  calc lowerGamma n x / n.factorial * (k.factorial / Real.pi ^ k)
      ≤ lowerGamma k x / k.factorial * (k.factorial / Real.pi ^ k) :=
        mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = lowerGamma k x / Real.pi ^ k :=
        div_mul_div_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)

/-- **Lemma 2.2**, (7), with `π ρ² = x`. -/
theorem lemma2_2 {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ z in (fockDisc x)ᶜ, ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal (incGamma n x / n.factorial) * fockSq fun z ↦ p.eval z := by
  have hm : MeasurableSet (fockDisc x) := by
    rw [fockDisc_eq_closedBall hx]
    exact measurableSet_closedBall
  have hγ : 0 ≤ lowerGamma n x / n.factorial :=
    div_nonneg (lowerGamma_nonneg n hx) (Nat.cast_nonneg _)
  have hΓ : 0 ≤ incGamma n x / n.factorial :=
    div_nonneg (incGamma_pos n hx).le (Nat.cast_nonneg _)
  have hone : lowerGamma n x / n.factorial + incGamma n x / n.factorial = 1 := by
    rw [lowerGamma_div_factorial, sub_add_cancel]
  have htop : fockSq (fun z ↦ p.eval z) ≠ ∞ := (memFock_eval p).fockSq_lt_top.ne
  refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop :
    ENNReal.ofReal (lowerGamma n x / n.factorial) * fockSq (fun z ↦ p.eval z) ≠ ∞)).1 ?_
  rw [← add_mul, ← ENNReal.ofReal_add hγ hΓ, hone, ENNReal.ofReal_one, one_mul]
  exact (add_le_add_left (lowerGamma_mul_fockSq_le hp hx) _).trans_eq
    (lintegral_add_compl _ hm)

/-- `‖f + g‖² ≤ 2 ‖f‖² + 2 ‖g‖²`. -/
theorem fockSq_add_le {f g : ℂ → ℂ} (hf : Continuous f) :
    fockSq (fun z ↦ f z + g z) ≤ 2 * fockSq f + 2 * fockSq g := by
  have hm : Measurable fun z ↦
      2 * (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))) :=
    (measurable_fockIntegrand hf).const_mul 2
  rw [fockSq, fockSq, fockSq, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hm]
  refine lintegral_mono fun z ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  gcongr
  exact enorm_add_sq_le (f z) (g z)

/-- The difference of two functions of the Fock space is in the Fock space. -/
theorem MemFock.sub {f g : ℂ → ℂ} (hf : MemFock f) (hg : MemFock g) :
    MemFock fun z ↦ f z - g z := by
  refine ⟨hf.differentiable.sub hg.differentiable, ?_⟩
  have hneg : fockSq (fun z ↦ -g z) = fockSq g := by simp only [fockSq, eNorm_neg]
  have h := fockSq_add_le (g := fun z ↦ -g z) hf.differentiable.continuous
  simp only [← sub_eq_add_neg, hneg] at h
  exact h.trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.fockSq_lt_top,
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg.fockSq_lt_top⟩)

/-- A constant multiple of a function of the Fock space is in the Fock space. -/
theorem MemFock.const_mul {f : ℂ → ℂ} (hf : MemFock f) (c : ℂ) :
    MemFock fun z ↦ c * f z := by
  refine ⟨hf.differentiable.const_mul c, ?_⟩
  have : fockSq (fun z ↦ c * f z) = ‖c‖ₑ ^ 2 * fockSq f := by
    rw [fockSq, fockSq, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    simp only [eNorm_mul, mul_pow, mul_assoc]
  rw [this]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hf.fockSq_lt_top

/-- Polynomials are dense in the Fock space. -/
theorem exists_polynomial_fockSq_sub_lt {f : ℂ → ℂ} (hf : MemFock f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], fockSq (fun z ↦ f z - p.eval z) < ENNReal.ofReal ε := by
  set a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have hfa : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z) :=
    hasSum_taylorCoeff_mul_pow hf.differentiable
  set w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (k.factorial / Real.pi ^ k)
  have hfin : ∑' k : ℕ, ‖a k‖ₑ ^ 2 * w k ≠ ∞ :=
    fockSq_of_hasSum hfa ▸ hf.fockSq_lt_top.ne
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add _ hfin).eventually_lt_const
    (ENNReal.ofReal_pos.2 hε)).exists
  set p : ℂ[X] := ∑ k ∈ Finset.range N, C (a k) * X ^ k with hpdef
  have hcoeff (k : ℕ) : p.coeff k = if k < N then a k else 0 := by
    simp [hpdef]
  have hsub (z : ℂ) : HasSum (fun k ↦ (a k - p.coeff k) * z ^ k) (f z - p.eval z) := by
    simp only [sub_mul]
    exact (hfa z).sub (hasSum_coeff_mul_pow p z)
  refine ⟨p, ?_⟩
  rw [fockSq_of_hasSum hsub]
  refine (Summable.sum_add_tsum_nat_add'
    (f := fun k : ℕ ↦ ‖a k - p.coeff k‖ₑ ^ 2 * w k) (k := N)
    CompleteLattice.summable).symm.trans_lt ?_
  rw [Finset.sum_eq_zero fun k hk ↦ by simp [hcoeff, Finset.mem_range.1 hk], zero_add]
  simpa [hcoeff] using hN

end MZFock

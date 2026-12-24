/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Interpolation
public import MZFock.Distribution

/-!
# The two definitions of uniform interpolating families

The upper Riesz inequality in Definition 6.1 follows from the lower one, with a constant that does
not depend on `n`. In the disc `π|z|² ≤ n + √n` this is a consequence of the separation of the
points; outside of it, the polynomials are compared with functions of the Hardy space of the disc.

## Implementation notes

The paper states the equivalence without proof. The Hardy space appears only through circle averages
of polynomials and of functions that are holomorphic near the closed unit disc. In the duality
argument the orthogonality of `q - h` and `h` is obtained from one application of the mean value
property to a holomorphic function that vanishes at `0`, without splitting the sum that defines `h`.
The bound `‖y‖ ‖p‖` of Cauchy–Schwarz is replaced by the positivity of `‖y - M p‖²`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### Duality in the Hardy space of the disc -/

/-- The sum `∑ a_w κ_w` of the normalized Szegő kernels. -/
private noncomputable def szegoSum (s : Finset ℂ) (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ s, a w * (√(1 - ‖w‖ ^ 2) : ℝ) / (1 - conj w * z)

/-- The finite Blaschke product with the zeros `s`. -/
private noncomputable def blaschke (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, (z - w) / (1 - conj w * z)

/-- The function `h = ∑ ā_w (1 - |w|²)^{1/2} B(z) / (z - w)`, written without singularities. -/
private noncomputable def blaschkeDual (s : Finset ℂ) (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ s, conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ) / (1 - conj w * z) * blaschke (s.erase w) z

/-- Parseval's identity on the unit circle. -/
private lemma sum_sq_coeff_eq_circleAverage (p : ℂ[X]) :
    ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 =
      Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [← p.sum_sq_norm_coeff_eq_circleAverage]
  refine (Finset.sum_subset supp_subset_range_natDegree_succ fun k _ hk ↦ ?_).symm
  simp [notMem_support_iff.1 hk]

private lemma circleAverage_norm_add_sq {u v : ℂ → ℂ} (hu : ContinuousOn u (sphere 0 1))
    (hv : ContinuousOn v (sphere 0 1)) :
    Real.circleAverage (fun z ↦ ‖u z + v z‖ ^ 2) 0 1 =
      Real.circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 1 + Real.circleAverage (fun z ↦ ‖v z‖ ^ 2) 0 1 +
        2 * (Real.circleAverage (fun z ↦ v z * conj (u z)) 0 1).re := by
  have hu2 : CircleIntegrable (fun z ↦ ‖u z‖ ^ 2) 0 1 :=
    (hu.norm.pow 2).circleIntegrable zero_le_one
  have hv2 : CircleIntegrable (fun z ↦ ‖v z‖ ^ 2) 0 1 :=
    (hv.norm.pow 2).circleIntegrable zero_le_one
  have huv : CircleIntegrable (fun z ↦ v z * conj (u z)) 0 1 :=
    (hv.mul (Complex.continuous_conj.comp_continuousOn hu)).circleIntegrable zero_le_one
  have hre : CircleIntegrable (fun z ↦ (v z * conj (u z)).re) 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      (hv.mul (Complex.continuous_conj.comp_continuousOn hu))).circleIntegrable zero_le_one
  have hcomm : Real.circleAverage (fun z ↦ (v z * conj (u z)).re) 0 1 =
      (Real.circleAverage (fun z ↦ v z * conj (u z)) 0 1).re :=
    Complex.reCLM.circleAverage_comp_comm huv
  have h : (fun z ↦ ‖u z + v z‖ ^ 2) =
      (fun z ↦ ‖u z‖ ^ 2) + (fun z ↦ ‖v z‖ ^ 2) + (2 : ℝ) • fun z ↦ (v z * conj (u z)).re := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_add]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, Real.circleAverage_add (hu2.add hv2) (hre.const_smul),
    Real.circleAverage_add hu2 hv2, Real.circleAverage_smul, hcomm, smul_eq_mul]

private lemma one_sub_conj_mul_ne_zero {w z : ℂ} (h : ‖w‖ * ‖z‖ < 1) : 1 - conj w * z ≠ 0 := by
  intro h0
  have := congrArg (‖·‖) (sub_eq_zero.1 h0)
  rw [norm_one, norm_mul, Complex.norm_conj] at this
  linarith

/-- All the functions of the duality argument are holomorphic in a disc larger than the unit
disc. -/
private lemma exists_radius {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w ∈ s, ∀ z ∈ ball (0 : ℂ) ρ, 1 - conj w * z ≠ 0 := by
  have h : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), ∀ w ∈ s, ‖w‖ * ρ < 1 := by
    refine (Finset.eventually_all s).2 fun w hw ↦ nhdsWithin_le_nhds ?_
    exact (continuous_const.mul continuous_id).continuousAt.eventually_lt_const
      (by simpa using hs w hw)
  obtain ⟨ρ, hρ, hρ1⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ1, fun w hw z hz ↦ one_sub_conj_mul_ne_zero ?_⟩
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le (norm_nonneg w)).trans_lt (hρ w hw)

private lemma differentiableOn_szegoSum {s t : Finset ℂ} {a : ℂ → ℂ} {U : Set ℂ}
    (h : ∀ w ∈ s, ∀ z ∈ U, 1 - conj w * z ≠ 0) (hts : t ⊆ s) :
    DifferentiableOn ℂ (szegoSum t a) U := by
  unfold szegoSum
  refine DifferentiableOn.fun_sum fun w hw ↦ ?_
  exact (differentiableOn_const _).div (by fun_prop) (h w (hts hw))

private lemma differentiableOn_blaschke {s t : Finset ℂ} {U : Set ℂ}
    (h : ∀ w ∈ s, ∀ z ∈ U, 1 - conj w * z ≠ 0) (hts : t ⊆ s) :
    DifferentiableOn ℂ (blaschke t) U := by
  unfold blaschke
  refine DifferentiableOn.fun_finsetProd fun w hw ↦ ?_
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) (h w (hts hw))

private lemma differentiableOn_blaschkeDual {s : Finset ℂ} {a : ℂ → ℂ} {U : Set ℂ}
    (h : ∀ w ∈ s, ∀ z ∈ U, 1 - conj w * z ≠ 0) :
    DifferentiableOn ℂ (blaschkeDual s a) U := by
  unfold blaschkeDual
  refine DifferentiableOn.fun_sum fun w hw ↦ ?_
  exact ((differentiableOn_const _).div (by fun_prop) (h w hw)).mul
    (differentiableOn_blaschke h (s.erase_subset w))

private lemma norm_one_sub_conj_mul_of_norm_eq_one {w z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - conj w * z‖ = ‖z - w‖ := by
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have : 1 - conj w * z = z * conj (z - w) := by rw [map_sub]; linear_combination -hzz
  rw [this, norm_mul, Complex.norm_conj, hz, one_mul]

/-- On the unit circle `conj κ_w(z) = (1 - |w|²)^{1/2} z / (z - w)`. -/
private lemma conj_szegoSum {s : Finset ℂ} {a : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) :
    conj (szegoSum s a z) =
      ∑ w ∈ s, conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ) * (z / (z - w)) := by
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hzz
  simp only [szegoSum, map_sum, map_div₀, map_mul, map_sub, map_one, Complex.conj_conj,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have : 1 - w * conj z = (z - w) / z := by
    rw [eq_div_iff hz0]; linear_combination (-w) * hzz
  rw [this, div_div_eq_mul_div, mul_div_assoc]

private lemma norm_blaschke {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blaschke s z‖ = 1 := by
  rw [blaschke, norm_prod]
  refine Finset.prod_eq_one fun w hw ↦ ?_
  have : z - w ≠ 0 := sub_ne_zero.2 fun h ↦ (hs w hw).ne (h ▸ hz)
  rw [norm_div, norm_one_sub_conj_mul_of_norm_eq_one hz, div_self (norm_ne_zero_iff.2 this)]

/-- On the unit circle `h = B · conj y / z`. -/
private lemma blaschkeDual_eq {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) {a : ℂ → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) : blaschkeDual s a z = blaschke s z * conj (szegoSum s a z) * conj z := by
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  rw [conj_szegoSum hz, blaschkeDual, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have h0 : z - w ≠ 0 := sub_ne_zero.2 fun h ↦ (hs w hw).ne (h ▸ hz)
  have hB : blaschke s z = (z - w) / (1 - conj w * z) * blaschke (s.erase w) z :=
    (Finset.mul_prod_erase s _ hw).symm
  have hc : (z - w) * (z / (z - w)) * conj z = 1 := by rw [mul_div_cancel₀ _ h0, hzz]
  rw [hB]
  linear_combination (-(conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ) / (1 - conj w * z) *
    blaschke (s.erase w) z)) * hc

private lemma norm_sub_le_norm_one_sub_conj_mul {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - v‖ ≤ ‖1 - conj v * w‖ := by
  have h : ‖1 - conj v * w‖ ^ 2 - ‖w - v‖ ^ 2 = (1 - ‖v‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have hv2 : 0 ≤ 1 - ‖v‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg v) hv)
  have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) hw)
  exact le_of_sq_le_sq (by linarith [mul_nonneg hv2 hw2]) (norm_nonneg _)

/-- `(1 - |μ|²) |h(μ)|² ≤ |a_μ|²`. -/
private lemma one_sub_sq_mul_norm_blaschkeDual_le {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1)
    (a : ℂ → ℂ) {μ : ℂ} (hμ : μ ∈ s) :
    (1 - ‖μ‖ ^ 2) * ‖blaschkeDual s a μ‖ ^ 2 ≤ ‖a μ‖ ^ 2 := by
  have h1 : 0 < 1 - ‖μ‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg μ) (hs μ hμ) two_ne_zero)
  have hval : blaschkeDual s a μ =
      conj (a μ) * (√(1 - ‖μ‖ ^ 2) : ℝ) / (1 - conj μ * μ) * blaschke (s.erase μ) μ := by
    refine Finset.sum_eq_single_of_mem μ hμ fun w _ hw ↦ ?_
    have : blaschke (s.erase w) μ = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hw.symm, hμ⟩) (by simp)
    rw [this, mul_zero]
  have hB : ‖blaschke (s.erase μ) μ‖ ≤ 1 := by
    rw [blaschke, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun v hv ↦ ?_
    rw [norm_div]
    exact div_le_one_of_le₀ (norm_sub_le_norm_one_sub_conj_mul
      (hs v (Finset.mem_of_mem_erase hv)).le (hs μ hμ).le) (norm_nonneg _)
  have hden : ‖1 - conj μ * μ‖ = 1 - ‖μ‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg h1.le]
  have hle : ‖blaschkeDual s a μ‖ ≤ ‖a μ‖ * √(1 - ‖μ‖ ^ 2) / (1 - ‖μ‖ ^ 2) := by
    rw [hval, norm_mul, norm_div, norm_mul, Complex.norm_conj,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), hden]
    exact mul_le_of_le_one_right (by positivity) hB
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) h1.le).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
  field_simp

/-- Division of a holomorphic function by the polynomial which has its zeros at `s`. -/
private lemma exists_eq_prod_mul {U : Set ℂ} (hU : IsOpen U) (s : Finset ℂ) (hs : ↑s ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (h0 : ∀ w ∈ s, f w = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z, f z = (∏ w ∈ s, (z - w)) * g z := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp⟩
  | insert b t hb ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hs
    have hfac (z : ℂ) : f z = (z - b) * dslope f b z := by
      rw [← smul_eq_mul, sub_smul_dslope, h0 b (Finset.mem_insert_self _ _), sub_zero]
    obtain ⟨g, hg, hfg⟩ := ih hs.2
      ((Complex.differentiableOn_dslope (hU.mem_nhds hs.1)).2 hf) fun w hw ↦ by
        have h := hfac w
        rw [h0 w (Finset.mem_insert_of_mem hw), eq_comm, mul_eq_zero, sub_eq_zero] at h
        exact h.resolve_left fun hwb ↦ hb (hwb ▸ hw)
    exact ⟨g, hg, fun z ↦ by rw [hfac z, hfg z, Finset.prod_insert hb, mul_assoc]⟩

/-- `q - h` is orthogonal to `h` if `q = h` on `s`. -/
private lemma circleAverage_sub_mul_conj_blaschkeDual {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1)
    (a : ℂ → ℂ) (q : ℂ[X]) (hq : ∀ w ∈ s, q.eval w = blaschkeDual s a w) :
    Real.circleAverage
      (fun z ↦ (q.eval z - blaschkeDual s a z) * conj (blaschkeDual s a z)) 0 1 = 0 := by
  obtain ⟨ρ, hρ, hne⟩ := exists_radius hs
  have hsub : (s : Set ℂ) ⊆ ball 0 ρ := fun w hw ↦ mem_ball_zero_iff.2 ((hs w hw).trans hρ)
  obtain ⟨g, hg, hfg⟩ := exists_eq_prod_mul isOpen_ball s hsub
    (q.differentiable.differentiableOn.sub (differentiableOn_blaschkeDual (a := a) hne))
    (fun w hw ↦ sub_eq_zero.2 (hq w hw))
  set F : ℂ → ℂ := fun z ↦ g z * (∏ w ∈ s, (1 - conj w * z)) * z * szegoSum s a z with hF
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) :=
    ((hg.mul (DifferentiableOn.fun_finsetProd fun _ _ ↦ by fun_prop)).mul (by fun_prop)).mul
      (differentiableOn_szegoSum hne subset_rfl)
  have h1 : |(1 : ℝ)| = 1 := abs_one
  rw [Real.circleAverage_congr_sphere (f₂ := F)]
  · rw [(hFd.diffContOnCl_ball (c := 0) (R := |(1 : ℝ)|)
      (h1.symm ▸ closedBall_subset_ball hρ)).circleAverage]
    simp [hF]
  intro z hz
  rw [h1, mem_sphere_zero_iff_norm] at hz
  have hB : blaschke s z * conj (blaschke s z) = 1 := by
    rw [Complex.mul_conj', norm_blaschke hs hz]; simp
  have hP : (∏ w ∈ s, (z - w)) = blaschke s z * ∏ w ∈ s, (1 - conj w * z) := by
    rw [blaschke, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw ↦ (div_mul_cancel₀ _ ?_).symm
    exact hne w hw z (mem_ball_zero_iff.2 (hz ▸ hρ))
  have hfg' : q.eval z - blaschkeDual s a z = (∏ w ∈ s, (z - w)) * g z := hfg z
  have hc : conj (blaschkeDual s a z) = conj (blaschke s z) * szegoSum s a z * z := by
    rw [blaschkeDual_eq hs hz, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
  simp only [hF]
  rw [hfg', hc, hP]
  linear_combination ((∏ w ∈ s, (1 - conj w * z)) * g z * szegoSum s a z * z) * hB

/-- `‖∑ a_w κ_w‖² ≤ M ∑ |a_w|²` in the Hardy space. -/
private lemma circleAverage_norm_szegoSum_sq_le {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a : ℂ → ℂ, ∃ q : ℂ[X], (∀ w ∈ s, q.eval w = a w) ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ ^ 2 ≤
        M * ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖a w‖ ^ 2) (a : ℂ → ℂ) :
    Real.circleAverage (fun z ↦ ‖szegoSum s a z‖ ^ 2) 0 1 ≤ M * ∑ w ∈ s, ‖a w‖ ^ 2 := by
  obtain ⟨q, hq, hqM⟩ := h (blaschkeDual s a)
  obtain ⟨ρ, hρ, hne⟩ := exists_radius hs
  have hcont : ContinuousOn (blaschkeDual s a) (sphere 0 1) :=
    (differentiableOn_blaschkeDual hne).continuousOn.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball hρ))
  have heq : Real.circleAverage (fun z ↦ ‖szegoSum s a z‖ ^ 2) 0 1 =
      Real.circleAverage (fun z ↦ ‖blaschkeDual s a z‖ ^ 2) 0 1 := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    simp only [blaschkeDual_eq hs hz, norm_mul, norm_blaschke hs hz, Complex.norm_conj, hz,
      one_mul, mul_one]
  have hpyth := circleAverage_norm_add_sq (v := fun z ↦ q.eval z - blaschkeDual s a z) hcont
    (q.continuous.continuousOn.sub hcont)
  simp only [add_sub_cancel, circleAverage_sub_mul_conj_blaschkeDual hs a q hq, Complex.zero_re,
    mul_zero, add_zero] at hpyth
  have hpos : 0 ≤ Real.circleAverage (fun z ↦ ‖q.eval z - blaschkeDual s a z‖ ^ 2) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  rw [heq]
  refine le_trans (by linarith) ((sum_sq_coeff_eq_circleAverage q).symm.le.trans (hqM.trans ?_))
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w hw ↦ one_sub_sq_mul_norm_blaschkeDual_le hs a hw) hM

/-- By Cauchy's formula, the circle average of `p · conj (∑ a_w κ_w)` is
`∑ ā_w (1 - |w|²)^{1/2} p(w)`. -/
private lemma circleAverage_eval_mul_conj_szegoSum {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1)
    (a : ℂ → ℂ) (p : ℂ[X]) :
    Real.circleAverage (fun z ↦ p.eval z * conj (szegoSum s a z)) 0 1 =
      ∑ w ∈ s, conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ) * p.eval w := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hint (w : ℂ) (hw : w ∈ s) :
      CircleIntegrable (fun z ↦ (conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ)) •
        (((z - 0) / (z - w)) • p.eval z)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.fun_smul ?_)
    refine ((continuousOn_id.sub continuousOn_const).div (by fun_prop) fun z hz ↦ ?_).fun_smul
      p.continuous.continuousOn
    rw [mem_sphere_zero_iff_norm] at hz
    exact sub_ne_zero.2 fun h ↦ (hs w hw).ne (h ▸ hz)
  rw [Real.circleAverage_congr_sphere (f₂ := fun z ↦ ∑ w ∈ s,
      (conj (a w) * (√(1 - ‖w‖ ^ 2) : ℝ)) • (((z - 0) / (z - w)) • p.eval z)),
    Real.circleAverage_fun_sum hint]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Real.circleAverage_fun_smul,
      (p.differentiable.diffContOnCl (s := ball 0 |(1 : ℝ)|)).circleAverage_smul_div
        (by simpa using hs w hw), smul_eq_mul]
  intro z hz
  rw [h1, mem_sphere_zero_iff_norm] at hz
  simp only [conj_szegoSum hz, Finset.mul_sum, smul_eq_mul, sub_zero]
  exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- For finitely many points of the unit disc, interpolation in the Hardy space by polynomials, with
the constant `M`, implies the upper sampling inequality with the same constant. -/
theorem sum_one_sub_sq_mul_norm_sq_le {s : Finset ℂ} (hs : ∀ w ∈ s, ‖w‖ < 1) {M : ℝ} (hM : 0 < M)
    (h : ∀ a : ℂ → ℂ, ∃ q : ℂ[X], (∀ w ∈ s, q.eval w = a w) ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ ^ 2 ≤
        M * ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖a w‖ ^ 2) (p : ℂ[X]) :
    ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖p.eval w‖ ^ 2 ≤
      M * ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 := by
  set a : ℂ → ℂ := fun w ↦ (√(1 - ‖w‖ ^ 2) : ℝ) * p.eval w with ha
  have hr (w : ℂ) (hw : w ∈ s) : √(1 - ‖w‖ ^ 2) ^ 2 = 1 - ‖w‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) (hs w hw).le))
  have hS : ∑ w ∈ s, (1 - ‖w‖ ^ 2) * ‖p.eval w‖ ^ 2 = ∑ w ∈ s, ‖a w‖ ^ 2 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [ha, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), hr w hw]
  have hcross : Real.circleAverage (fun z ↦ p.eval z * conj (szegoSum s a z)) 0 1 =
      (∑ w ∈ s, ‖a w‖ ^ 2 : ℝ) := by
    rw [circleAverage_eval_mul_conj_szegoSum hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_assoc]
  obtain ⟨ρ, hρ, hne⟩ := exists_radius hs
  have hy : ContinuousOn (szegoSum s a) (sphere 0 1) :=
    (differentiableOn_szegoSum hne subset_rfl).continuousOn.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball hρ))
  have hexp := circleAverage_norm_add_sq (v := fun z ↦ (-M : ℂ) * p.eval z) hy
    (continuousOn_const.mul p.continuous.continuousOn)
  have h1 : Real.circleAverage (fun z ↦ ‖(-M : ℂ) * p.eval z‖ ^ 2) 0 1 =
      M ^ 2 * ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 := by
    simp only [norm_mul, norm_neg, Complex.norm_of_nonneg hM.le, mul_pow]
    rw [sum_sq_coeff_eq_circleAverage, ← smul_eq_mul, ← Real.circleAverage_fun_smul]
    rfl
  have h2 : Real.circleAverage (fun z ↦ (-M : ℂ) * p.eval z * conj (szegoSum s a z)) 0 1 =
      (-M : ℂ) * (∑ w ∈ s, ‖a w‖ ^ 2 : ℝ) := by
    rw [show (fun z ↦ (-M : ℂ) * p.eval z * conj (szegoSum s a z)) =
        fun z ↦ (-M : ℂ) • (p.eval z * conj (szegoSum s a z)) from
      funext fun z ↦ mul_assoc _ _ _, Real.circleAverage_fun_smul, hcross, smul_eq_mul]
  have h3 (x : ℝ) : (-(M : ℂ) * x).re = -M * x := by simp
  rw [h1, h2, h3] at hexp
  have hpos : 0 ≤ Real.circleAverage
      (fun z ↦ ‖szegoSum s a z + (-M : ℂ) * p.eval z‖ ^ 2) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  have hy2 := circleAverage_norm_szegoSum_sq_le hs hM.le h a
  rw [hS]
  refine le_of_mul_le_mul_left ?_ hM
  linear_combination hpos + hexp + hy2

/-! ### The upper Riesz inequality -/

/-- A set with at most `N` points satisfies the upper inequality with the constant `N`, by the
reproducing property. -/
private lemma sampleSum_le_of_encard_le {n N : ℕ} {Λ : Set ℂ} (h : Λ.encard ≤ N) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    sampleSum (fockKernelN n) Λ (fun z ↦ p.eval z) ≤ N * fockSq fun z ↦ p.eval z := by
  have hle (w : Λ) : ‖p.eval (w : ℂ)‖ₑ ^ 2 / ‖fockKernelN n w w‖ₑ ≤
      fockSq fun z ↦ p.eval z :=
    ENNReal.div_le_of_le_mul (enorm_eval_sq_le hp w)
  refine (tsum_le_tsum hle).trans ?_
  rw [ENNReal.tsum_set_const]
  gcongr
  exact_mod_cast h

/-- The points of a lower Riesz sequence in the disc `π|z|² ≤ n + √n` are uniformly separated. -/
private lemma isSeparatedBy_of_lowerRiesz {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {n : ℕ}
    {Λ : Set ℂ} (h : LowerRiesz A (fockKernelN n) Λ)
    (hK : ∀ z ∈ Λ, c * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖) :
    IsSeparatedBy √(c * A / Real.pi) Λ := by
  intro l hl m hm hlm
  obtain ⟨p, -, hpv, hpn⟩ :=
    (lowerRiesz_iff_interpolation hA).1 h (fun w ↦ if w = l then 1 else 0)
  have hsum : ∑' w : Λ, ‖(if (w : ℂ) = l then 1 else 0 : ℂ)‖ₑ ^ 2 = 1 := by
    rw [tsum_eq_single ⟨l, hl⟩ fun w hw ↦ ?_]
    · simp
    · simp [show (w : ℂ) ≠ l from fun e ↦ hw (Subtype.ext e)]
  rw [hsum, mul_one] at hpn
  have hpos (w : ℂ) : 0 < √‖fockKernelN n w w‖ := Real.sqrt_pos.2 (norm_fockKernelN_self_pos n w)
  have hl1 : p.eval l = (√‖fockKernelN n l l‖ : ℝ) := by
    have := hpv l hl
    rwa [ite_eq_left rfl, div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (hpos l).ne')] at this
  have hm0 : p.eval m = 0 := by
    have := hpv m hm
    rwa [ite_eq_right hlm.symm, div_eq_zero_iff,
      or_iff_left (Complex.ofReal_ne_zero.2 (hpos m).ne')] at this
  have hlip := abs_norm_mul_exp_sub_le (memFock_eval p) l m
  rw [hl1, hm0, norm_zero, zero_mul, sub_zero, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity)] at hlip
  have hsq : √c ≤ √‖fockKernelN n l l‖ * Real.exp (-(Real.pi * ‖l‖ ^ 2 / 2)) := by
    have he : Real.exp (-(Real.pi * ‖l‖ ^ 2 / 2)) =
        √(Real.exp (-(Real.pi * ‖l‖ ^ 2))) := by
      rw [← Real.exp_half, neg_div]
    rw [he, ← Real.sqrt_mul (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have := hK l hl
    rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_pos _).le] at this
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hN : (fockSq fun z ↦ p.eval z).toReal ≤ A⁻¹ :=
    ENNReal.toReal_le_of_le_ofReal (inv_nonneg.2 hA.le) hpn
  have hfin' : √c ≤ √Real.pi * dist l m * √A⁻¹ := by
    rw [dist_eq_norm]
    exact hsq.trans (hlip.trans (by gcongr))
  rw [Real.sqrt_le_left dist_nonneg, div_le_iff₀ Real.pi_pos]
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin' 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (inv_nonneg.2 hA.le), ← div_eq_mul_inv, le_div_iff₀ hA] at this
  linarith

/-- The upper inequality for the points in the disc `π|z|² ≤ n + √n`. -/
private lemma sampleSum_inner_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {n : ℕ} {Λ : Set ℂ}
    (h : LowerRiesz A (fockKernelN n) Λ)
    (hK : ∀ z ∈ Λ, c * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖) (p : ℂ[X]) :
    sampleSum (fockKernelN n) Λ (fun z ↦ p.eval z) ≤
      ENNReal.ofReal (c⁻¹ * tailConst (√(c * A / Real.pi) / 2)) *
        fockSq fun z ↦ p.eval z := by
  have hδ : 0 < √(c * A / Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have hsep := isSeparatedBy_of_lowerRiesz hA hc h hK
  have ht := sampleSum_le_fockSq_of_iUnion (Λ := Λ) p.differentiable hδ (K := 1)
    (P := fun _ ↦ Λ) (fun _ ↦ hsep) (subset_iUnion (fun _ : Fin 1 ↦ Λ) 0)
  rw [Nat.cast_one, mul_one] at ht
  refine (sampleSum_le_mul_of_kernel_le hc hK).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), mul_assoc]
  gcongr

/-- The weight `n! / (nʲ (n - j)!)`. -/
private noncomputable def weight (n j : ℕ) : ℝ := n.descFactorial j / (n : ℝ) ^ j

private lemma weight_pos {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) : 0 < weight n j := by
  have h1 : 0 < n.descFactorial j := Nat.pos_of_ne_zero (by simp [Nat.descFactorial_eq_zero_iff_lt,
    hj])
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold weight
  positivity

private lemma weight_le_one (n j : ℕ) : weight n j ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast n.descFactorial_le_pow j

private lemma one_sub_le_weight {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) :
    1 - (j : ℝ) * (j - 1) / (2 * n) ≤ weight n j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have hjn : j ≤ n := by omega
    have hrec : weight n (j + 1) = weight n j * (1 - j / n) := by
      rw [weight, weight, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjn, pow_succ]
      field_simp
    have h1 : 0 ≤ 1 - (j : ℝ) / n := by
      rw [sub_nonneg, div_le_one hn0]; exact_mod_cast hjn
    have h2 : 0 ≤ (j : ℝ) * (j - 1) := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        exact mul_nonneg (by positivity) (by linarith)
    rw [hrec]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hjn) h1)
    have key : (1 - (j : ℝ) * (j - 1) / (2 * n)) * (1 - j / n) =
        1 - ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / (2 * n) +
          j * (j - 1) * j / (2 * n ^ 2) := by
      push_cast; field_simp; ring
    rw [key]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg h2 (by positivity)) (by positivity))

/-- `W(t) (1 - t) ≥ 1/4` for `W(t) = ∑_{j ≤ n} wⱼ tʲ` and `t ≤ (1 + 1/√n)⁻¹`. -/
private lemma quarter_le_weight_sum {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * (1 + 1 / √n) ≤ 1) :
    1 / 4 ≤ (∑ j ∈ Finset.range (n + 1), weight n j * t ^ j) * (1 - t) := by
  set m := n.sqrt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  have hmn : m ≤ n := n.sqrt_le_self
  have ht1 : t ≤ 1 :=
    (le_mul_of_one_le_right ht0 (le_add_of_nonneg_right (by positivity))).trans ht
  have hm1 : √n ≤ (m + 1 : ℕ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hpow : t ^ (m + 1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (1 + 1 / √n) ^ (m + 1) := by
      refine le_trans ?_ (one_add_mul_le_pow (le_trans (by norm_num)
        (show (0 : ℝ) ≤ 1 / √n by positivity)) (m + 1))
      have : 1 ≤ ((m + 1 : ℕ) : ℝ) * (1 / √n) := by
        rw [mul_one_div, one_le_div hsq]; exact hm1
      linarith
    have h3 := pow_le_one₀ (n := m + 1) (mul_nonneg ht0 (by positivity)) ht
    rw [mul_pow] at h3
    have := mul_le_mul_of_nonneg_left h2 (pow_nonneg ht0 (m + 1))
    linarith
  have hhalf (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : 1 / 2 * t ^ j ≤ weight n j * t ^ j := by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (one_sub_le_weight hn (hj.trans hmn)))
      (pow_nonneg ht0 j)
    have h1 : (j : ℝ) * j ≤ n := by
      exact_mod_cast (Nat.mul_le_mul hj hj).trans n.sqrt_le
    have h2 : (j : ℝ) * (j - 1) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show (0 : ℝ) ≤ j by positivity]
    linarith
  have hsum : 1 / 2 * ∑ j ∈ Finset.range (m + 1), t ^ j ≤
      ∑ j ∈ Finset.range (n + 1), weight n j * t ^ j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hhalf).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) fun j hj _ ↦ ?_)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact mul_nonneg (weight_pos hn hj).le (pow_nonneg ht0 j)
  have := mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 ht1)
  rw [mul_assoc, geom_sum_mul_neg] at this
  linarith

/-- The polynomial `q` with `p(λ) = λⁿ q(√(n/π) / λ)`. -/
private noncomputable def reflectPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (p.coeff (n - j) * (√(Real.pi / n) : ℝ) ^ j) * X ^ j

private lemma eval_eq_pow_mul_eval_reflectPoly {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) {l : ℂ} (hl : l ≠ 0) :
    p.eval l = l ^ n * (reflectPoly n p).eval ((√(n / Real.pi) : ℝ) / l) := by
  have h1 : √(Real.pi / n) * √(n / Real.pi) = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ this, div_self Real.pi_ne_zero,
      Real.sqrt_one]
  have h2 : ((√(Real.pi / n) : ℝ) : ℂ) * (√(n / Real.pi) : ℝ) = 1 := by exact_mod_cast h1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Finset.sum_range_reflect, reflectPoly,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have h3 : l ^ n = l ^ (n - j) * l ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [Nat.succ_sub_one, eval_mul, eval_C, eval_pow, eval_X, h3, div_pow]
  field_simp
  rw [mul_assoc, ← mul_pow, h2, one_pow, mul_one]

/-- `(n!/πⁿ) ‖q‖²_{H²} ≤ ‖p‖²`. -/
private lemma sum_sq_coeff_reflectPoly_le {n : ℕ} (hn : 1 ≤ n) (p : ℂ[X]) :
    n.factorial / Real.pi ^ n *
        ∑ k ∈ Finset.range ((reflectPoly n p).natDegree + 1), ‖(reflectPoly n p).coeff k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hdeg : (reflectPoly n p).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hcoeff (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (reflectPoly n p).coeff j = p.coeff (n - j) * (√(Real.pi / n) : ℝ) ^ j := by
    rw [reflectPoly, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left hj]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hdeg)) fun _ _ _ ↦ sq_nonneg _) (by positivity)).trans ?_
  rw [← Finset.sum_range_reflect (fun k ↦ ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfac : (n.factorial : ℝ) = (n - j).factorial * n.descFactorial j := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hjn).symm
  have hpi : Real.pi ^ n = Real.pi ^ (n - j) * Real.pi ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have key : n.factorial / Real.pi ^ n * (Real.pi / n) ^ j =
      (n - j).factorial / Real.pi ^ (n - j) * weight n j := by
    rw [weight, hfac, hpi, div_pow]
    field_simp
  rw [Nat.succ_sub_one, hcoeff j hj, norm_mul, norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_right_comm,
    Real.sq_sqrt (by positivity), mul_left_comm, key]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (weight_le_one n j))
    (sq_nonneg _)

/-- `kₙ(λ, λ) = (xⁿ/n!) W(n/x)` with `x = π|λ|²`. -/
private lemma norm_fockKernelN_self_eq_weight {n : ℕ} (hn : 1 ≤ n) {l : ℂ} (hl : l ≠ 0) :
    ‖fockKernelN n l l‖ = (Real.pi * ‖l‖ ^ 2) ^ n / n.factorial *
      ∑ j ∈ Finset.range (n + 1), weight n j * (n / (Real.pi * ‖l‖ ^ 2)) ^ j := by
  have hx : 0 < Real.pi * ‖l‖ ^ 2 := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.2 hl) 2)
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set x := Real.pi * ‖l‖ ^ 2 with hxdef
  have h : fockKernelN n l l = (∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial : ℝ) := by
    rw [fockKernelN, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj', hxdef]
    push_cast
    rfl
  rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfac : (n.factorial : ℝ) = (n - j).factorial * n.descFactorial j := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hjn).symm
  have hd : (n.descFactorial j : ℝ) ≠ 0 := by
    exact_mod_cast (by simp [Nat.descFactorial_eq_zero_iff_lt, hjn] : n.descFactorial j ≠ 0)
  have hpow : x ^ n = x ^ (n - j) * x ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [Nat.succ_sub_one, weight, hfac, hpow, div_pow]
  field_simp

/-- Outside of the disc `π|z|² ≤ n + √n` the points `ζ = √(n/π)/λ` lie in the unit disc, and
`|p(λ)|² / kₙ(λ, λ)` is `(n!/πⁿ) |a|² / W(|ζ|²)` if `p(λ) = λⁿ a`. -/
private lemma outer_point {n : ℕ} (hn : 1 ≤ n) {l : ℂ} (hl : n + √n < Real.pi * ‖l‖ ^ 2) :
    l ≠ 0 ∧ ‖(√(n / Real.pi) : ℝ) / l‖ < 1 ∧ ∀ a : ℂ,
      ∃ W : ℝ, 0 < W ∧ 1 / 4 ≤ W * (1 - ‖(√(n / Real.pi) : ℝ) / l‖ ^ 2) ∧
        ‖l ^ n * a‖ ^ 2 / ‖fockKernelN n l l‖ = n.factorial / Real.pi ^ n * (‖a‖ ^ 2 / W) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  have hx : 0 < Real.pi * ‖l‖ ^ 2 := lt_trans (by positivity) hl
  have hl0 : l ≠ 0 := by rintro rfl; simp at hx
  set t := ‖(√(n / Real.pi) : ℝ) / l‖ ^ 2 with htdef
  have ht : t = n / (Real.pi * ‖l‖ ^ 2) := by
    rw [htdef, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), div_div]
  have ht0 : 0 ≤ t := sq_nonneg _
  have htle : t * (1 + 1 / √n) ≤ 1 := by
    have h1 : (n : ℝ) * (1 + 1 / √n) = n + √n := by
      rw [mul_add, mul_one, mul_one_div, Real.div_sqrt]
    rw [ht, div_mul_eq_mul_div, div_le_one hx, h1]
    exact hl.le
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hx]; exact lt_trans (lt_add_of_pos_right _ hsq) hl
  refine ⟨hl0, (sq_lt_one_iff₀ (norm_nonneg _)).1 ht1, fun a ↦ ?_⟩
  have hq := quarter_le_weight_sum hn ht0 htle
  have hW : 0 < ∑ j ∈ Finset.range (n + 1), weight n j * t ^ j :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hq) (sub_nonneg.2 ht1.le)
  refine ⟨_, hW, hq, ?_⟩
  have hnorm : ‖l ^ n * a‖ ^ 2 = (‖l‖ ^ 2) ^ n * ‖a‖ ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow, pow_right_comm]
  have : ‖l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hl0)
  rw [hnorm, norm_fockKernelN_self_eq_weight hn hl0, ← ht, mul_pow]
  field_simp

/-- Interpolation in `𝒫ₙ` at the points outside of the disc gives interpolation in the Hardy space
at the points `ζ = √(n/π)/λ`, with the constant `4/A`. -/
private lemma hardy_interpolation {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) (s : Finset ℂ)
    (hs : ∀ l ∈ s, n + √n < Real.pi * ‖l‖ ^ 2) (h : LowerRiesz A (fockKernelN n) s)
    (a : ℂ → ℂ) :
    ∃ q : ℂ[X], (∀ w ∈ s.image fun l : ℂ ↦ (√(n / Real.pi) : ℝ) / l, q.eval w = a w) ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ ^ 2 ≤
        4 / A * ∑ w ∈ s.image fun l : ℂ ↦ (√(n / Real.pi) : ℝ) / l, (1 - ‖w‖ ^ 2) * ‖a w‖ ^ 2 := by
  set ζ : ℂ → ℂ := fun l ↦ (√(n / Real.pi) : ℝ) / l with hζ
  have hr : ((√(n / Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos (by exact_mod_cast hn) Real.pi_pos)).ne'
  have hinj : InjOn ζ s := fun x _ y _ hxy ↦ inv_injective (mul_left_cancel₀ hr hxy)
  have hpos (w : ℂ) : 0 < √‖fockKernelN n w w‖ := Real.sqrt_pos.2 (norm_fockKernelN_self_pos n w)
  set b : ℂ → ℂ := fun l ↦ l ^ n * a (ζ l) / (√‖fockKernelN n l l‖ : ℝ) with hb
  obtain ⟨p, hp, hpv, hpn⟩ := (lowerRiesz_iff_interpolation hA).1 h b
  have hpl (l : ℂ) (hl : l ∈ s) : p.eval l = l ^ n * a (ζ l) := by
    have := hpv l hl
    rwa [hb, div_left_inj₀ (Complex.ofReal_ne_zero.2 (hpos l).ne')] at this
  refine ⟨reflectPoly n p, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
    have hl0 := (outer_point hn (hs l hl)).1
    refine mul_left_cancel₀ (pow_ne_zero n hl0) ?_
    rw [← hpl l hl, eval_eq_pow_mul_eval_reflectPoly hn hp hl0]
  have hnorm : ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k) ≤
      A⁻¹ * ∑ l ∈ s, ‖b l‖ ^ 2 := by
    rw [fockSq_eval hp, Finset.tsum_subtype' s fun w ↦ ‖b w‖ₑ ^ 2] at hpn
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hpn
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hA.le)] at hpn
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.2 hA.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).1 hpn
  have hbl : ∑ l ∈ s, ‖b l‖ ^ 2 ≤ n.factorial / Real.pi ^ n *
      (4 * ∑ l ∈ s, (1 - ‖ζ l‖ ^ 2) * ‖a (ζ l)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨W, hW, hq, heq⟩ := (outer_point hn (hs l hl)).2.2 (a (ζ l))
    rw [hb, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (norm_nonneg _), heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hW]
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖a (ζ l)‖)
    simp only [hζ] at this ⊢
    linear_combination 4 * this
  have hc : (0 : ℝ) < n.factorial / Real.pi ^ n := by
    have := Real.pi_pos
    have := n.factorial_pos
    positivity
  rw [Finset.sum_image hinj]
  refine le_of_mul_le_mul_left ?_ hc
  refine ((sum_sq_coeff_reflectPoly_le hn p).trans (hnorm.trans
    (mul_le_mul_of_nonneg_left hbl (inv_nonneg.2 hA.le)))).trans_eq ?_
  ring

/-- The upper inequality for the points outside of the disc `π|z|² ≤ n + √n`. -/
private lemma sum_outer_le {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) (s : Finset ℂ)
    (hs : ∀ l ∈ s, n + √n < Real.pi * ‖l‖ ^ 2) (h : LowerRiesz A (fockKernelN n) s) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    ∑ l ∈ s, ‖p.eval l‖ ^ 2 / ‖fockKernelN n l l‖ ≤
      16 / A * ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k) := by
  set ζ : ℂ → ℂ := fun l ↦ (√(n / Real.pi) : ℝ) / l with hζ
  set q := reflectPoly n p with hqdef
  have hr : ((√(n / Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (div_pos (by exact_mod_cast hn) Real.pi_pos)).ne'
  have hinj : InjOn ζ s := fun x _ y _ hxy ↦ inv_injective (mul_left_cancel₀ hr hxy)
  have hdisc : ∀ w ∈ s.image ζ, ‖w‖ < 1 := fun w hw ↦ by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
    exact (outer_point hn (hs l hl)).2.1
  have hc : (0 : ℝ) ≤ n.factorial / Real.pi ^ n := by
    have := Real.pi_pos
    positivity
  have hdual := sum_one_sub_sq_mul_norm_sq_le hdisc (div_pos four_pos hA)
    (hardy_interpolation hA hn s hs h) q
  rw [Finset.sum_image hinj] at hdual
  have hterm (l : ℂ) (hl : l ∈ s) : ‖p.eval l‖ ^ 2 / ‖fockKernelN n l l‖ ≤
      n.factorial / Real.pi ^ n * (4 * ((1 - ‖ζ l‖ ^ 2) * ‖q.eval (ζ l)‖ ^ 2)) := by
    obtain ⟨hl0, -, hrest⟩ := outer_point hn (hs l hl)
    obtain ⟨W, hW, hq, heq⟩ := hrest (q.eval (ζ l))
    rw [eval_eq_pow_mul_eval_reflectPoly hn hp hl0, heq]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [div_le_iff₀ hW]
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖q.eval (ζ l)‖)
    simp only [hζ] at this ⊢
    linear_combination 4 * this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdual zero_le_four) hc).trans ?_
  have := mul_le_mul_of_nonneg_left (sum_sq_coeff_reflectPoly_le hn p)
    (show (0 : ℝ) ≤ 16 / A by positivity)
  refine le_trans (le_of_eq ?_) this
  rw [hqdef]
  ring

/-- The upper inequality, with a constant that does not depend on `n`. -/
private lemma upperMZ_of_lowerRiesz {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hK : ∀ (n : ℕ) (z : ℂ), Real.pi * ‖z‖ ^ 2 ≤ n + √n * 1 →
      c * ‖fockKernel z z‖ ≤ ‖fockKernelN n z z‖) {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ}
    (h : LowerRiesz A (fockKernelN n) Λ) :
    UpperMZ (c⁻¹ * tailConst (√(c * A / Real.pi) / 2) + 16 / A) n Λ := by
  intro p hp
  have hfin : Λ.Finite := finite_of_encard_le_coe (encard_le_of_lowerRiesz hA h)
  set Λ₁ := {z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ n + √n} 
  set s := (hfin.subset (sdiff_subset (t := Λ₁))).toFinset
  have hs : (s : Set ℂ) = Λ \ Λ₁ := Finite.coe_toFinset _
  have hsub : Λ₁ ⊆ Λ := sep_subset _ _
  have hmono {t : Set ℂ} (ht : t ⊆ Λ) : LowerRiesz A (fockKernelN n) t :=
    fun u hu a ↦ h u (hu.trans ht) a
  have h1 := sampleSum_inner_le hA hc (hmono hsub)
    (fun z hz ↦ hK n z (by rw [mul_one]; exact hz.2)) p
  have h2 : sampleSum (fockKernelN n) (s : Set ℂ) (fun z ↦ p.eval z) ≤
      ENNReal.ofReal (16 / A) * fockSq fun z ↦ p.eval z := by
    rw [sampleSum_coe_finset s fun a _ ↦ norm_pos_iff.1 (norm_fockKernelN_self_pos n a),
      fockSq_eval hp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (sum_outer_le hA hn s (fun l hl ↦ ?_)
      (hmono (hs ▸ sdiff_subset)) hp)
    rw [← Finset.mem_coe, hs] at hl
    exact lt_of_not_ge fun hle ↦ hl.2 ⟨hl.1, hle⟩
  have hunion : Λ = Λ₁ ∪ (s : Set ℂ) := by rw [hs, union_sdiff_cancel hsub]
  have ht : 0 ≤ tailConst (√(c * A / Real.pi) / 2) := by unfold tailConst; positivity
  rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hc.le) ht) (by positivity), add_mul]
  calc sampleSum (fockKernelN n) Λ (fun z ↦ p.eval z)
      = sampleSum (fockKernelN n) (Λ₁ ∪ (s : Set ℂ)) (fun z ↦ p.eval z) := by rw [← hunion]
    _ ≤ _ := sampleSum_union_le.trans (add_le_add h1 h2)

/-- The lower Riesz inequality for the kernels of `𝒫ₙ` implies the upper one, with a constant that
does not depend on `n`. -/
theorem exists_upperRiesz_of_lowerRiesz {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (Λ : Set ℂ), LowerRiesz A (fockKernelN n) Λ →
      UpperRiesz B (fockKernelN n) Λ := by
  obtain ⟨c, hc, hK⟩ := corollary3_1 1
  set B := c⁻¹ * tailConst (√(c * A / Real.pi) / 2) + 16 / A
  have hB0 : 0 ≤ B := by
    have : 0 ≤ tailConst (√(c * A / Real.pi) / 2) := by unfold tailConst; positivity
    positivity
  refine ⟨B + 1, by linarith, fun n Λ h ↦ upperRiesz_iff_upperMZ.2 fun p hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (sampleSum_le_of_encard_le (encard_le_of_lowerRiesz hA h) hp).trans ?_
    gcongr
    rw [zero_add, Nat.cast_one, ENNReal.one_le_ofReal]
    linarith
  · refine (upperMZ_of_lowerRiesz hA hc (fun n z hz ↦ (hK n z hz).1) hn h p hp).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- The definition of uniform interpolating families in the introduction is equivalent to
Definition 6.1. -/
theorem isUniformInterpolating_iff_isUniformRiesz {Λ : ℕ → Set ℂ} :
    IsUniformInterpolating Λ ↔ IsUniformRiesz Λ := by
  refine ⟨fun ⟨M, hM, n₀, h⟩ ↦ ?_, IsUniformRiesz.isUniformInterpolating⟩
  obtain ⟨B, hB, hup⟩ := exists_upperRiesz_of_lowerRiesz (inv_pos.2 hM)
  refine ⟨M⁻¹, B, inv_pos.2 hM, hB, n₀, fun n hn ↦ ?_⟩
  have hlow : LowerRiesz M⁻¹ (fockKernelN n) (Λ n) :=
    (lowerRiesz_iff_interpolation (inv_pos.2 hM)).2 (by simpa only [inv_inv] using (h n hn).2)
  exact ⟨(h n hn).1, hlow, hup n (Λ n) hlow⟩

end MZFock

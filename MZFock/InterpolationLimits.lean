/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Interpolation
public import MZFock.WeakLimits

/-!
# Weak limits of uniform interpolating families (Theorem 6.2)

## Implementation notes

(20) is proved in `ℓ²`: the normalized kernels of `𝒫ₙ` at `λₙ` converge in norm to the normalized
kernel at `λ`; the statement in the Fock space and Theorem 6.2 both follow from this.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The values of the Gamma quotient at `π w ū_j` tend to `1`. -/
private lemma tendsto_incGammaC_div_factorial {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℂ}
    {w : ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j ↦ incGammaC (φ j) (Real.pi * w * conj (u j)) / (φ j).factorial)
      atTop (𝓝 1) := by
  have hn : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  -- the value on the diagonal
  have hdiag : Tendsto (fun j ↦ incGammaC (φ j) (Real.pi * ‖w‖ ^ 2 : ℝ) / (φ j).factorial)
      atTop (𝓝 1) := by
    have h1 := ((proposition3_1_iv (Real.pi * ‖w‖ ^ 2)).tendsto_at
      (x := Real.pi * ‖w‖ ^ 2) ⟨by positivity, le_rfl⟩).comp hφ.tendsto_atTop
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rw [Complex.ofReal_one] at h2
    refine h2.congr fun j ↦ ?_
    simp only [Function.comp_apply, incGammaC_ofReal, Complex.ofReal_div, Complex.ofReal_natCast]
  -- the difference with the value on the diagonal, Lemma 3.1
  obtain ⟨n₀, h31⟩ := lemma3_1 (τ := 1) (ε := 1 / 2) one_half_pos
  have hexp : Tendsto (fun j ↦ Real.exp (-((1 / 2) ^ 2 * (φ j : ℝ) / 4))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact (hn.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num)
  have hdiff : Tendsto (fun j ↦ incGammaC (φ j) (Real.pi * w * conj (u j)) / (φ j).factorial -
      incGammaC (φ j) (Real.pi * ‖w‖ ^ 2 : ℝ) / (φ j).factorial) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n₀,
      hn.eventually_gt_atTop (2 * (Real.pi * ‖w‖ ^ 2)),
      Metric.tendsto_nhds.1 hu 1 one_pos] with j hj hbig hclose
    refine h31 (φ j) hj w (u j) (by linarith) ?_
    rw [← dist_eq_norm, dist_comm]
    exact hclose.le
  have h := hdiff.add hdiag
  rw [zero_add] at h
  exact h.congr fun j ↦ sub_add_cancel _ _

/-- The norms `kₙ(λₙ, λₙ)` converge to `k(λ, λ)` if `λₙ → λ`. -/
private lemma tendsto_norm_fockKernelN_self {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℂ} {w : ℂ}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j ↦ ‖fockKernelN (φ j) (u j) (u j)‖) atTop
      (𝓝 (Real.exp (Real.pi * ‖w‖ ^ 2))) := by
  have harg : Tendsto (fun j ↦ Real.pi * ‖u j‖ ^ 2) atTop (𝓝 (Real.pi * ‖w‖ ^ 2)) :=
    (hu.norm.pow 2).const_mul _
  have hQ : Tendsto (fun j ↦ incGamma (φ j) (Real.pi * ‖u j‖ ^ 2) / (φ j).factorial)
      atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hunif := Metric.tendstoUniformlyOn_iff.1
      (proposition3_1_iv (Real.pi * ‖w‖ ^ 2 + 1)) ε hε
    filter_upwards [hφ.tendsto_atTop.eventually hunif,
      harg.eventually_le_const (lt_add_one _)] with j hj hle
    rw [dist_comm]
    exact hj _ ⟨by positivity, hle⟩
  have h := ((Real.continuous_exp.tendsto _).comp harg).mul hQ
  rw [mul_one] at h
  exact h.congr fun j ↦ (norm_fockKernelN_self _ _).symm

/-- The normalized kernels in `ℓ²` have norm one. -/
private lemma norm_inv_sqrt_smul_eq_one {v : lp (fun _ : ℕ ↦ ℂ) 2} {x : ℂ}
    (h : inner ℂ v v = x) (hx : 0 < ‖x‖) : ‖((√‖x‖)⁻¹ : ℂ) • v‖ = 1 := by
  have hv : ‖v‖ = √‖x‖ := by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, ← h,
    inner_self_re_eq_norm]
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), hv,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne']

/-- (20) in `ℓ²`. -/
private lemma tendsto_smul_kernelVecTrunc {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℂ} {w : ℂ}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j ↦ ((√‖fockKernelN (φ j) (u j) (u j)‖)⁻¹ : ℂ) • kernelVecTrunc (φ j) (u j))
      atTop (𝓝 (((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w)) := by
  set a := ((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w with ha
  set b := fun j ↦
    ((√‖fockKernelN (φ j) (u j) (u j)‖)⁻¹ : ℂ) • kernelVecTrunc (φ j) (u j) with hb
  have hk : ‖fockKernel w w‖ = Real.exp (Real.pi * ‖w‖ ^ 2) := by
    rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have ha1 : ‖a‖ = 1 := norm_inv_sqrt_smul_eq_one (inner_kernelVec w w)
    (hk ▸ Real.exp_pos _)
  have hb1 : ∀ j, ‖b j‖ = 1 := fun j ↦ norm_inv_sqrt_smul_eq_one
    (inner_kernelVecTrunc _ _ _) (norm_fockKernelN_self_pos _ _)
  -- the inner product tends to `1`
  have hkn : Tendsto (fun j ↦ fockKernelN (φ j) w (u j)) atTop (𝓝 (fockKernel w w)) := by
    have h1 : Tendsto (fun j ↦ Complex.exp (Real.pi * w * conj (u j))) atTop
        (𝓝 (fockKernel w w)) :=
      (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_conj.tendsto w).comp hu).const_mul _)
    have h2 := h1.mul (tendsto_incGammaC_div_factorial hφ hu)
    rw [mul_one] at h2
    exact h2.congr fun j ↦ (lemma2_1 _ _ _).symm
  have hβ : Tendsto (fun j ↦ ((√‖fockKernelN (φ j) (u j) (u j)‖)⁻¹ : ℂ)) atTop
      (𝓝 ((√‖fockKernel w w‖)⁻¹ : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_norm_fockKernelN_self hφ hu).sqrt
    rw [← hk] at h
    have hne : ((√‖fockKernel w w‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hk ▸ Real.exp_pos _)).ne'
    exact h.inv₀ hne
  have hinner : Tendsto (fun j ↦ inner ℂ a (b j)) atTop (𝓝 1) := by
    have h := hβ.mul (hkn.const_mul ((√‖fockKernel w w‖)⁻¹ : ℂ))
    have hlim : ((√‖fockKernel w w‖)⁻¹ : ℂ) *
        (((√‖fockKernel w w‖)⁻¹ : ℂ) * fockKernel w w) = 1 := by
      have hs : ((√‖fockKernel w w‖ : ℝ) : ℂ) ^ 2 = fockKernel w w := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), hk, fockKernel_self]
      have hne : ((√‖fockKernel w w‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hk ▸ Real.exp_pos _)).ne'
      generalize ((√‖fockKernel w w‖ : ℝ) : ℂ) = t at hs hne ⊢
      rw [← hs]
      field_simp
    rw [hlim] at h
    refine h.congr fun j ↦ ?_
    have hconj : conj ((√‖fockKernel w w‖)⁻¹ : ℂ) = ((√‖fockKernel w w‖)⁻¹ : ℂ) := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hval : inner ℂ (kernelVec w) (kernelVecTrunc (φ j) (u j)) =
        fockKernelN (φ j) w (u j) := ofL2_kernelVecTrunc _ _ _
    simp only [ha, hb, inner_smul_left, inner_smul_right, hconj, hval]
  have hsq : Tendsto (fun j ↦ ‖b j - a‖ ^ 2) atTop (𝓝 0) := by
    have h := (((Complex.continuous_re.tendsto _).comp hinner).const_mul 2).const_sub 2
    rw [Complex.one_re, mul_one, sub_self] at h
    refine h.congr fun j ↦ ?_
    rw [norm_sub_rev, @norm_sub_sq ℂ, ha1, hb1]
    simp only [Function.comp_apply, RCLike.re_to_complex]
    ring
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := hsq.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)

/-- The normalized kernels of `𝒫ₙ` at points `λₙ → λ` converge to the normalized kernel at `λ`, see
(20). -/
theorem tendsto_fockSq_normKernel_sub {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → ℂ} {w : ℂ}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j ↦ fockSq fun z ↦
      normKernel fockKernel w z - normKernel (fockKernelN (φ j)) (u j) z) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal
    (((tendsto_smul_kernelVecTrunc hφ hu).const_sub
      (((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w)).norm.pow 2)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h
  refine h.congr fun j ↦ ?_
  rw [← fockSq_ofL2]
  congr 1
  funext z
  have h1 : inner ℂ (kernelVec z) (kernelVecTrunc (φ j) (u j)) = fockKernelN (φ j) z (u j) :=
    ofL2_kernelVecTrunc _ _ _
  simp only [ofL2, inner_sub_right, inner_smul_right, inner_kernelVec, h1, normKernel,
    div_eq_inv_mul]

/-- Points of `Λₙ` which converge to a point of the weak limit. -/
private lemma WeaklyConverges.exists_tendsto {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {b : ℂ} (hb : b ∈ L) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 b) ∧ ∀ᶠ j in atTop, u j ∈ Λ j := by
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ a ∈ Λ j, dist a b < ε := fun ε hε ↦
    (weaklyConverges_iff.1 h ‖b‖ ε hε).mono fun j hj ↦
      hj.2 b ⟨hb, mem_closedBall_zero_iff.2 le_rfl⟩
  have hchoice : ∀ j : ℕ, ∃ x : ℂ, (Λ j).Nonempty →
      x ∈ Λ j ∧ dist b x < infDist b (Λ j) + 1 / (j + 1) := by
    intro j
    by_cases hne : (Λ j).Nonempty
    · have hpos : (0 : ℝ) < 1 / (j + 1) := by positivity
      obtain ⟨x, hx, hxd⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist b (Λ j)) hpos)
      exact ⟨x, fun _ ↦ ⟨hx, hxd⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hne⟩
  choose u hu using hchoice
  have hne : ∀ᶠ j in atTop, (Λ j).Nonempty :=
    (hev 1 one_pos).mono fun j ⟨a, ha, _⟩ ↦ ⟨a, ha⟩
  refine ⟨u, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hne.mono fun j hj ↦ (hu j hj).1⟩
  filter_upwards [hne, hev (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)] with j hj h1 h2
  obtain ⟨a, ha, hab⟩ := h1
  have h3 : infDist b (Λ j) ≤ dist b a := infDist_le_dist_of_mem ha
  rw [dist_comm] at hab ⊢
  linarith [(hu j hj).2]

/-- A weak limit of sets with a uniform lower Riesz inequality satisfies it. -/
private lemma lowerRiesz_of_weaklyConverges {Λ : ℕ → Set ℂ} {L : Set ℂ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hL : WeaklyConverges (Λ ∘ φ) L) {A : ℝ}
    (hA : ∀ᶠ n in atTop, LowerRiesz A (fockKernelN n) (Λ n)) : LowerRiesz A fockKernel L := by
  classical
  intro s hs a
  have hex : ∀ b : ℂ, ∃ u : ℕ → ℂ, b ∈ s →
      Tendsto u atTop (𝓝 b) ∧ ∀ᶠ j in atTop, u j ∈ Λ (φ j) := by
    intro b
    by_cases hb : b ∈ s
    · obtain ⟨u, hu⟩ := hL.exists_tendsto (hs hb)
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose u hu using hex
  have hmem : ∀ᶠ j in atTop, ∀ b ∈ s, u b j ∈ Λ (φ j) :=
    (Finset.eventually_all s).2 fun b hb ↦ (hu b hb).2
  have hinj : ∀ᶠ j in atTop, InjOn (fun b ↦ u b j) s := by
    have : ∀ᶠ j in atTop, ∀ b ∈ s, ∀ b' ∈ s, u b j = u b' j → b = b' := by
      refine (Finset.eventually_all s).2 fun b hb ↦ (Finset.eventually_all s).2 fun b' hb' ↦ ?_
      by_cases h : b = b'
      · exact Eventually.of_forall fun _ _ ↦ h
      have h' := ((hu b hb).1.sub (hu b' hb').1).eventually_ne (sub_ne_zero.2 h)
      exact h'.mono fun j hj he ↦ absurd (sub_eq_zero.2 he) hj
    exact this.mono fun j hj b hb b' hb' ↦ hj b hb b' hb'
  have hlim : Tendsto (fun j ↦ fockSq fun z ↦
        ∑ b ∈ s, a b * normKernel (fockKernelN (φ j)) (u b j) z) atTop
      (𝓝 (fockSq fun z ↦ ∑ b ∈ s, a b * normKernel fockKernel b z)) := by
    simp only [fockSq_sum_normKernel_trunc, fockSq_sum_normKernel]
    refine ENNReal.tendsto_ofReal (Tendsto.pow (Tendsto.norm ?_) 2)
    exact tendsto_finsetSum _ fun b hb ↦
      (tendsto_smul_kernelVecTrunc hφ (hu b hb).1).const_smul _
  refine ge_of_tendsto hlim ?_
  filter_upwards [hφ.tendsto_atTop.eventually hA, hmem, hinj] with j hj hjmem hjinj
  set a' : ℂ → ℂ := fun x ↦ ∑ b ∈ s, if u b j = x then a b else 0 with ha'
  have hval : ∀ b ∈ s, a' (u b j) = a b := by
    intro b hb
    simp only [ha']
    rw [Finset.sum_eq_single_of_mem b hb fun b' hb' hne ↦
      ite_eq_right fun h ↦ hne (hjinj hb' hb h), ite_eq_left rfl]
  have h := hj (s.image fun b ↦ u b j) (by
    rw [Finset.coe_image]
    exact image_subset_iff.2 fun b hb ↦ hjmem b hb) a'
  simp only [Finset.sum_image hjinj] at h
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [hval b hb]] at h
  convert h using 3 with z
  exact Finset.sum_congr rfl fun b hb ↦ by rw [hval b hb]

/-- **Theorem 6.2**: a weak limit of a uniform interpolating family, or of one of its subsequences,
is a set of interpolation. It is enough to have the definition of the introduction. -/
theorem theorem6_2 {Λ : ℕ → Set ℂ} (hΛ : IsUniformInterpolating Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {L : Set ℂ} (hL : WeaklyConverges (Λ ∘ φ) L) : IsInterpolatingFock L := by
  obtain ⟨M, hM, n₀, h⟩ := hΛ
  refine isInterpolatingFock_iff_lowerRiesz.2 ⟨M⁻¹, inv_pos.2 hM,
    lowerRiesz_of_weaklyConverges hφ hL ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  refine (lowerRiesz_iff_interpolation (inv_pos.2 hM)).2 fun a ↦ ?_
  rw [inv_inv]
  exact (h n hn).2 a

/-- **Theorem 1.2 (ii)**: every weak limit of a uniform interpolating family is a set of
interpolation. -/
theorem theorem1_2_ii {Λ : ℕ → Set ℂ} (hΛ : IsUniformInterpolating Λ) {L : Set ℂ}
    (hL : WeaklyConverges Λ L) : IsInterpolatingFock L :=
  theorem6_2 hΛ strictMono_id hL

end MZFock

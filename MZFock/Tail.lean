/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.FockHilbert
import AnalysisToolkit.Complex.LocalEstimates
import AnalysisToolkit.Sequences.Separated

/-!
# Tail estimates and separation (Section 4)

The inequalities (12) and (13) of Gröchenig and Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities
for polynomials in Fock space*, and the relation between the upper sampling inequality, the number
of points in discs, and finite unions of separated sets.

(12) is the mean value inequality on discs applied to `ζ ↦ f(w + ζ) e^{-π w̄ ζ}`; (13) follows from
(12) on disjoint discs. The upper sampling inequality, tested on the kernels `k(·, z)`, bounds the
number of points in the discs, and a set with boundedly many points in the discs of one radius is a
finite union of separated sets.

## Implementation notes

The mean value inequality on discs and the estimate of the derivative are the ones of
AnalysisToolkit; the latter gives the constant `256 e^{πρ²} / (πρ⁴)` in
`enorm_deriv_sq_mul_exp_le` (the statement only asserts the existence of a constant).

In (13) the constant is `c_{δ/2}` and not `c_δ` (see E-05 in `NOTEBOOK.md`).
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

variable {f : ℂ → ℂ} {Λ : Set ℂ}

/-- The constant `c_ρ = e^{πρ²} / (πρ²)` in (12). -/
noncomputable def tailConst (ρ : ℝ) : ℝ := Real.exp (Real.pi * ρ ^ 2) / (Real.pi * ρ ^ 2)

/-- `|f(w)|² / k(w, w) = |f(w)|² e^{-π|w|²}`. -/
theorem enorm_sq_div_fockKernel (f : ℂ → ℂ) (w : ℂ) :
    ‖f w‖ₑ ^ 2 / ‖fockKernel w w‖ₑ =
      ‖f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) := by
  rw [fockKernel_self, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]

/-- Translation of a lower integral over a disc to the disc with centre `0`. -/
private theorem setLIntegral_ball_zero_add (F : ℂ → ℝ≥0∞) (w : ℂ) (ρ : ℝ) :
    ∫⁻ ζ in ball (0 : ℂ) ρ, F (w + ζ) = ∫⁻ z in ball w ρ, F z := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) w).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft w) F (ball w ρ)
  have he : (w + ·) ⁻¹' ball w ρ = ball (0 : ℂ) ρ := by
    ext ζ
    simp
  rwa [he] at h

/-- The integral of `|g|²`, `g(ζ) = f(w + ζ) e^{-π w̄ ζ}`, over a disc in terms of the weighted
integral of `|f|²` over the translated disc. -/
private theorem setLIntegral_ball_shift_le (f : ℂ → ℂ) (w : ℂ) (ρ : ℝ) :
    (∫⁻ ζ in ball (0 : ℂ) ρ,
        ENNReal.ofReal (‖f (w + ζ) * Complex.exp (-(Real.pi * conj w * ζ))‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (Real.pi * ρ ^ 2)) *
        ∫⁻ z in ball w ρ, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  rw [← setLIntegral_ball_zero_add _ w ρ, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
  rw [mem_ball_zero_iff] at hζ
  have hid : ‖f (w + ζ) * Complex.exp (-(Real.pi * conj w * ζ))‖ ^ 2 *
      Real.exp (-(Real.pi * ‖w‖ ^ 2)) = Real.exp (Real.pi * ‖ζ‖ ^ 2) *
      (‖f (w + ζ)‖ ^ 2 * Real.exp (-(Real.pi * ‖w + ζ‖ ^ 2))) := by
    rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add,
      mul_left_comm, ← Real.exp_add]
    congr 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Nat.cast_ofNat]
    ring
  rw [← ofReal_norm (f (w + ζ)), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hid]
  gcongr

/-- **(12).** `|f(λ)|² e^{-π|λ|²} ≤ c_ρ ∫_{B(λ,ρ)} |f(z)|² e^{-π|z|²} dm(z)`. -/
theorem enorm_sq_mul_exp_le (hf : Differentiable ℂ f) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    ‖f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
      ENNReal.ofReal (tailConst ρ) *
        ∫⁻ z in ball w ρ, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  have hg : Differentiable ℂ fun ζ ↦ f (w + ζ) * Complex.exp (-(Real.pi * conj w * ζ)) := by
    fun_prop
  have h1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball (a := 0) hρ
    hg.differentiableOn
  simp only [add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h1
  have h2 := (mul_le_mul_left h1 (ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))))).trans
    (setLIntegral_ball_shift_le f w ρ)
  have hc : ENNReal.ofReal (Real.pi * ρ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    mul_assoc] at h2
  rw [tailConst, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, mul_comm (ENNReal.ofReal
    (Real.exp _)), mul_assoc]
  exact (ENNReal.mul_le_iff_le_inv hc ENNReal.ofReal_ne_top).1 h2

/-- The inequality (12) for the derivative at a zero of `f`. -/
theorem enorm_deriv_sq_mul_exp_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ w : ℂ, f w = 0 →
      ‖deriv f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) ≤
        C * ∫⁻ z in ball w ρ, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  refine ⟨(256 / (Real.pi * ρ ^ 4) * Real.exp (Real.pi * ρ ^ 2)).toNNReal,
    fun f hf w hw ↦ ?_⟩
  have hg : Differentiable ℂ fun ζ ↦ f (w + ζ) * Complex.exp (-(Real.pi * conj w * ζ)) := by
    fun_prop
  have h1 := AnalysisToolkit.ofReal_norm_deriv_sq_le_setLIntegral_ball (a := 0) (z := 0) hρ
    hg.differentiableOn (mem_ball_self (by positivity))
  have hd : deriv (fun ζ ↦ f (w + ζ) * Complex.exp (-(Real.pi * conj w * ζ))) 0 = deriv f w := by
    have h3 : HasDerivAt (fun ζ ↦ f (w + ζ)) (deriv f w) 0 :=
      HasDerivAt.comp_const_add w 0 (by simpa using (hf w).hasDerivAt)
    have h4 : DifferentiableAt ℂ (fun ζ ↦ Complex.exp (-(Real.pi * conj w * ζ))) 0 := by
      fun_prop
    rw [(h3.fun_mul h4.hasDerivAt).deriv]
    simp [hw]
  rw [hd, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h1
  refine (mul_le_mul_left h1 _).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_right (setLIntegral_ball_shift_le f w ρ) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rfl

/-- The integrals over the disjoint discs of radius `δ/2` centred at the points of a set with
separation `δ` add up to the integral over the union. -/
theorem tsum_lintegral_ball_eq {δ : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ) (F : ℂ → ℝ≥0∞) :
    ∑' w : Λ, ∫⁻ z in ball (w : ℂ) (δ / 2), F z = ∫⁻ z in ⋃ w ∈ Λ, ball w (δ / 2), F z := by
  have hd : Λ.PairwiseDisjoint fun w ↦ ball w (δ / 2) := fun a ha b hb hab ↦
    ball_disjoint_ball (by linarith [hΛ a ha b hb hab])
  have hc : Λ.Countable := hd.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    fun _ _ ↦ nonempty_ball.2 (half_pos hδ)
  exact (lintegral_biUnion hc (fun _ _ ↦ measurableSet_ball) hd F).symm

/-- **(13)** for one separated set. The discs of radius `δ/2` are disjoint, so the constant is
`c_{δ/2}`; with `c_δ`, as in the paper, the discs in the proof overlap. -/
theorem sampleSum_le_of_isSeparatedBy (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsSeparatedBy δ Λ) {R : ℝ} (hR : ∀ w ∈ Λ, R < ‖w‖) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2)) *
      ∫⁻ z in {z | R - δ / 2 < ‖z‖},
        ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))
  have h1 : sampleSum fockKernel Λ f ≤
      ∑' w : Λ, ENNReal.ofReal (tailConst (δ / 2)) * ∫⁻ z in ball (w : ℂ) (δ / 2), F z := by
    refine tsum_le_tsum fun w ↦ ?_
    rw [enorm_sq_div_fockKernel]
    exact enorm_sq_mul_exp_le hf (half_pos hδ) w
  rw [ENNReal.tsum_mul_left, tsum_lintegral_ball_eq hδ hΛ] at h1
  refine h1.trans (mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun w hw z hz ↦ ?_)) _)
  rw [mem_ball, dist_comm, dist_eq_norm] at hz
  change R - δ / 2 < ‖z‖
  linarith [norm_sub_norm_le w z, hR w hw]

/-- **(13)** for a union of `K` separated sets. -/
theorem sampleSum_le_of_iUnion (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ) {K : ℕ}
    {P : Fin K → Set ℂ} (hP : ∀ i, IsSeparatedBy δ (P i)) (hΛ : Λ ⊆ ⋃ i, P i) {R : ℝ}
    (hR : ∀ w ∈ Λ, R < ‖w‖) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2) * K) *
      ∫⁻ z in {z | R - δ / 2 < ‖z‖},
        ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) := by
  set I := ∫⁻ z in {z | R - δ / 2 < ‖z‖},
    ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))
  have he : Λ = ⋃ i, Λ ∩ P i := by rw [← inter_iUnion, inter_eq_left.2 hΛ]
  have h1 : ∀ i, sampleSum fockKernel (Λ ∩ P i) f ≤ ENNReal.ofReal (tailConst (δ / 2)) * I :=
    fun i ↦ sampleSum_le_of_isSeparatedBy hf hδ
      (show IsSeparatedBy δ (Λ ∩ P i) from fun a ha b hb ↦ hP i a ha.2 b hb.2)
      fun w hw ↦ hR w hw.1
  calc sampleSum fockKernel Λ f = sampleSum fockKernel (⋃ i, Λ ∩ P i) f := by rw [← he]
    _ ≤ ∑ i, sampleSum fockKernel (Λ ∩ P i) f := sampleSum_iUnion_le _
    _ ≤ ∑ _i : Fin K, ENNReal.ofReal (tailConst (δ / 2)) * I := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ENNReal.ofReal (tailConst (δ / 2) * K) * I := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul' (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
      ring

/-- The upper sampling inequality for a union of `K` separated sets. -/
theorem sampleSum_le_fockSq_of_iUnion (hf : Differentiable ℂ f) {δ : ℝ} (hδ : 0 < δ) {K : ℕ}
    {P : Fin K → Set ℂ} (hP : ∀ i, IsSeparatedBy δ (P i)) (hΛ : Λ ⊆ ⋃ i, P i) :
    sampleSum fockKernel Λ f ≤ ENNReal.ofReal (tailConst (δ / 2) * K) * fockSq f := by
  refine (sampleSum_le_of_iUnion hf hδ hP hΛ (R := -1) fun w _ ↦ ?_).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  linarith [norm_nonneg w]

/-- The kernel `k(·, z)` has `‖k(·, z)‖² = e^{π|z|²}`. -/
theorem fockSq_fockKernel (z : ℂ) :
    fockSq (fun u ↦ fockKernel u z) = ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2)) := by
  have hg : (fun u ↦ fockKernel u z) = ofL2 (kernelVec z) :=
    funext fun u ↦ (inner_kernelVec u z).symm
  have h1 : ‖kernelVec z‖ ^ 2 = ‖fockKernel z z‖ := by
    rw [← inner_kernelVec, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  rw [hg, fockSq_ofL2, h1, fockKernel_self, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The upper sampling inequality bounds the number of points in the discs. -/
theorem encard_inter_closedBall_le {B : ℝ}
    (h : ∀ f : ℂ → ℂ, MemFock f → sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f)
    (z : ℂ) (r : ℝ) :
    ((Λ ∩ closedBall z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal (B * Real.exp (Real.pi * r ^ 2)) := by
  set g : ℂ → ℂ := fun u ↦ fockKernel u z with hg
  have hnorm : fockSq g = ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2)) := fockSq_fockKernel z
  have hmem : MemFock g :=
    memFock_iff_exists_ofL2.2 ⟨_, funext fun u ↦ (inner_kernelVec u z).symm⟩
  set c := ENNReal.ofReal (Real.exp (Real.pi * ‖z‖ ^ 2 - Real.pi * r ^ 2)) with hc
  have hpt : ∀ a ∈ Λ ∩ closedBall z r, c ≤ ‖g a‖ₑ ^ 2 / ‖fockKernel a a‖ₑ := by
    intro a ha
    have har : ‖a - z‖ ≤ r := by simpa [dist_eq_norm] using ha.2
    have hid : ‖g a‖ ^ 2 * Real.exp (-(Real.pi * ‖a‖ ^ 2)) =
        Real.exp (Real.pi * ‖z‖ ^ 2 - Real.pi * ‖a - z‖ ^ 2) := by
      simp only [hg, fockKernel]
      rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Nat.cast_ofNat]
      ring
    rw [enorm_sq_div_fockKernel, ← ofReal_norm (g a), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), hid]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    gcongr
  have h1 := (mul_encard_le_sampleSum hpt).trans
    ((sampleSum_mono inter_subset_left).trans (h g hmem))
  have h2 : ENNReal.ofReal B * fockSq g = c * ENNReal.ofReal (B * Real.exp (Real.pi * r ^ 2)) := by
    rw [hnorm, hc, ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]
  rw [h2] at h1
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).1 h1

/-- A cardinality bounded in `ℝ≥0∞` by a real number `x` is at most `⌈x⌉₊`. -/
theorem encard_le_natCeil_of_le_ofReal {α : Type*} {S : Set α} {x : ℝ}
    (h : (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal x) : S.encard ≤ ⌈x⌉₊ := by
  refine ENat.toENNReal_le.1 (h.trans ?_)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)

/-- A set with at most `N` points in the discs of radius `δ` centred at its points is a union of `N`
sets with separation `δ`. -/
theorem exists_partition_of_encard_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ w ∈ Λ, (Λ ∩ ball w δ).encard ≤ N) :
    ∃ P : Fin N → Set ℂ, (∀ i, IsSeparatedBy δ (P i)) ∧ ⋃ i, P i = Λ := by
  -- Induction adapted from `AnalysisToolkit.isFiniteUnionSeparatedFor_of_encard_le` (v0.3.0),
  -- whose conclusion does not keep the number of pieces nor the separation constant.
  induction N generalizing Λ with
  | zero =>
    have h0 : Λ = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw ↦ ?_
      have h1 := h w hw
      rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h1
      exact h1.subset ⟨hw, mem_ball_self hδ⟩
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by rw [h0, iUnion_of_empty]⟩
  | succ N ih =>
    obtain ⟨Λ', hsub, hsep, hcov⟩ := AnalysisToolkit.exists_subset_separated_cover (d := dist)
      (Γ := Λ) (fun a _ b _ ↦ dist_comm a b) (fun a _ ↦ dist_self a) hδ
    have hrest : ∀ w ∈ Λ \ Λ', ((Λ \ Λ') ∩ ball w δ).encard ≤ N := by
      intro w hw
      obtain ⟨y, hy, hwy⟩ := hcov w hw.1
      have hsub' : insert y ((Λ \ Λ') ∩ ball w δ) ⊆ Λ ∩ ball w δ :=
        insert_subset ⟨hsub hy, by rwa [mem_ball, dist_comm]⟩
          (inter_subset_inter_left _ sdiff_subset)
      have h1 := (encard_le_encard hsub').trans (h w hw.1)
      have hy' : y ∉ (Λ \ Λ') ∩ ball w δ := fun h' ↦ h'.1.2 hy
      rw [encard_insert_of_notMem hy', Nat.cast_add, Nat.cast_one] at h1
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h1
    obtain ⟨P, hP, hU⟩ := ih hrest
    refine ⟨Fin.cons Λ' P, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hsep
      · simpa using hP j
    · have h2 : ⋃ i, (Fin.cons Λ' P : Fin (N + 1) → Set ℂ) i = Λ' ∪ ⋃ i, P i := by
        ext x
        simp
      rw [h2, hU, union_sdiff_cancel hsub]

/-- The upper sampling inequality holds if and only if the set is relatively separated. -/
theorem exists_upper_iff_isRelativelySeparated :
    (∃ B : ℝ, 0 < B ∧ ∀ f : ℂ → ℂ, MemFock f →
      sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f) ↔ IsRelativelySeparated Λ := by
  constructor
  · rintro ⟨B, -, h⟩
    have hN : ∀ w ∈ Λ, (Λ ∩ ball w 1).encard ≤ ⌈B * Real.exp (Real.pi * 1 ^ 2)⌉₊ := by
      intro w _
      exact (encard_le_encard (inter_subset_inter_right _ ball_subset_closedBall)).trans
        (encard_le_natCeil_of_le_ofReal (encard_inter_closedBall_le h w 1))
    obtain ⟨P, hP, hU⟩ := exists_partition_of_encard_le one_pos hN
    exact ⟨_, 1, P, one_pos, hP, hU⟩
  · rintro ⟨K, δ, P, hδ, hP, hU⟩
    have hc : 0 ≤ tailConst (δ / 2) := by
      unfold tailConst
      positivity
    refine ⟨tailConst (δ / 2) * K + 1, by positivity, fun f hf ↦ ?_⟩
    refine (sampleSum_le_fockSq_of_iUnion hf.differentiable hδ hP hU.ge).trans ?_
    gcongr
    linarith

/-- A separated set has at most `(2r/δ + 1)²` points in a disc of radius `r`. -/
theorem IsSeparatedBy.encard_inter_closedBall_le {δ : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ)
    (z : ℂ) (r : ℝ) :
    ((Λ ∩ closedBall z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  set S := Λ ∩ closedBall z r
  have hd : S.PairwiseDisjoint fun w ↦ ball w (δ / 2) := fun a ha b hb hab ↦
    ball_disjoint_ball (by linarith [hΛ a ha.1 b hb.1 hab])
  have h3 := AnalysisToolkit.encard_mul_le_measure volume hd (fun _ _ ↦ measurableSet_ball)
    (T := ball z (r + δ / 2)) (c := ENNReal.ofReal (δ / 2) ^ 2 * NNReal.pi)
    (fun w hw ↦ ball_subset_ball' (by linarith [mem_closedBall.1 hw.2]))
    (fun w _ ↦ (Complex.volume_ball w _).ge)
  rw [Complex.volume_ball, ← mul_assoc] at h3
  replace h3 := (ENNReal.mul_le_mul_iff_left (ENNReal.coe_ne_zero.2 NNReal.pi_ne_zero)
    ENNReal.coe_ne_top).1 h3
  have h4 : ENNReal.ofReal (r + δ / 2) ^ 2 =
      ENNReal.ofReal (δ / 2) ^ 2 * ENNReal.ofReal ((2 * r / δ + 1) ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h4, mul_comm] at h3
  exact (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (half_pos hδ)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 h3

/-- A relatively separated set meets a disc in a finite set. -/
theorem IsRelativelySeparated.finite_inter_closedBall (hΛ : IsRelativelySeparated Λ) (z : ℂ)
    (r : ℝ) : (Λ ∩ closedBall z r).Finite := by
  obtain ⟨K, δ, P, hδ, hP, rfl⟩ := hΛ
  rw [iUnion_inter]
  refine finite_iUnion fun i ↦ encard_ne_top_iff.1 fun htop ↦ ?_
  have h := (hP i).encard_inter_closedBall_le hδ z r
  rw [htop, ENat.toENNReal_top, top_le_iff] at h
  exact ENNReal.ofReal_ne_top h

end MZFock

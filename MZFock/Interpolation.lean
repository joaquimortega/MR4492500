/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# Interpolation and Riesz sequences (Section 6)

Sets of interpolation and Riesz sequences of normalized kernels, and Theorem 6.1, from
Section 6 of the paper on Marcinkiewicz–Zygmund families in Fock spaces formalized in this
project.

## Implementation notes

* The Riesz inequalities are transported to vectors of `ℓ²` (kernels of the Fock space and their
  truncations) or of `ℂⁿ⁺¹` (kernels of `𝒫ₙ`), where the lemmas of `HilbertTools` apply.
* In the proof of Theorem 6.1 the number of points of `Λ ∩ B_{ρₙ}` is bounded by `C n` with `C`
  depending on the separation of `Λ`, obtained from a packing argument. The paper uses `D⁺(Λ) < 1`
  to get the bound `n`; any linear bound suffices.
* After Definition 6.1 the constant in `‖p‖² ≤ A⁻¹ ‖a‖²` differs from the printed one, see E-10 in
  `NOTEBOOK.md`.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### The Hilbert space dictionary -/

/-- The unit vector of `ℓ²` which represents the normalized kernel `κ_w`. -/
private noncomputable def uVec (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w

/-- The vector of `ℓ²` which represents the normalized kernel `κ_{n,w}`. -/
private noncomputable def uTrunc (n : ℕ) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((√‖fockKernelN n w w‖)⁻¹ : ℂ) • kernelVecTrunc n w

/-- The vector of `ℂⁿ⁺¹` which represents the normalized kernel `κ_{n,w}`. -/
private noncomputable def uFin (n : ℕ) (w : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  ((√‖fockKernelN n w w‖)⁻¹ : ℂ) • kernelVecN n w

private theorem sqrt_norm_fockKernel_self (w : ℂ) :
    √‖fockKernel w w‖ = Real.exp (Real.pi * ‖w‖ ^ 2 / 2) := by
  rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_half]

private theorem inner_uVec (c : lp (fun _ : ℕ ↦ ℂ) 2) (w : ℂ) :
    inner ℂ (uVec w) c = ofL2 c w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) := by
  rw [uVec, inner_smul_left, map_inv₀, Complex.conj_ofReal, sqrt_norm_fockKernel_self,
    Real.exp_neg, Complex.ofReal_inv, mul_comm]
  rfl

private theorem inner_uFin {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) (w : ℂ) :
    inner ℂ (uFin n w) c = (polyOfVec c).eval w / (√‖fockKernelN n w w‖ : ℝ) := by
  rw [uFin, inner_smul_left, map_inv₀, Complex.conj_ofReal, eval_polyOfVec, div_eq_inv_mul]

private theorem enorm_div_sqrt_sq (x y : ℂ) (hy : y ≠ 0) :
    ‖x / (√‖y‖ : ℝ)‖ₑ ^ 2 = ‖x‖ₑ ^ 2 / ‖y‖ₑ := by
  have h : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos h, norm_div,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt h.le]

private theorem enorm_inner_uVec_sq (c : lp (fun _ : ℕ ↦ ℂ) 2) (w : ℂ) :
    ‖inner ℂ (uVec w) c‖ₑ ^ 2 = ‖ofL2 c w‖ₑ ^ 2 / ‖fockKernel w w‖ₑ := by
  have h0 : fockKernel w w ≠ 0 := Complex.exp_ne_zero _
  rw [← enorm_div_sqrt_sq _ _ h0, inner_uVec,
    sqrt_norm_fockKernel_self, Real.exp_neg, Complex.ofReal_inv, ← div_eq_mul_inv]

private theorem enorm_inner_uFin_sq {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) (w : ℂ) :
    ‖inner ℂ (uFin n w) c‖ₑ ^ 2 =
      ‖(polyOfVec c).eval w‖ₑ ^ 2 / ‖fockKernelN n w w‖ₑ := by
  rw [inner_uFin, enorm_div_sqrt_sq]
  exact norm_pos_iff.1 (norm_fockKernelN_self_pos n w)

private theorem fockSq_sum_uVec (s : Finset ℂ) (a : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel fockKernel w z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • uVec w‖ ^ 2) :=
  fockSq_sum_normKernel s a

private theorem fockSq_sum_uFin (n : ℕ) (s : Finset ℂ) (a : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) w z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • uFin n w‖ ^ 2) := by
  rw [← fockSq_polyOfVec]
  congr 1
  ext z
  simp only [eval_polyOfVec, uFin, inner_sum, inner_smul_right, inner_kernelVecN, normKernel,
    div_eq_inv_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : ℂ → ℂ → ℂ}
  {v : ℂ → H}

/-- The lower Riesz inequality, for the vectors which represent the normalized kernels. -/
private theorem lowerRiesz_iff_vec
    (hv : ∀ (s : Finset ℂ) (a : ℂ → ℂ), fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel K w z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • v w‖ ^ 2)) {A : ℝ} {Λ : Set ℂ} :
    LowerRiesz A K Λ ↔ ∀ (s : Finset Λ) (a : Λ → ℂ),
      A * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
  classical
  constructor
  · intro h s a
    have hs : ↑(s.map (Function.Embedding.subtype (· ∈ Λ))) ⊆ Λ := fun _ hx ↦
      Finset.property_of_mem_map_subtype s hx
    have := h _ hs (Function.extend Subtype.val a 0)
    rw [hv, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at this
    simpa [Finset.sum_map, Subtype.val_injective.extend_apply] using this
  · intro h s hs a
    rw [hv, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    have := h (s.subtype (· ∈ Λ)) fun i ↦ a i
    rwa [Finset.sum_subtype_of_mem (fun w ↦ ‖a w‖ ^ 2) (fun x hx ↦ hs hx),
      Finset.sum_subtype_of_mem (fun w ↦ a w • v w) (fun x hx ↦ hs hx)] at this

/-- The upper Riesz inequality is the upper bound for the sampling sums. -/
private theorem upperRiesz_iff_vec {g : H → ℂ → ℂ}
    (hv : ∀ (s : Finset ℂ) (a : ℂ → ℂ), fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel K w z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • v w‖ ^ 2))
    (hg : ∀ c w, ‖inner ℂ (v w) c‖ₑ ^ 2 = ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ)
    {B : ℝ} (hB : 0 ≤ B) {Λ : Set ℂ} :
    UpperRiesz B K Λ ↔ ∀ c : H, sampleSum K Λ (g c) ≤ ENNReal.ofReal (B * ‖c‖ ^ 2) := by
  have key : ∀ (s : Finset ℂ) (c : H), ∑ w ∈ s, ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ =
      ENNReal.ofReal (∑ w ∈ s, ‖inner ℂ (v w) c‖ ^ 2) := by
    intro s c
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← hg, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have equiv : ∀ s : Finset ℂ, (∀ a : ℂ → ℂ,
      ‖∑ w ∈ s, a w • v w‖ ^ 2 ≤ B * ∑ w ∈ s, ‖a w‖ ^ 2) ↔
        ∀ c : H, ∑ w ∈ s, ‖inner ℂ (v w) c‖ ^ 2 ≤ B * ‖c‖ ^ 2 :=
    fun s ↦ norm_sum_sq_le_iff_sum_inner_sq_le hB
  have hnn : ∀ (s : Finset ℂ) (a : ℂ → ℂ), 0 ≤ B * ∑ w ∈ s, ‖a w‖ ^ 2 := fun s a ↦
    mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · intro h c
    rw [sampleSum, tsum_eq_iSup_sum]
    refine iSup_le fun t ↦ ?_
    have ht : ↑(t.map (Function.Embedding.subtype (· ∈ Λ))) ⊆ Λ := fun _ hx ↦
      Finset.property_of_mem_map_subtype t hx
    have hsum : ∑ w ∈ t, ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ =
        ∑ w ∈ t.map (Function.Embedding.subtype (· ∈ Λ)), ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ := by
      rw [Finset.sum_map]
      rfl
    rw [hsum, key]
    refine ENNReal.ofReal_le_ofReal ((equiv _).1 (fun a ↦ ?_) c)
    have := h _ ht a
    rwa [hv, ENNReal.ofReal_le_ofReal_iff (hnn _ _)] at this
  · intro h s hs a
    rw [hv, ENNReal.ofReal_le_ofReal_iff (hnn _ _)]
    refine (equiv s).2 (fun c ↦ ?_) a
    have hle : ∑ w ∈ s, ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ ≤ sampleSum K Λ (g c) := by
      rw [← Finset.tsum_subtype' s fun w ↦ ‖g c w‖ₑ ^ 2 / ‖K w w‖ₑ]
      exact sampleSum_mono hs
    rw [key] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg _))).1 (hle.trans (h c))

private theorem tsum_enorm_sq_eq_ofReal {ι : Type*} {a : ι → ℂ}
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) :
    ∑' i, ‖a i‖ₑ ^ 2 = ENNReal.ofReal (∑' i, ‖a i‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ha]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem summable_of_tsum_enorm_sq_lt_top {ι : Type*} {a : ι → ℂ}
    (ha : ∑' i, ‖a i‖ₑ ^ 2 < ∞) : Summable fun i ↦ ‖a i‖ ^ 2 := by
  refine (ENNReal.summable_toReal ha.ne).congr fun i ↦ ?_
  rw [ENNReal.toReal_pow, toReal_eNorm]

/-- Extension by zero of the data `a` on the finite set `s` to all of `ℂ`, and its square sum. -/
private theorem exists_extend_data {Λ : Set ℂ} (s : Finset Λ) (a : Λ → ℂ) :
    ∃ b : ℂ → ℂ, (∀ i ∈ s, b i = a i) ∧
      ∑' w : Λ, ‖b w‖ₑ ^ 2 = ENNReal.ofReal (∑ i ∈ s, ‖a i‖ ^ 2) := by
  set b : ℂ → ℂ := Function.extend Subtype.val (fun i : Λ ↦ if i ∈ s then a i else 0) 0
  have hb : ∀ i : Λ, b i = if i ∈ s then a i else 0 := fun i ↦
    Subtype.val_injective.extend_apply _ _ _
  refine ⟨b, fun i hi ↦ by rw [hb, ite_eq_left hi], ?_⟩
  rw [tsum_eq_sum (s := s) fun i hi ↦ by simp [hb, hi],
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hb, ite_eq_left hi, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### Elementary facts used in the whole of Section 6 -/

/-- The data which equal `c` at one point `l` of `Λ` and vanish elsewhere have square sum `‖c‖²`. -/
theorem tsum_enorm_sq_ite_eq {Λ : Set ℂ} {l : ℂ} (hl : l ∈ Λ) (c : ℂ) :
    ∑' w : Λ, ‖if (w : ℂ) = l then c else 0‖ₑ ^ 2 = ‖c‖ₑ ^ 2 := by
  rw [tsum_eq_single (⟨l, hl⟩ : Λ) fun w hw ↦ ?_]
  · simp
  · simp [show (w : ℂ) ≠ l from fun e ↦ hw (Subtype.ext e)]

/-- If `f` in the Fock space has norm at most `√M` and vanishes at `y`, then
`|f(x)| e^{-π|x|²/2} ≤ √π |x - y| √M`. -/
theorem MemFock.norm_mul_exp_le_of_apply_eq_zero {f : ℂ → ℂ} (hf : MemFock f) {M : ℝ}
    (hM : 0 ≤ M) (hfM : fockSq f ≤ ENNReal.ofReal M) {x y : ℂ} (hy : f y = 0) :
    ‖f x‖ * Real.exp (-(Real.pi * ‖x‖ ^ 2 / 2)) ≤ √Real.pi * dist x y * √M := by
  have h := abs_norm_mul_exp_sub_le hf x y
  rw [hy, norm_zero, zero_mul, sub_zero, abs_of_nonneg (by positivity), ← dist_eq_norm] at h
  exact h.trans (by gcongr; exact ENNReal.toReal_le_of_le_ofReal hM hfM)

/-- The normalized kernel `κ_w`, as a vector of `ℓ²`, has norm one. -/
theorem norm_inv_sqrt_smul_kernelVec (w : ℂ) :
    ‖((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w‖ = 1 := by
  have h : ‖kernelVec w‖ ^ 2 = ‖fockKernel w w‖ := by
    rw [← inner_kernelVec, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  have hK : 0 < ‖fockKernel w w‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
  refine norm_smul_inv_norm (𝕜 := ℂ) fun h0 ↦ hK.ne ?_
  rw [← h, h0, norm_zero, zero_pow two_ne_zero]

/-- The normalized kernel `κ_{n,w}`, as a vector of `ℓ²`, has norm one. -/
theorem norm_inv_sqrt_smul_kernelVecTrunc (n : ℕ) (w : ℂ) :
    ‖((√‖fockKernelN n w w‖)⁻¹ : ℂ) • kernelVecTrunc n w‖ = 1 := by
  have h : ‖kernelVecTrunc n w‖ ^ 2 = ‖fockKernelN n w w‖ := by
    rw [← inner_kernelVecTrunc, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_norm]
  have hK := norm_fockKernelN_self_pos n w
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
  refine norm_smul_inv_norm (𝕜 := ℂ) fun h0 ↦ hK.ne ?_
  rw [← h, h0, norm_zero, zero_pow two_ne_zero]

/-! ### Interpolation in the Fock space -/

/-- Interpolation in the Fock space with a bound for the norm. -/
theorem IsInterpolatingFock.exists_constant {Λ : Set ℂ} (h : IsInterpolatingFock Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℂ → ℂ, ∑' w : Λ, ‖a w‖ₑ ^ 2 < ∞ → ∃ f : ℂ → ℂ, MemFock f ∧
      (∀ w ∈ Λ, f w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) = a w) ∧
        fockSq f ≤ ENNReal.ofReal M * ∑' w : Λ, ‖a w‖ₑ ^ 2 := by
  have hH : ∀ b : Λ → ℂ, Summable (fun i ↦ ‖b i‖ ^ 2) →
      ∃ c : lp (fun _ : ℕ ↦ ℂ) 2, ∀ i : Λ, inner ℂ (uVec i) c = b i := by
    intro b hb
    have he : ∀ i : Λ, Function.extend Subtype.val b 0 i = b i := fun i ↦
      Subtype.val_injective.extend_apply _ _ _
    obtain ⟨f, hf, hfa⟩ := h (Function.extend Subtype.val b 0) <| by
      simp only [he, tsum_enorm_sq_eq_ofReal hb, ENNReal.ofReal_lt_top]
    obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
    exact ⟨c, fun i ↦ by rw [inner_uVec, hfa i i.property, he]⟩
  obtain ⟨M, hM, hc⟩ := exists_interpolation_constant hH
  refine ⟨M, hM, fun a ha ↦ ?_⟩
  have hs := summable_of_tsum_enorm_sq_lt_top ha
  obtain ⟨c, hc1, hc2⟩ := hc (fun i ↦ a i) hs
  refine ⟨ofL2 c, memFock_iff_exists_ofL2.2 ⟨c, rfl⟩, fun w hw ↦ ?_, ?_⟩
  · rw [← inner_uVec]
    exact hc1 ⟨w, hw⟩
  · rw [fockSq_ofL2, tsum_enorm_sq_eq_ofReal hs, ← ENNReal.ofReal_mul hM.le]
    exact ENNReal.ofReal_le_ofReal hc2

/-- A set of interpolation is uniformly separated. -/
theorem IsInterpolatingFock.exists_isSeparatedBy {Λ : Set ℂ} (h : IsInterpolatingFock Λ) :
    ∃ δ : ℝ, 0 < δ ∧ IsSeparatedBy δ Λ := by
  obtain ⟨M, hM, hc⟩ := h.exists_constant
  have hpos : 0 < √Real.pi * √M := by positivity
  refine ⟨(√Real.pi * √M)⁻¹, inv_pos.2 hpos, fun x hx y hy hxy ↦ ?_⟩
  set a : ℂ → ℂ := fun w ↦ if w = x then 1 else 0 with ha
  have hsum : ∑' w : Λ, ‖a w‖ₑ ^ 2 = 1 := by
    rw [ha, tsum_enorm_sq_ite_eq hx, eNorm_one, one_pow]
  obtain ⟨f, hf, hfa, hfM⟩ := hc a (by rw [hsum]; exact ENNReal.one_lt_top)
  rw [hsum, mul_one] at hfM
  have h1 : ‖f x‖ * Real.exp (-(Real.pi * ‖x‖ ^ 2 / 2)) = 1 := by
    have := congrArg norm (hfa x hx)
    simpa [ha, Complex.norm_of_nonneg (Real.exp_nonneg _), -Complex.ofReal_exp] using this
  have h0 : f y = 0 := by simpa [ha, hxy.symm, -Complex.ofReal_exp] using hfa y hy
  have h2 : 1 ≤ dist x y * (√Real.pi * √M) := by
    rw [mul_left_comm, ← mul_assoc, ← h1]
    exact hf.norm_mul_exp_le_of_apply_eq_zero hM.le hfM h0
  rwa [inv_eq_one_div, div_le_iff₀ hpos]

/-- **(17)**: `Λ` is a set of interpolation if and only if the normalized kernels satisfy the lower
Riesz inequality. The upper inequality follows, see `isInterpolatingFock_iff_riesz`. -/
theorem isInterpolatingFock_iff_lowerRiesz {Λ : Set ℂ} :
    IsInterpolatingFock Λ ↔ ∃ A : ℝ, 0 < A ∧ LowerRiesz A fockKernel Λ := by
  constructor
  · intro h
    obtain ⟨M, hM, hc⟩ := h.exists_constant
    refine ⟨M⁻¹, inv_pos.2 hM, (lowerRiesz_iff_vec fockSq_sum_uVec).2 fun s a ↦ ?_⟩
    refine le_norm_sum_sq_of_interpolation a ?_
    obtain ⟨b, hb, hsum⟩ := exists_extend_data s a
    obtain ⟨f, hf, hfa, hfM⟩ := hc b (by rw [hsum]; exact ENNReal.ofReal_lt_top)
    obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
    refine ⟨c, fun i hi ↦ ?_, ?_⟩
    · rw [inner_uVec, hfa i i.property, hb i hi]
    · rw [fockSq_ofL2, hsum, ← ENNReal.ofReal_mul hM.le] at hfM
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hM.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).1 hfM
  · rintro ⟨A, hA, h⟩ a ha
    have hs := summable_of_tsum_enorm_sq_lt_top ha
    obtain ⟨c, hc, -⟩ := exists_interpolation_of_le_norm_sum_sq hA
      ((lowerRiesz_iff_vec fockSq_sum_uVec).1 h) (a := fun i : Λ ↦ a i) hs
    refine ⟨ofL2 c, memFock_iff_exists_ofL2.2 ⟨c, rfl⟩, fun w hw ↦ ?_⟩
    rw [← inner_uVec]
    exact hc ⟨w, hw⟩

/-- **(17)**: `Λ` is a set of interpolation if and only if the normalized kernels are a Riesz
sequence. -/
theorem isInterpolatingFock_iff_riesz {Λ : Set ℂ} :
    IsInterpolatingFock Λ ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ LowerRiesz A fockKernel Λ ∧ UpperRiesz B fockKernel Λ := by
  constructor
  · intro h
    obtain ⟨A, hA, hl⟩ := isInterpolatingFock_iff_lowerRiesz.1 h
    obtain ⟨δ, hδ, hsep⟩ := h.exists_isSeparatedBy
    set B : ℝ := tailConst (δ / 2) * (1 : ℕ) with hBdef
    have hB : 0 < B := by
      rw [hBdef, tailConst, Nat.cast_one, mul_one]
      positivity
    refine ⟨A, B, hA, hB, hl,
      (upperRiesz_iff_vec fockSq_sum_uVec enorm_inner_uVec_sq hB.le).2 fun c ↦ ?_⟩
    have := sampleSum_le_fockSq_of_iUnion (Λ := Λ)
      (memFock_iff_exists_ofL2.2 ⟨c, rfl⟩).differentiable hδ (P := fun _ : Fin 1 ↦ Λ)
      (fun _ ↦ hsep) (subset_iUnion (fun _ : Fin 1 ↦ Λ) 0)
    rwa [fockSq_ofL2, ← ENNReal.ofReal_mul hB.le] at this
  · rintro ⟨A, _, hA, -, hl, -⟩
    exact isInterpolatingFock_iff_lowerRiesz.2 ⟨A, hA, hl⟩

/-! ### Interpolation and Riesz sequences in `𝒫ₙ` -/

/-- An interpolating set for `𝒫ₙ` has at most `n + 1` points: the vectors of the normalized kernels
are linearly independent in `ℂⁿ⁺¹`. -/
theorem encard_le_of_lowerRiesz {n : ℕ} {Λ : Set ℂ} {A : ℝ} (hA : 0 < A)
    (h : LowerRiesz A (fockKernelN n) Λ) : Λ.encard ≤ (n + 1 : ℕ) := by
  by_contra hlt
  obtain ⟨t, htΛ, ht⟩ := Set.exists_subset_encard_eq
    (show ((n + 2 : ℕ) : ℕ∞) ≤ Λ.encard from Order.add_one_le_of_lt (not_le.1 hlt))
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  have hli : LinearIndependent ℂ fun w : htf.toFinset ↦ uFin n w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsub : ↑htf.toFinset ⊆ Λ := by simpa using htΛ
    set a : ℂ → ℂ := Function.extend Subtype.val g 0
    have he : ∀ j : htf.toFinset, a j = g j := fun j ↦
      Subtype.val_injective.extend_apply _ _ _
    have h0 : ∑ w ∈ htf.toFinset, a w • uFin n w = 0 := by
      rw [← Finset.sum_coe_sort]
      simpa only [he] using hg
    have := h _ hsub a
    rw [fockSq_sum_uFin, h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    have hS : ∑ w ∈ htf.toFinset, ‖a w‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right this hA)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hS
    have := hS i i.property
    rwa [he, sq_eq_zero_iff, norm_eq_zero] at this
  have hcard := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at hcard
  rw [htf.encard_eq_coe_toFinset_card, Nat.cast_inj] at ht
  omega

/-- For the kernels of `𝒫ₙ` the lower Riesz inequality with the constant `A` is interpolation with
`‖p‖² ≤ A⁻¹ ‖a‖²`. (The paper writes `A` in place of `A⁻¹` after Definition 6.1.) -/
theorem lowerRiesz_iff_interpolation {n : ℕ} {Λ : Set ℂ} {A : ℝ} (hA : 0 < A) :
    LowerRiesz A (fockKernelN n) Λ ↔ ∀ a : ℂ → ℂ, ∃ p : ℂ[X],
      p.natDegree ≤ n ∧ (∀ w ∈ Λ, p.eval w / (√‖fockKernelN n w w‖ : ℝ) = a w) ∧
        fockSq (fun z ↦ p.eval z) ≤ ENNReal.ofReal A⁻¹ * ∑' w : Λ, ‖a w‖ₑ ^ 2 := by
  constructor
  · intro h a
    have : Finite Λ := (finite_of_encard_le_coe (encard_le_of_lowerRiesz hA h)).to_subtype
    have hs : Summable fun i : Λ ↦ ‖a i‖ ^ 2 := Summable.of_finite
    obtain ⟨c, hc, hcn⟩ := exists_interpolation_of_le_norm_sum_sq hA
      ((lowerRiesz_iff_vec (fockSq_sum_uFin n)).1 h) (a := fun i : Λ ↦ a i) hs
    refine ⟨polyOfVec c, natDegree_polyOfVec_le c, fun w hw ↦ ?_, ?_⟩
    · rw [← inner_uFin]
      exact hc ⟨w, hw⟩
    · rw [fockSq_polyOfVec, tsum_enorm_sq_eq_ofReal hs, ← ENNReal.ofReal_mul (inv_pos.2 hA).le]
      exact ENNReal.ofReal_le_ofReal hcn
  · intro h
    refine (lowerRiesz_iff_vec (fockSq_sum_uFin n)).2 fun s a ↦ ?_
    obtain ⟨b, hb, hsum⟩ := exists_extend_data s a
    obtain ⟨p, hp, hpa, hpM⟩ := h b
    obtain ⟨c, rfl⟩ := exists_eq_polyOfVec hp
    have key := le_norm_sum_sq_of_interpolation (v := fun i : Λ ↦ uFin n i) (s := s)
      (M := A⁻¹) a ⟨c, fun i hi ↦ by rw [inner_uFin, hpa i i.property, hb i hi], by
        rw [fockSq_polyOfVec, hsum, ← ENNReal.ofReal_mul (inv_pos.2 hA).le] at hpM
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_pos.2 hA).le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).1 hpM⟩
    rwa [inv_inv] at key

private theorem upperRiesz_iff_upperMZ_of_nonneg {n : ℕ} {Λ : Set ℂ} {B : ℝ} (hB : 0 ≤ B) :
    UpperRiesz B (fockKernelN n) Λ ↔ UpperMZ B n Λ := by
  rw [upperRiesz_iff_vec (fockSq_sum_uFin n) enorm_inner_uFin_sq hB]
  constructor
  · intro h p hp
    obtain ⟨c, rfl⟩ := exists_eq_polyOfVec hp
    rw [fockSq_polyOfVec, ← ENNReal.ofReal_mul hB]
    exact h c
  · intro h c
    have := h _ (natDegree_polyOfVec_le c)
    rwa [fockSq_polyOfVec, ← ENNReal.ofReal_mul hB] at this

/-- For the kernels of `𝒫ₙ` the upper Riesz inequality is the upper Marcinkiewicz–Zygmund
inequality. -/
theorem upperRiesz_iff_upperMZ {n : ℕ} {Λ : Set ℂ} {B : ℝ} :
    UpperRiesz B (fockKernelN n) Λ ↔ UpperMZ B n Λ := by
  rcases le_total 0 B with hB | hB
  · exact upperRiesz_iff_upperMZ_of_nonneg hB
  · have h0 := upperRiesz_iff_upperMZ_of_nonneg (n := n) (Λ := Λ) le_rfl
    have e : ∀ (s : Finset ℂ) (a : ℂ → ℂ),
        ENNReal.ofReal (B * ∑ w ∈ s, ‖a w‖ ^ 2) = 0 := fun s a ↦
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hB (by positivity))
    simpa [UpperRiesz, UpperMZ, e, ENNReal.ofReal_of_nonpos hB] using h0

/-- The Gram matrix `G_{μλ} = ⟨κ_{n,λ}, κ_{n,μ}⟩` of the normalized kernels of `𝒫ₙ`. -/
noncomputable def gramMatrix (n : ℕ) (s : Finset ℂ) : Matrix s s ℂ :=
  fun μ w ↦ fockKernelN n μ w / (√‖fockKernelN n μ μ‖ * √‖fockKernelN n w w‖ : ℝ)

/-- The entries of the Gram matrix are the inner products in the Fock space. -/
theorem gramMatrix_eq_integral (n : ℕ) (s : Finset ℂ) (μ w : s) :
    gramMatrix n s μ w = ∫ z, normKernel (fockKernelN n) w z *
      conj (normKernel (fockKernelN n) μ z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
  have h : ∀ x z : ℂ, normKernel (fockKernelN n) x z = ofL2 (uTrunc n x) z := by
    intro x z
    rw [uTrunc, ofL2_smul, ofL2_kernelVecTrunc, normKernel, div_eq_inv_mul]
  simp only [h]
  rw [integral_ofL2_mul_conj, uTrunc, uTrunc, inner_smul_left, inner_smul_right,
    inner_kernelVecTrunc, map_inv₀, Complex.conj_ofReal, gramMatrix, Complex.ofReal_mul,
    div_eq_inv_mul, mul_inv, mul_assoc]

open scoped ComplexOrder in
/-- The condition after Definition 6.1: the lower Riesz inequality with the constant `A` means that
the smallest eigenvalue of the Gram matrix is at least `A`. -/
theorem lowerRiesz_iff_posSemidef {n : ℕ} (s : Finset ℂ) {A : ℝ} :
    LowerRiesz A (fockKernelN n) s ↔ (gramMatrix n s - (A : ℂ) • 1).PosSemidef := by
  set v : s → EuclideanSpace ℂ (Fin (n + 1)) := fun i ↦ uFin n i with hv
  have hG : gramMatrix n s = Matrix.gram ℂ v := by
    ext μ w
    rw [Matrix.gram_apply, hv]
    simp only [uFin, inner_smul_left, inner_smul_right, inner_kernelVecN, map_inv₀,
      Complex.conj_ofReal, gramMatrix, Complex.ofReal_mul, div_eq_inv_mul, mul_inv]
    ring
  have hq : ∀ x : s → ℂ,
      dotProduct (star x) ((gramMatrix n s - (A : ℂ) • 1).mulVec x) =
        ((‖∑ i, x i • v i‖ ^ 2 - A * ∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have h1 : dotProduct (star x) x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, Complex.ofReal_pow]
        exact Complex.conj_mul' (x i)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, h1, hG, Matrix.star_dotProduct_gram_mulVec, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul]
    rfl
  have hherm : (gramMatrix n s - (A : ℂ) • 1).IsHermitian := by
    rw [hG]
    refine (Matrix.isHermitian_gram ℂ v).sub ?_
    exact Matrix.isHermitian_one.smul (Complex.conj_ofReal A)
  rw [lowerRiesz_iff_vec (fockSq_sum_uFin n), Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right hherm]
  simp only [hq, Complex.zero_le_real, sub_nonneg]
  refine ⟨fun h x ↦ h Finset.univ x, fun h t a ↦ ?_⟩
  have := h fun i ↦ if i ∈ t then a i else 0
  simp only [apply_ite norm, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] at this
  exact this

/-! ### Theorem 6.1 -/

private theorem norm_uVec_sub_uTrunc_sq_le (n : ℕ) (w : ℂ) :
    ‖uVec w - uTrunc n w‖ ^ 2 ≤
      2 * (1 - incGamma n (Real.pi * ‖w‖ ^ 2) / n.factorial) := by
  set q : ℝ := incGamma n (Real.pi * ‖w‖ ^ 2) / n.factorial
  have hx : 0 ≤ Real.pi * ‖w‖ ^ 2 := by positivity
  have hq0 : 0 ≤ q := div_nonneg (incGamma_pos n hx).le (Nat.cast_nonneg _)
  have hq1 : q ≤ 1 :=
    div_le_one_of_le₀ (incGamma_le_factorial n hx) (Nat.cast_nonneg _)
  set E : ℝ := Real.exp (Real.pi * ‖w‖ ^ 2)
  have hE0 : 0 < E := Real.exp_pos _
  have hK : ‖fockKernel w w‖ = E := by
    rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  have hKn : ‖fockKernelN n w w‖ = E * q := norm_fockKernelN_self n w
  have hin : inner ℂ (kernelVec w) (kernelVecTrunc n w) = ((E * q : ℝ) : ℂ) := by
    have h1 : inner ℂ (kernelVec w) (kernelVecTrunc n w) = fockKernelN n w w :=
      ofL2_kernelVecTrunc n w w
    rw [h1, ← hKn, lemma2_1_diag, Complex.norm_of_nonneg]
    exact mul_nonneg (Real.exp_nonneg _) hq0
  have h2 : inner ℂ (uVec w) (uTrunc n w) = ((√q : ℝ) : ℂ) := by
    rw [uVec, uTrunc, inner_smul_left, inner_smul_right, hin, map_inv₀, Complex.conj_ofReal,
      hK, hKn, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Real.sqrt_mul hE0.le]
    congr 1
    have hsE : √E ≠ 0 := (Real.sqrt_pos.2 hE0).ne'
    rcases hq0.eq_or_lt with h0 | h0
    · simp [← h0]
    have hsq : √q ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    field_simp
    rw [Real.sq_sqrt hE0.le, Real.sq_sqrt h0.le]
  have h3 : q ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu : ‖uVec w‖ = 1 := norm_inv_sqrt_smul_kernelVec w
  have hv : ‖uTrunc n w‖ = 1 := norm_inv_sqrt_smul_kernelVecTrunc n w
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv, h2, RCLike.re_to_complex,
    Complex.ofReal_re]
  linarith

/-- The diagonal of the matrix `E` in the proof of Theorem 6.1:
`‖κ_λ - κ_{n,λ}‖² ≤ 2 (1 - Γ(n + 1, π|λ|²) / n!)`. -/
theorem fockSq_normKernel_sub_le (n : ℕ) (w : ℂ) :
    fockSq (fun z ↦ normKernel fockKernel w z - normKernel (fockKernelN n) w z) ≤
      ENNReal.ofReal (2 * (1 - incGamma n (Real.pi * ‖w‖ ^ 2) / n.factorial)) := by
  have h : (fun z ↦ normKernel fockKernel w z - normKernel (fockKernelN n) w z) =
      ofL2 (uVec w - uTrunc n w) := by
    ext z
    have h1 : ofL2 (uVec w - uTrunc n w) z = ofL2 (uVec w) z - ofL2 (uTrunc n w) z :=
      inner_sub_right _ _ _
    have h2 : ofL2 (kernelVec w) z = fockKernel z w := inner_kernelVec z w
    rw [h1, uVec, uTrunc, ofL2_smul, ofL2_smul, ofL2_kernelVecTrunc, h2, normKernel,
      normKernel, div_eq_inv_mul, div_eq_inv_mul]
  rw [h, fockSq_ofL2]
  exact ENNReal.ofReal_le_ofReal (norm_uVec_sub_uTrunc_sq_le n w)

/-- The points of a `δ`-separated set in the disc `πρ² ≤ x`, `x ≤ n`, are at most `C n`. -/
private theorem card_inter_fockDisc_le {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : IsSeparatedBy δ Λ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ n) :
    (Λ ∩ fockDisc x).Finite ∧ ∀ s : Finset ℂ, ↑s ⊆ Λ ∩ fockDisc x →
      (s.card : ℝ) ≤ (2 / (√Real.pi * δ) + 1) ^ 2 * n := by
  have hsub : Λ ∩ fockDisc x ⊆ Λ ∩ closedBall 0 √(n / Real.pi) := by
    refine inter_subset_inter_right _ ?_
    rw [← fockDisc_eq_closedBall (Nat.cast_nonneg n)]
    exact fun z (hz : _ ≤ x) ↦ le_trans hz hx
  have hle : ((Λ ∩ fockDisc x).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * √(n / Real.pi) / δ + 1) ^ 2) :=
    le_trans (by exact_mod_cast encard_le_encard hsub)
      (hsep.encard_inter_closedBall_le hδ 0 _)
  have hfin : (Λ ∩ fockDisc x).Finite := by
    rw [← encard_ne_top_iff]
    intro h
    rw [h] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  refine ⟨hfin, fun s hs ↦ ?_⟩
  have h1 : (s.card : ℝ) ≤ (2 * √(n / Real.pi) / δ + 1) ^ 2 := by
    have h2 : (s.card : ℕ∞) ≤ (Λ ∩ fockDisc x).encard := by
      rw [← encard_coe_eq_coe_finsetCard]
      exact encard_le_encard hs
    have h3 : (s.card : ℝ≥0∞) ≤ ((Λ ∩ fockDisc x).encard : ℝ≥0∞) := by exact_mod_cast h2
    have := h3.trans hle
    rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at this
  refine h1.trans ?_
  have hn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have h4 : 2 * √(n / Real.pi) / δ + 1 ≤ (2 / (√Real.pi * δ) + 1) * √n := by
    have e : 2 * √(n / Real.pi) / δ = 2 / (√Real.pi * δ) * √n := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      ring
    rw [e, add_one_mul]
    gcongr
  calc _ ≤ ((2 / (√Real.pi * δ) + 1) * √n) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The estimate (19) for one point of the disc. -/
private theorem norm_uVec_sub_uTrunc_sq_le_exp {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {w : ℂ} (hw : w ∈ fockDisc (n - √n * (√(2 * Real.log n) + τ))) :
    ‖uVec w - uTrunc n w‖ ^ 2 ≤ Real.exp (-(τ ^ 2 / 2)) / n := by
  set t : ℝ := √(2 * Real.log n) + τ with ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hτ
  have hw' : Real.pi * ‖w‖ ^ 2 ≤ n - √n * t := hw
  have hx0 : 0 ≤ Real.pi * ‖w‖ ^ 2 := by positivity
  have htn : t ≤ √n := by
    have h1 : √n * t ≤ √n * √n := by
      rw [Real.mul_self_sqrt hn0.le]
      linarith
    exact le_of_mul_le_mul_left h1 (Real.sqrt_pos.2 hn0)
  have h1 := proposition3_1_iii ht0 htn
  have h2 : incGamma n (n - √n * t) ≤ incGamma n (Real.pi * ‖w‖ ^ 2) :=
    incGamma_antitoneOn n hx0 (hx0.trans hw') hw'
  have h3 : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(τ ^ 2 / 2)) / n := by
    have h4 : 2 * Real.log n + τ ^ 2 ≤ t ^ 2 := by
      have h5 := Real.sq_sqrt (show 0 ≤ 2 * Real.log n by positivity)
      have h6 : 0 ≤ √(2 * Real.log n) * τ := mul_nonneg (Real.sqrt_nonneg _) hτ.le
      rw [ht]
      nlinarith
    calc Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(τ ^ 2 / 2) - Real.log n) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log hn0]
  refine (norm_uVec_sub_uTrunc_sq_le n w).trans (le_trans ?_ h3)
  have h7 : incGamma n (n - √n * t) / n.factorial ≤
      incGamma n (Real.pi * ‖w‖ ^ 2) / n.factorial := by gcongr
  linarith

/-- The perturbation argument in the proof of Theorem 6.1. -/
private theorem riesz_perturbation {E : Type*} [SeminormedAddCommGroup E] {x y : E}
    {A B S : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hl : A * S ≤ ‖x‖ ^ 2)
    (hu : ‖x‖ ^ 2 ≤ B * S) (hd : ‖x - y‖ ^ 2 ≤ A / 4 * S) :
    A / 4 * S ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ (B + A / 4 + √(A * B)) * S := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = a ^ 2 :=
    ⟨√A, Real.sqrt_nonneg _, (Real.sq_sqrt hA).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = b ^ 2 :=
    ⟨√B, Real.sqrt_nonneg _, (Real.sq_sqrt hB).symm⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ S = r ^ 2 :=
    ⟨√S, Real.sqrt_nonneg _, (Real.sq_sqrt hS).symm⟩
  have h1 : a * r ≤ ‖x‖ := by
    rw [← mul_pow] at hl
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha hr) (norm_nonneg _) two_ne_zero).1 hl
  have h2 : ‖x‖ ≤ b * r := by
    rw [← mul_pow] at hu
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hb hr) two_ne_zero).1 hu
  have h3 : ‖x - y‖ ≤ a * r / 2 := by
    have e : a ^ 2 / 4 * r ^ 2 = (a * r / 2) ^ 2 := by ring
    rw [e] at hd
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hd
  have h4 : a * r / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le x y
    linarith
  have h5 : ‖y‖ ≤ b * r + a * r / 2 := by
    have := norm_le_norm_add_norm_sub x y
    linarith
  constructor
  · have := pow_le_pow_left₀ (by positivity) h4 2
    linear_combination this
  · have := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg ha hb)]
    linear_combination this

/-- **Theorem 6.1**, with the constants: if the normalized kernels of `Λ` are a Riesz sequence with
bounds `A`, `B`, then for `τ` large the normalized kernels of `𝒫ₙ` for the sets `Λ ∩ B_{ρₙ}`,
`πρₙ² = n - √n (√(2 log n) + τ)`, are Riesz sequences with bounds `A/4` and `B + A/4 + √(AB)`. -/
theorem theorem6_1_bounds {Λ : Set ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hl : LowerRiesz A fockKernel Λ) (hu : UpperRiesz B fockKernel Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))).Finite ∧
        LowerRiesz (A / 4) (fockKernelN n) (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))) ∧
          UpperRiesz (B + A / 4 + √(A * B)) (fockKernelN n)
            (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))) := by
  obtain ⟨δ, hδ, hsep⟩ :=
    (isInterpolatingFock_iff_lowerRiesz.2 ⟨A, hA, hl⟩).exists_isSeparatedBy
  set C : ℝ := (2 / (√Real.pi * δ) + 1) ^ 2
  have hC0 : 0 ≤ C := sq_nonneg _
  refine ⟨max 1 (8 * C / A), lt_max_of_lt_left one_pos, fun τ hτ ↦ ⟨1, fun n hn ↦ ?_⟩⟩
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ0 : 0 < τ := one_pos.trans_le hτ1
  have hsmall : C * Real.exp (-(τ ^ 2 / 2)) ≤ A / 4 := by
    have h1 : Real.exp (-(τ ^ 2 / 2)) ≤ 2 / τ := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hτ0]
      have := Real.add_one_le_exp (τ ^ 2 / 2)
      nlinarith
    have h2 : 8 * C ≤ τ * A := (div_le_iff₀ hA).1 ((le_max_right _ _).trans hτ)
    refine (mul_le_mul_of_nonneg_left h1 hC0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hτ0]
    linarith
  have hx : (n : ℝ) - √n * (√(2 * Real.log n) + τ) ≤ n :=
    sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hτ0.le))
  obtain ⟨hfin, hcard⟩ := card_inter_fockDisc_le hδ hsep hn hx
  set L := Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))
  have key : ∀ s : Finset ℂ, ↑s ⊆ L → ∀ a : ℂ → ℂ,
      A / 4 * ∑ w ∈ s, ‖a w‖ ^ 2 ≤ ‖∑ w ∈ s, a w • uTrunc n w‖ ^ 2 ∧
        ‖∑ w ∈ s, a w • uTrunc n w‖ ^ 2 ≤
          (B + A / 4 + √(A * B)) * ∑ w ∈ s, ‖a w‖ ^ 2 := by
    intro s hs a
    have hsΛ : ↑s ⊆ Λ := hs.trans inter_subset_left
    have hS : 0 ≤ ∑ w ∈ s, ‖a w‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := hl s hsΛ a
    rw [fockSq_sum_uVec, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h1
    have h2 := hu s hsΛ a
    rw [fockSq_sum_uVec, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le hS)] at h2
    refine riesz_perturbation hA.le hB.le hS h1 h2 ?_
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    refine (norm_sum_smul_sq_le s a fun w ↦ uVec w - uTrunc n w).trans
      (mul_le_mul_of_nonneg_right ?_ hS)
    have : (0 : ℝ) < n := by exact_mod_cast hn
    calc ∑ w ∈ s, ‖uVec w - uTrunc n w‖ ^ 2
        ≤ ∑ _w ∈ s, Real.exp (-(τ ^ 2 / 2)) / n :=
          Finset.sum_le_sum fun w hw ↦ norm_uVec_sub_uTrunc_sq_le_exp hn hτ0 (hs hw).2
      _ = s.card * (Real.exp (-(τ ^ 2 / 2)) / n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * n * (Real.exp (-(τ ^ 2 / 2)) / n) := by
          gcongr
          exact hcard s hs
      _ = C * Real.exp (-(τ ^ 2 / 2)) := by field_simp
      _ ≤ A / 4 := hsmall
  have hsum : ∀ (s : Finset ℂ) (a : ℂ → ℂ),
      fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) w z) =
        ENNReal.ofReal (‖∑ w ∈ s, a w • uTrunc n w‖ ^ 2) :=
    fun s a ↦ fockSq_sum_normKernel_trunc n s a id
  refine ⟨hfin, fun s hs a ↦ ?_, fun s hs a ↦ ?_⟩
  · rw [hsum]
    exact ENNReal.ofReal_le_ofReal (key s hs a).1
  · rw [hsum]
    exact ENNReal.ofReal_le_ofReal (key s hs a).2

/-- **Theorem 6.1**: if `Λ` is a set of interpolation, then for `τ` large enough the sets
`Λ ∩ B_{ρₙ}`, `πρₙ² = n - √n (√(2 log n) + τ)`, form a uniform interpolating family. -/
theorem theorem6_1 {Λ : Set ℂ} (hΛ : IsInterpolatingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      IsUniformRiesz fun n ↦ Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ)) := by
  obtain ⟨A, B, hA, hB, hl, hu⟩ := isInterpolatingFock_iff_riesz.1 hΛ
  obtain ⟨τ₀, hτ₀, h⟩ := theorem6_1_bounds hA hB hl hu
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨n₀, hn⟩ := h τ hτ
  exact ⟨A / 4, B + A / 4 + √(A * B), by positivity, by positivity, n₀, hn⟩

/-- A uniform interpolating family in the sense of Definition 6.1 is one in the sense of the
introduction. -/
theorem IsUniformRiesz.isUniformInterpolating {Λ : ℕ → Set ℂ} (h : IsUniformRiesz Λ) :
    IsUniformInterpolating Λ := by
  obtain ⟨A, _, hA, -, n₀, hn⟩ := h
  exact ⟨A⁻¹, inv_pos.2 hA, n₀, fun n hn' ↦
    ⟨(hn n hn').1, (lowerRiesz_iff_interpolation hA).1 (hn n hn').2.1⟩⟩

/-- **Theorem 1.2 (i)**. -/
theorem theorem1_2_i {Λ : Set ℂ} (hΛ : IsInterpolatingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      IsUniformInterpolating fun n ↦ Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ)) := by
  obtain ⟨τ₀, hτ₀, h⟩ := theorem6_1 hΛ
  exact ⟨τ₀, hτ₀, fun τ hτ ↦ (h τ hτ).isUniformInterpolating⟩

end MZFock

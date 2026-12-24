/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Riesz sequences, Bessel sequences and interpolation in a Hilbert space

For a family `v` of vectors of a Hilbert space, the relation between the interpolation problem
`⟪v i, x⟫ = a i` and the inequalities `A ∑ |a i|² ≤ ‖∑ a i • v i‖² ≤ B ∑ |a i|²`. They are used
for the interpolation and Riesz conditions of Section 6 of K. Gröchenig, J. Ortega-Cerdà,
*Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*.

A solution of the interpolation problem with a norm bound comes from the open mapping theorem; it
gives the lower inequality by Cauchy–Schwarz. Conversely the lower inequality allows to define a
bounded functional on the span of the `v i`, which is extended by Hahn–Banach and represented by a
vector. The upper inequality is dual to the Bessel inequality.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H}

/-- If the interpolation problem can be solved for all data in `ℓ²`, it can be solved with a bound
for the norm (open mapping theorem). -/
theorem exists_interpolation_constant [CompleteSpace H]
    (h : ∀ a : ι → ℂ, Summable (fun i ↦ ‖a i‖ ^ 2) → ∃ x : H, ∀ i, inner ℂ (v i) x = a i) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ι → ℂ, Summable (fun i ↦ ‖a i‖ ^ 2) →
      ∃ x : H, (∀ i, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ M * ∑' i, ‖a i‖ ^ 2 := by
  let E := lp (fun _ : ι ↦ ℂ) 2
  let G : Submodule ℂ (H × E) :=
    { carrier := {q | ∀ i, inner ℂ (v i) q.1 = q.2 i}
      add_mem' := fun {q r} hq hr i ↦ by
        rw [Prod.fst_add, Prod.snd_add, inner_add_right, hq i, hr i]; rfl
      zero_mem' := fun i ↦ by rw [Prod.fst_zero, Prod.snd_zero, inner_zero_right]; rfl
      smul_mem' := fun c q hq i ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hq i]; rfl }
  have hev (i : ι) : Continuous fun b : E ↦ b i :=
    (lp.lipschitzWith_one_eval 2 i).continuous
  have hG : IsClosed (G : Set (H × E)) := by
    change IsClosed {q : H × E | ∀ i, inner ℂ (v i) q.1 = q.2 i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_eq (continuous_const.inner continuous_fst) ((hev i).comp continuous_snd)
  have : CompleteSpace G := hG.completeSpace_coe
  have hmem (b : ι → ℂ) (hb : Summable fun i ↦ ‖b i‖ ^ 2) : Memℓp b 2 :=
    memℓp_gen (by simpa using hb)
  let P : G →L[ℂ] E := (ContinuousLinearMap.snd ℂ H E).comp G.subtypeL
  have hP : Function.Surjective P := fun b ↦ by
    have hb : Summable fun i ↦ ‖b i‖ ^ 2 := by
      simpa using (lp.memℓp b).summable (p := 2) (by norm_num)
    obtain ⟨x, hx⟩ := h b hb
    exact ⟨⟨(x, b), hx⟩, rfl⟩
  obtain ⟨C, hC, hpre⟩ := P.exists_preimage_norm_le hP
  refine ⟨C ^ 2, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨⟨⟨x, b⟩, hq⟩, hPq, hnorm⟩ := hpre ⟨a, hmem a ha⟩
  change b = ⟨a, hmem a ha⟩ at hPq
  subst hPq
  refine ⟨x, hq, ?_⟩
  have hb : ‖(⟨a, hmem a ha⟩ : E)‖ ^ 2 = ∑' i, ‖a i‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (⟨a, hmem a ha⟩ : E)
    simpa using this
  rw [← hb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans hnorm) 2

/-- Interpolation with the constant `M` gives the lower Riesz inequality with the constant
`M⁻¹`. -/
theorem le_norm_sum_sq_of_interpolation {s : Finset ι} {M : ℝ} (a : ι → ℂ)
    (h : ∃ x : H, (∀ i ∈ s, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ M * ∑ i ∈ s, ‖a i‖ ^ 2) :
    M⁻¹ * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
  obtain ⟨x, hx, hxM⟩ := h
  set S := ∑ i ∈ s, ‖a i‖ ^ 2 with hS
  set y := ∑ i ∈ s, a i • v i with hy
  have hS0 : 0 ≤ S := by positivity
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    positivity
  have hinner : inner ℂ y x = (S : ℂ) := by
    rw [hy, sum_inner, hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_smul_left, hx i hi, Complex.conj_mul', Complex.ofReal_pow]
  have hCS : S ≤ ‖y‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [hinner, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h2 : S * S ≤ (‖y‖ ^ 2 * M) * S := by
    calc S * S ≤ (‖y‖ * ‖x‖) * (‖y‖ * ‖x‖) := mul_le_mul hCS hCS hS0 (by positivity)
      _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ ‖y‖ ^ 2 * (M * S) := mul_le_mul_of_nonneg_left hxM (sq_nonneg _)
      _ = (‖y‖ ^ 2 * M) * S := by ring
  have h3 : S ≤ ‖y‖ ^ 2 * M := le_of_mul_le_mul_right h2 hpos
  have hM : 0 < M := pos_of_mul_pos_right (hpos.trans_le h3) (sq_nonneg _)
  rwa [inv_mul_le_iff₀ hM, mul_comm]

/-- The lower Riesz inequality for the finite sums gives the solution of the interpolation problem
for all data in `ℓ²`, with a bound for the norm. -/
theorem exists_interpolation_of_le_norm_sum_sq [CompleteSpace H] {A : ℝ} (hA : 0 < A)
    (h : ∀ (s : Finset ι) (a : ι → ℂ),
      A * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2) {a : ι → ℂ}
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) :
    ∃ x : H, (∀ i, inner ℂ (v i) x = a i) ∧ ‖x‖ ^ 2 ≤ A⁻¹ * ∑' i, ‖a i‖ ^ 2 := by
  set S := ∑' i, ‖a i‖ ^ 2
  set T : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ v with hT
  set ℓ : (ι →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun i ↦ conj (a i)) with hℓ
  have hlow (c : ι →₀ ℂ) : A * ∑ i ∈ c.support, ‖c i‖ ^ 2 ≤ ‖T c‖ ^ 2 :=
    h c.support c
  have hinj : Function.Injective T := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun c hc ↦ ?_)
    have h0 := hlow c
    rw [hc, norm_zero, zero_pow two_ne_zero] at h0
    have h1 : ∑ i ∈ c.support, ‖c i‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hA) (by positivity)
    ext i
    by_cases hi : i ∈ c.support
    · simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖c j‖).1 h1 i hi
    · simpa using hi
  set C := √(A⁻¹ * S) with hC
  have hbound (c : ι →₀ ℂ) : ‖ℓ c‖ ≤ C * ‖T c‖ := by
    have h1 : ‖ℓ c‖ ≤ ∑ i ∈ c.support, ‖c i‖ * ‖a i‖ := by
      rw [hℓ, Finsupp.linearCombination_apply, Finsupp.sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_smul, RCLike.norm_conj]
    have h2 : ∑ i ∈ c.support, ‖a i‖ ^ 2 ≤ S := ha.sum_le_tsum _ fun i _ ↦ sq_nonneg _
    have h3 : ∑ i ∈ c.support, ‖c i‖ ^ 2 ≤ A⁻¹ * ‖T c‖ ^ 2 := by
      rw [le_inv_mul_iff₀ hA]
      exact hlow c
    have : 0 ≤ S := tsum_nonneg fun i ↦ sq_nonneg _
    refine h1.trans ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_)
    rw [mul_pow, hC, Real.sq_sqrt (by positivity)]
    calc (∑ i ∈ c.support, ‖c i‖ * ‖a i‖) ^ 2
        ≤ (∑ i ∈ c.support, ‖c i‖ ^ 2) * ∑ i ∈ c.support, ‖a i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (A⁻¹ * ‖T c‖ ^ 2) * S := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = A⁻¹ * S * ‖T c‖ ^ 2 := by ring
  set e := LinearEquiv.ofInjective T hinj with he
  set f : LinearMap.range T →ₗ[ℂ] ℂ := ℓ.comp e.symm.toLinearMap with hf
  have hfb (y : LinearMap.range T) : ‖f y‖ ≤ C * ‖y‖ := by
    obtain ⟨c, rfl⟩ := e.surjective y
    have : f (e c) = ℓ c := by simp [hf]
    rw [this]
    exact hbound c
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq _ (f.mkContinuous C hfb)
  set x := (InnerProductSpace.toDual ℂ H).symm g with hx
  refine ⟨x, fun i ↦ ?_, ?_⟩
  · have h1 : g (v i) = conj (a i) := by
      have h2 : ((e (Finsupp.single i 1) : LinearMap.range T) : H) = v i := by
        simp [he, hT]
      rw [← h2, hg, LinearMap.mkContinuous_apply]
      simp [hf, hℓ]
    rw [← inner_conj_symm, hx, InnerProductSpace.toDual_symm_apply, h1, Complex.conj_conj]
  · have h1 : ‖x‖ ≤ C := by
      rw [hx, LinearIsometryEquiv.norm_map, hgn]
      exact f.mkContinuous_norm_le (Real.sqrt_nonneg _) hfb
    have : 0 ≤ S := tsum_nonneg fun i ↦ sq_nonneg _
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [hC, Real.sq_sqrt (by positivity)]

/-- The upper Riesz inequality is the Bessel inequality. -/
theorem norm_sum_sq_le_iff_sum_inner_sq_le {s : Finset ι} {B : ℝ} (hB : 0 ≤ B) :
    (∀ a : ι → ℂ, ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖a i‖ ^ 2) ↔
      ∀ x : H, ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  have hsum (a : ι → ℂ) (x : H) :
      inner ℂ (∑ i ∈ s, a i • v i) x = ∑ i ∈ s, conj (a i) * inner ℂ (v i) x := by
    simp only [sum_inner, inner_smul_left]
  constructor
  · intro h x
    set b : ι → ℂ := fun i ↦ inner ℂ (v i) x
    set S := ∑ i ∈ s, ‖b i‖ ^ 2 with hS
    set y := ∑ i ∈ s, b i • v i with hy
    change S ≤ B * ‖x‖ ^ 2
    have hS0 : 0 ≤ S := by positivity
    rcases hS0.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    have hinner : inner ℂ y x = (S : ℂ) := by
      rw [hy, hsum, hS, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hCS : S ≤ ‖y‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) y x
      rwa [hinner, Complex.norm_real, Real.norm_of_nonneg hS0] at this
    refine le_of_mul_le_mul_right ?_ hpos
    calc S * S ≤ (‖y‖ * ‖x‖) * (‖y‖ * ‖x‖) := mul_le_mul hCS hCS hS0 (by positivity)
      _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ (B * S) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (h b) (sq_nonneg _)
      _ = B * ‖x‖ ^ 2 * S := by ring
  · intro h a
    set y := ∑ i ∈ s, a i • v i
    set S := ∑ i ∈ s, ‖a i‖ ^ 2
    have hS0 : 0 ≤ S := by positivity
    rcases (sq_nonneg ‖y‖).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    have h1 : ‖y‖ ^ 2 ≤ ∑ i ∈ s, ‖a i‖ * ‖inner ℂ (v i) y‖ := by
      have e1 : ‖y‖ ^ 2 = ‖inner ℂ y y‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      have e2 : inner ℂ y y = ∑ i ∈ s, conj (a i) * inner ℂ (v i) y := hsum a y
      rw [e1, e2]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
    refine le_of_mul_le_mul_right ?_ hpos
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ (∑ i ∈ s, ‖a i‖ * ‖inner ℂ (v i) y‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ ≤ S * ∑ i ∈ s, ‖inner ℂ (v i) y‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ S * (B * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (h y) hS0
      _ = B * S * ‖y‖ ^ 2 := by ring

/-- For a number of vectors equal to the dimension, the lower frame inequality implies the lower
Riesz inequality with the same constant. -/
theorem le_norm_sum_sq_of_card_eq_finrank [FiniteDimensional ℂ H] {s : Finset ι} {A : ℝ}
    (hs : s.card = Module.finrank ℂ H)
    (h : ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2) (a : ι → ℂ) :
    A * ∑ i ∈ s, ‖a i‖ ^ 2 ≤ ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
  rcases le_or_gt A 0 with hA | hA
  · exact (mul_nonpos_of_nonpos_of_nonneg hA (by positivity)).trans (sq_nonneg _)
  set L : H →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun i ↦ (innerSL ℂ (v i)).toLinearMap
  have hLx (x : H) (i : s) : L x i = inner ℂ (v i) x := rfl
  have hinj : Function.Injective L := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_)
    have h0 : ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have : inner ℂ (v i) x = 0 := by simpa [hLx] using congr_fun hx ⟨i, hi⟩
      simp [this]
    have h1 : ‖x‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right ((h x).trans_eq h0) hA) (sq_nonneg _)
    simpa using h1
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hs])).1 hinj
  obtain ⟨x, hx⟩ := hsurj fun i ↦ a i
  have hx' : ∀ i ∈ s, inner ℂ (v i) x = a i := fun i hi ↦ congr_fun hx ⟨i, hi⟩
  have hnorm : ‖x‖ ^ 2 ≤ A⁻¹ * ∑ i ∈ s, ‖a i‖ ^ 2 := by
    rw [le_inv_mul_iff₀ hA]
    refine (h x).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [hx' i hi]
  simpa using le_norm_sum_sq_of_interpolation a ⟨x, hx', hnorm⟩

/-- The norm of a linear combination is bounded by the trace of the Gram matrix. -/
theorem norm_sum_smul_sq_le (s : Finset ι) (a : ι → ℂ) (e : ι → H) :
    ‖∑ i ∈ s, a i • e i‖ ^ 2 ≤ (∑ i ∈ s, ‖e i‖ ^ 2) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h : ‖∑ i ∈ s, a i • e i‖ ≤ ∑ i ∈ s, ‖e i‖ * ‖a i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_comm])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end MZFock

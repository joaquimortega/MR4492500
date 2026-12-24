/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# The distribution of the points of a Marcinkiewicz–Zygmund family (Lemma 5.1)

Lemma 5.1 of Gröchenig and Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in
Fock space*: if `Λ` satisfies the upper inequality of degree `n` with constant `B`, then

* (i) outside the disc `π|z|² < n (1 - ε)` there are at most `B (n + 1) / (1 - ε)ⁿ` points;
* (ii) every disc of radius `ρ` with centre in that disc has at most `4 B e^{πρ²}` points, hence the
  points inside are a union of a bounded number of separated sets;
* the transition region `π|z|² ≥ n - √n τ` has at most `C B √n e^{τ²/2}` points.

The points are counted by testing the upper inequality with a polynomial: the monomial `eₙ` for the
points far from `0`, the kernel `kₙ(·, z)` for the points near `z`.

## Implementation notes

In Lemma 5.1 (ii) the bound `Γ(n + 1, π|z|²) / n! ≥ 3/4` comes from `one_sub_incGamma_le`, since
Proposition 3.1 (v), used in the paper, does not reach the constant (see E-07 in `NOTEBOOK.md`). In
the transition region the estimate `log (1 - u) + u ≥ -u²/2 - 2u³` replaces the one with `u³`; the
constant is still `C = 2e`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- `ofReal c * e ≤ ofReal B` with `c > 0` bounds `e`. -/
private lemma le_ofReal_div_of_mul_le {B c : ℝ} (hc : 0 < c) {e : ℝ≥0∞}
    (h : ENNReal.ofReal c * e ≤ ENNReal.ofReal B) : e ≤ ENNReal.ofReal (B / c) := by
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hc)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- A term of a sampling sum is at least `c` if the corresponding real quotient is. -/
private lemma ofReal_le_enorm_sq_div {c : ℝ} {v k : ℂ} (hk : 0 < ‖k‖)
    (h : c ≤ ‖v‖ ^ 2 / ‖k‖) : ENNReal.ofReal c ≤ ‖v‖ₑ ^ 2 / ‖k‖ₑ := by
  rw [← ofReal_norm v, ← ofReal_norm k, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_div_of_pos hk]
  exact ENNReal.ofReal_le_ofReal h

/-- `kₙ(z, z) ≤ ∑_{k ≤ n} (π|z|²)ᵏ / k!`. -/
private lemma norm_fockKernelN_self_le_sum (n : ℕ) (z : ℂ) :
    ‖fockKernelN n z z‖ ≤
      ∑ k ∈ Finset.range (n + 1), (Real.pi * ‖z‖ ^ 2) ^ k / k.factorial := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_natCast, mul_assoc, ← sq]

/-- The normalized monomial `eₙ` as a polynomial. -/
private lemma exists_polynomial_monomialFock (n : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧
      (∀ z, ‖p.eval z‖ ^ 2 = (Real.pi * ‖z‖ ^ 2) ^ n / n.factorial) ∧
        fockSq (fun z ↦ p.eval z) = 1 := by
  have h0 : (0 : ℝ) ≤ Real.pi ^ n / n.factorial := by positivity
  set c : ℂ := ((√(Real.pi ^ n / n.factorial) : ℝ) : ℂ) with hc
  have hnc : ‖c‖ ^ 2 = Real.pi ^ n / n.factorial := by
    rw [hc, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have hdeg : (C c * X ^ n).natDegree ≤ n := natDegree_C_mul_X_pow_le _ _
  refine ⟨C c * X ^ n, hdeg, fun z ↦ ?_, ?_⟩
  · rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, mul_pow, hnc]
    ring
  · rw [fockSq_eval hdeg, Finset.sum_eq_single n]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, hnc, ← ENNReal.ofReal_one]
      congr 1
      field_simp
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right hk, norm_zero]
      ring
    · exact fun h ↦ (h (Finset.self_mem_range_succ n)).elim

/-- Counting with the test polynomial `eₙ`: if every point of `S ⊆ Λ` contributes at least `c`,
then `S` has at most `B / c` points. -/
private lemma encard_le_of_monomial {B c : ℝ} {n : ℕ} {Λ S : Set ℂ} (h : UpperMZ B n Λ)
    (hS : S ⊆ Λ) (hc : 0 < c)
    (hle : ∀ a ∈ S,
      c ≤ (Real.pi * ‖a‖ ^ 2) ^ n / n.factorial / ‖fockKernelN n a a‖) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal (B / c) := by
  obtain ⟨p, hp, hval, hsq⟩ := exists_polynomial_monomialFock n
  refine le_ofReal_div_of_mul_le hc ?_
  have h1 := mul_encard_le_sampleSum (K := fockKernelN n) (Λ := S) (f := fun z ↦ p.eval z)
    (c := ENNReal.ofReal c) fun a ha ↦
      ofReal_le_enorm_sq_div (norm_fockKernelN_self_pos n a) (by rw [hval]; exact hle a ha)
  have h2 := h p hp
  rw [hsq, mul_one] at h2
  exact h1.trans ((sampleSum_mono hS).trans h2)

/-- **(14)**, with `(1 - ε) n ≤ π|z|²`: `(1 - ε)ⁿ kₙ(z, z) ≤ (n + 1) (π|z|²)ⁿ / n!`. -/
theorem pow_mul_norm_fockKernelN_self_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ}
    (hz : n * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2) :
    (1 - ε) ^ n * ‖fockKernelN n z z‖ ≤ (n + 1) * ((Real.pi * ‖z‖ ^ 2) ^ n / n.factorial) := by
  set x := Real.pi * ‖z‖ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  set y := x / (1 - ε) with hy
  have hny : (n : ℝ) ≤ y := (le_div_iff₀ h1ε).2 hz
  have : 0 ≤ y := (Nat.cast_nonneg n).trans hny
  have hxy : x ≤ y := (le_div_iff₀ h1ε).2 (mul_le_of_le_one_right hx0 (by linarith))
  have hterm : ∀ k ∈ Finset.range (n + 1), x ^ k / k.factorial ≤ y ^ n / n.factorial := by
    intro k hk
    have hkn : k ≤ n := Finset.mem_range_succ_iff.1 hk
    have hfac : n.factorial ≤ k.factorial * n ^ (n - k) := by
      have h := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
      rw [Nat.sub_sub_self hkn] at h
      exact h.ge.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    have hfac' : (n.factorial : ℝ) ≤ k.factorial * y ^ (n - k) :=
      calc (n.factorial : ℝ) ≤ k.factorial * (n : ℝ) ^ (n - k) := by exact_mod_cast hfac
        _ ≤ k.factorial * y ^ (n - k) := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc x ^ k * n.factorial ≤ y ^ k * (k.factorial * y ^ (n - k)) := by gcongr
      _ = y ^ n * k.factorial := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hkn, mul_comm]
  have hsum : ‖fockKernelN n z z‖ ≤ (n + 1) * (y ^ n / n.factorial) := by
    refine (norm_fockKernelN_self_le_sum n z).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    simp
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have : (1 - ε) * y = x := by rw [hy]; field_simp
  rw [← this, mul_pow]
  ring

/-- **Lemma 5.1 (i).** The number of points outside the disc `B_{σₙ}`, `πσₙ² = n (1 - ε)`. -/
theorem lemma5_1_i {B : ℝ} {n : ℕ} {Λ : Set ℂ} (h : UpperMZ B n Λ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) :
    ((Λ ∩ {z | n * (1 - ε) ≤ Real.pi * ‖z‖ ^ 2}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (B * (n + 1) / (1 - ε) ^ n) := by
  have : 0 < 1 - ε := sub_pos.2 hε1
  have hc : 0 < (1 - ε) ^ n / (n + 1) := by positivity
  rw [← div_div_eq_mul_div]
  refine encard_le_of_monomial h inter_subset_left hc fun a ha ↦ ?_
  have h14 := pow_mul_norm_fockKernelN_self_le hε hε1 (n := n) (z := a) ha.2
  rw [div_le_div_iff₀ (by positivity) (norm_fockKernelN_self_pos n a)]
  exact h14.trans_eq (mul_comm _ _)

/-- The lower bound `|kₙ(λ, z)|² / kₙ(λ, λ) ≥ kₙ(z, z) e^{-πρ²} / 4` for `|λ - z| ≤ ρ`, if the
normalized incomplete gamma functions are close to `1`. -/
private lemma le_norm_sq_fockKernelN_div {n : ℕ} {ρ : ℝ} {z a : ℂ} (ha : ‖a - z‖ ≤ ρ)
    (hQ : 3 / 4 ≤ incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial)
    (h31 : ‖incGammaC n (Real.pi * z * conj a) / n.factorial -
      incGammaC n (Real.pi * ‖z‖ ^ 2 : ℝ) / n.factorial‖ ≤ 1 / 4) :
    Real.exp (-(Real.pi * ρ ^ 2)) / 4 * ‖fockKernelN n z z‖ ≤
      ‖fockKernelN n a z‖ ^ 2 / ‖fockKernelN n a a‖ := by
  have hπ := Real.pi_pos
  have hsymm : ‖fockKernelN n a z‖ = ‖fockKernelN n z a‖ := by
    have : conj (fockKernelN n z a) = fockKernelN n a z := by
      simp only [fockKernelN, map_sum, map_div₀, map_pow, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, map_natCast]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← this, Complex.norm_conj]
  set q := ‖incGammaC n (Real.pi * z * conj a) / n.factorial‖ with hq
  have hq2 : 1 / 2 ≤ q := by
    rw [incGammaC_ofReal] at h31
    have hQn : ‖(incGamma n (Real.pi * ‖z‖ ^ 2) : ℂ) / n.factorial‖ =
        incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial := by
      rw [norm_div, RCLike.norm_natCast,
        Complex.norm_of_nonneg (incGamma_pos n (by positivity)).le]
    have := norm_sub_norm_le ((incGamma n (Real.pi * ‖z‖ ^ 2) : ℂ) / n.factorial)
      (incGammaC n (Real.pi * z * conj a) / n.factorial)
    rw [norm_sub_rev, hQn, ← hq] at this
    linarith
  have hka : ‖fockKernelN n z a‖ = Real.exp (Real.pi * (z * conj a).re) * q := by
    rw [lemma2_1, norm_mul, Complex.norm_exp, mul_assoc (Real.pi : ℂ) z, Complex.re_ofReal_mul,
      ← mul_assoc (Real.pi : ℂ) z]
  have haa : ‖fockKernelN n a a‖ ≤ Real.exp (Real.pi * ‖a‖ ^ 2) := by
    refine (norm_fockKernelN_self_le n a).trans_eq ?_
    rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hzz : ‖fockKernelN n z z‖ ≤ Real.exp (Real.pi * ‖z‖ ^ 2) := by
    refine (norm_fockKernelN_self_le n z).trans_eq ?_
    rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hdist : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z * conj a).re := by
    simp only [Complex.sq_norm]
    exact Complex.normSq_sub z a
  have hρa : ‖z - a‖ ^ 2 ≤ ρ ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [le_div_iff₀ (norm_fockKernelN_self_pos n a), hsymm, hka]
  have hexp : Real.exp (-(Real.pi * ρ ^ 2)) *
      (Real.exp (Real.pi * ‖z‖ ^ 2) * Real.exp (Real.pi * ‖a‖ ^ 2)) ≤
        Real.exp (Real.pi * (z * conj a).re) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hρa hπ.le
    rw [hdist] at this
    linarith
  calc Real.exp (-(Real.pi * ρ ^ 2)) / 4 * ‖fockKernelN n z z‖ * ‖fockKernelN n a a‖
      ≤ Real.exp (-(Real.pi * ρ ^ 2)) / 4 * Real.exp (Real.pi * ‖z‖ ^ 2) *
          Real.exp (Real.pi * ‖a‖ ^ 2) := by gcongr
    _ = Real.exp (-(Real.pi * ρ ^ 2)) *
          (Real.exp (Real.pi * ‖z‖ ^ 2) * Real.exp (Real.pi * ‖a‖ ^ 2)) * (1 / 2) ^ 2 := by
        ring
    _ ≤ Real.exp (Real.pi * (z * conj a).re) ^ 2 * q ^ 2 := by gcongr
    _ = (Real.exp (Real.pi * (z * conj a).re) * q) ^ 2 := by ring

/-- **Lemma 5.1 (ii).** The number of points in the discs of radius `ρ` with centre in `B_{σₙ}`,
`πσₙ² = n (1 - ε)`. The disc need not be contained in `B_{σₙ}`. -/
theorem lemma5_1_ii {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B : ℝ) (Λ : Set ℂ), UpperMZ B n Λ → ∀ z ∈ fockDisc (n * (1 - ε)),
      ((Λ ∩ closedBall z ρ).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * B * Real.exp (Real.pi * ρ ^ 2)) := by
  obtain ⟨n₁, h31⟩ := lemma3_1 (ε := ε / 2) (τ := ρ) (half_pos hε)
  have hexp : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, Real.exp (-(c * n)) ≤ 1 / 4 := fun c hc ↦
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).eventually_le_const (by norm_num)
  obtain ⟨n₂, h2⟩ := eventually_atTop.1
    ((hexp (ε ^ 2 / 2) (by positivity)).and (hexp (ε ^ 2 / 16) (by positivity)))
  refine ⟨max (max n₁ n₂) 1, fun n hn B Λ hup z hz ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  obtain ⟨hQ1, hQ2⟩ := h2 n hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn3
  have hx0 : 0 ≤ Real.pi * ‖z‖ ^ 2 := by positivity
  have hx : Real.pi * ‖z‖ ^ 2 ≤ n * (1 - ε) := hz
  have hxn : Real.pi * ‖z‖ ^ 2 ≤ n := by nlinarith
  have hQ : 3 / 4 ≤ incGamma n (Real.pi * ‖z‖ ^ 2) / n.factorial := by
    have h := one_sub_incGamma_le hx0 hxn
    have : Real.exp (-((n - Real.pi * ‖z‖ ^ 2) ^ 2 / (2 * n))) ≤ 1 / 4 := by
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hQ1
      rw [le_div_iff₀ (by positivity)]
      have h3 : (ε * n) ^ 2 ≤ (n - Real.pi * ‖z‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    linarith
  obtain ⟨p, hp, hval, hsq⟩ := exists_polynomial_fockKernelN n z
  set c := Real.exp (-(Real.pi * ρ ^ 2)) / 4 with hc
  set k := ‖fockKernelN n z z‖ with hk
  have hk0 : 0 < k := norm_fockKernelN_self_pos n z
  have hc0 : 0 < c := by positivity
  have hterm : ∀ a ∈ Λ ∩ closedBall z ρ,
      ENNReal.ofReal (c * k) ≤ ‖p.eval a‖ₑ ^ 2 / ‖fockKernelN n a a‖ₑ := fun a ha ↦ by
    have haz : ‖a - z‖ ≤ ρ := mem_closedBall_iff_norm.1 ha.2
    refine ofReal_le_enorm_sq_div (norm_fockKernelN_self_pos n a) ?_
    rw [hval]
    refine le_norm_sq_fockKernelN_div haz hQ ?_
    refine (h31 n hn1 z a (by nlinarith) (by rwa [norm_sub_rev])).trans ?_
    refine le_trans (le_of_eq ?_) hQ2
    congr 1
    ring
  have h1 := mul_encard_le_sampleSum (K := fockKernelN n) (Λ := Λ ∩ closedBall z ρ)
    (f := fun w ↦ p.eval w) hterm
  have h3 := hup p hp
  rw [hsq, ← ofReal_norm, ← hk, ← ENNReal.ofReal_mul' hk0.le] at h3
  have h4 := le_ofReal_div_of_mul_le (mul_pos hc0 hk0)
    (h1.trans ((sampleSum_mono inter_subset_left).trans h3))
  refine h4.trans_eq (congrArg _ ?_)
  rw [mul_div_mul_right _ _ hk0.ne', hc, Real.exp_neg]
  field_simp

/-- **Lemma 5.1**, last part: `Λₙ ∩ B_{σₙ}` is a union of at most `L` separated sets with separation
`δ`, where `L` and `δ` do not depend on `n`. -/
theorem lemma5_1_union {ε : ℝ} (hε : 0 < ε) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ Λ : Set ℂ, UpperMZ B n Λ → ∃ P : Fin L → Set ℂ,
      (∀ i, IsSeparatedBy δ (P i)) ∧ ⋃ i, P i = Λ ∩ fockDisc (n * (1 - ε)) := by
  obtain ⟨n₀, h⟩ := lemma5_1_ii hε δ
  refine ⟨⌈4 * B * Real.exp (Real.pi * δ ^ 2)⌉₊, n₀, fun n hn Λ hup ↦ ?_⟩
  refine exists_partition_of_encard_le hδ fun w hw ↦ ?_
  exact (encard_le_encard (inter_subset_inter inter_subset_left ball_subset_closedBall)).trans
    (encard_le_natCeil_of_le_ofReal (h n hn B Λ hup w hw.2))

/-- `rₙ(x) = (xⁿ / n!) / ∑_{k ≤ n} xᵏ / k!` increases: if `x₀ ≤ x`, then
`x₀ⁿ e^{-x₀} / n! ≤ (xⁿ / n!) / kₙ(z, z)`, `x = π|z|²`. -/
private lemma pow_mul_exp_div_le {n : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {z : ℂ}
    (hz : x₀ ≤ Real.pi * ‖z‖ ^ 2) :
    x₀ ^ n * Real.exp (-x₀) / n.factorial ≤
      (Real.pi * ‖z‖ ^ 2) ^ n / n.factorial / ‖fockKernelN n z z‖ := by
  set x := Real.pi * ‖z‖ ^ 2 with hx
  have : 0 ≤ x := by positivity
  have hsum : x₀ ^ n * ‖fockKernelN n z z‖ ≤ x ^ n * Real.exp x₀ := by
    refine (mul_le_mul_of_nonneg_left (norm_fockKernelN_self_le_sum n z) (by positivity)).trans ?_
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx₀ (n + 1)) (by positivity))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.1 hk
    rw [← mul_div_assoc, ← mul_div_assoc, ← hx]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc x₀ ^ n * x ^ k = x₀ ^ k * (x₀ ^ (n - k) * x ^ k) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
      _ ≤ x₀ ^ k * (x ^ (n - k) * x ^ k) := by gcongr
      _ = x ^ n * x₀ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn, mul_comm]
  rw [Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (norm_fockKernelN_self_pos n z)]
  have h1 : x₀ ^ n / Real.exp x₀ * ‖fockKernelN n z z‖ ≤ x ^ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    exact hsum
  exact h1.trans_eq (by field_simp)

/-- The value `x₀ⁿ e^{-x₀} / n!` at `x₀ = n - √n τ` is at least `e^{-τ²/2} / (2 e √n)`. -/
private lemma exp_div_le_pow_mul_exp {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : 2 * τ ≤ √n) (h2 : 2 * τ ^ 3 ≤ Real.log 2 * √n) :
    Real.exp (-(τ ^ 2 / 2)) / (2 * Real.exp 1 * √n) ≤
      (n - √n * τ) ^ n * Real.exp (-(n - √n * τ)) / n.factorial := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √n := Real.sqrt_pos.2 hnpos
  have hs2 : √n ^ 2 = n := Real.sq_sqrt hnpos.le
  set u := τ / √n with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hs]
    linarith
  have hus : u * √n = τ := by rw [hu]; field_simp
  have hx₀ : (n : ℝ) - √n * τ = n * (1 - u) := by
    linear_combination (√n) * hus - u * hs2
  have hlog : -(u ^ 2 / 2) - 2 * u ^ 3 ≤ Real.log (1 - u) + u := by
    have h : |u + u ^ 2 / 2 + Real.log (1 - u)| ≤ u ^ 3 / (1 - u) := by
      have h := Real.abs_log_sub_add_sum_range_le (x := u)
        (by rw [abs_of_nonneg hu0]; linarith) 2
      simpa [Finset.sum_range_succ, abs_of_nonneg hu0, one_add_one_eq_two] using h
    have h3 : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hu0 3]
    have h4 := (abs_le.1 h).1
    linarith
  have hexp : Real.exp (-(τ ^ 2 / 2)) / 2 ≤ Real.exp (n * (Real.log (1 - u) + u)) := by
    rw [show Real.exp (-(τ ^ 2 / 2)) / 2 = Real.exp (-(τ ^ 2 / 2) - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log two_pos], Real.exp_le_exp]
    have h3 := mul_le_mul_of_nonneg_left hlog hnpos.le
    have h4 : (n : ℝ) * u ^ 2 = τ ^ 2 := by
      linear_combination (u * √n + τ) * hus - u ^ 2 * hs2
    have h5 : (n : ℝ) * u ^ 3 * √n = τ ^ 3 := by
      linear_combination (-(u ^ 3 * √n)) * hs2 +
        ((u * √n) ^ 2 + (u * √n) * τ + τ ^ 2) * hus
    have h6 : 2 * ((n : ℝ) * u ^ 3) ≤ Real.log 2 := by
      refine le_of_mul_le_mul_right ?_ hs
      linear_combination h2 + 2 * h5.le
    linear_combination h3 + (1 / 2 : ℝ) * h4.le + h6
  have hpow : (n * (1 - u)) ^ n * Real.exp (-(n * (1 - u))) =
      (n / Real.exp 1) ^ n * Real.exp (n * (Real.log (1 - u) + u)) := by
    have h1u : 0 < 1 - u := by linarith
    have he : Real.exp (-(n * (1 - u))) = (Real.exp 1)⁻¹ ^ n * Real.exp (n * u) := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
      ring_nf
    rw [mul_add, Real.exp_add, Real.exp_natCast_mul n (Real.log (1 - u)), Real.exp_log h1u, he,
      mul_pow, div_eq_mul_inv, mul_pow]
    ring
  rw [hx₀, hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hst := factorial_le_stirling hn
  calc Real.exp (-(τ ^ 2 / 2)) * n.factorial
      ≤ Real.exp (-(τ ^ 2 / 2)) * (Real.exp 1 * √n * (n / Real.exp 1) ^ n) := by gcongr
    _ = (n / Real.exp 1) ^ n * (Real.exp (-(τ ^ 2 / 2)) / 2) * (2 * Real.exp 1 * √n) := by ring
    _ ≤ (n / Real.exp 1) ^ n * Real.exp (n * (Real.log (1 - u) + u)) *
        (2 * Real.exp 1 * √n) := by gcongr

/-- The number of points in the transition region `n - √n τ ≤ π|z|² ≤ n + √n τ` is at most
`C B √n e^{τ²/2}`. The estimate holds for the points with `n - √n τ ≤ π|z|²`. -/
theorem encard_transition_le :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B : ℝ) (Λ : Set ℂ), UpperMZ B n Λ →
      ((Λ ∩ {z | n - √n * τ ≤ Real.pi * ‖z‖ ^ 2}).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * B * √n * Real.exp (τ ^ 2 / 2)) := by
  refine ⟨2 * Real.exp 1, by positivity, fun τ hτ ↦ ?_⟩
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    ((hsqrt.eventually_ge_atTop (2 * τ)).and
      ((hsqrt.const_mul_atTop hlog).eventually_ge_atTop (2 * τ ^ 3))))
  refine ⟨n₀, fun n hn B Λ hup ↦ ?_⟩
  obtain ⟨hn1, h1, h2⟩ := h0 n hn
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hx₀ : 0 ≤ (n : ℝ) - √n * τ := by
    have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  set c := Real.exp (-(τ ^ 2 / 2)) / (2 * Real.exp 1 * √n) with hc
  have hc0 : 0 < c := by positivity
  have h3 := encard_le_of_monomial (S := Λ ∩ {z | n - √n * τ ≤ Real.pi * ‖z‖ ^ 2}) hup
    inter_subset_left hc0 fun a ha ↦
      (exp_div_le_pow_mul_exp hn1 hτ h1 h2).trans (pow_mul_exp_div_le hx₀ ha.2)
  refine h3.trans_eq (congrArg _ ?_)
  rw [hc, Real.exp_neg]
  field_simp

end MZFock

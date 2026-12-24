/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# Sampling implies Marcinkiewicz–Zygmund inequalities (Section 4)

Theorem 4.1 (Theorem 1.1 (i)) of Gröchenig and Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities
for polynomials in Fock space*: if `Λ` is a sampling set, then for `τ` large the sets
`Λ ∩ B_{ρₙ}`, `πρₙ² = n + √n τ`, form a Marcinkiewicz–Zygmund family.

For the lower inequality the sum over the points outside the disc is small by (13) and Lemma 2.2,
and `kₙ(λ, λ) ≤ k(λ, λ)`. For the upper one `kₙ(λ, λ) ≥ (erfc(τ/√2)/4) k(λ, λ)` on the disc, by
Proposition 3.1 (ii). Also: a lower inequality of degree `n` needs at least `n + 1` points.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- A set with the sampling inequalities for the constants has `B > 0`. -/
private lemma pos_of_samplingBounds {Λ : Set ℂ} {A B : ℝ} (hA : 0 < A)
    (hΛ : SamplingBounds A B Λ) : 0 < B := by
  have h1 : fockSq (fun z ↦ (1 : ℂ[X]).eval z) = 1 := by
    rw [fockSq_eval (n := 0) (by simp)]
    simp
  obtain ⟨hl, hu⟩ := hΛ _ (memFock_eval 1)
  have h := hl.trans hu
  rw [h1, mul_one, mul_one] at h
  by_contra! hB
  rw [ENNReal.ofReal_of_nonpos hB, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact hA.not_ge h

/-- The radius estimate of the proof of Theorem 4.1: if `πR² = n + √n τ` and `‖z‖ > R - ρ`, then
`π‖z‖² > n + √n (τ - 3√π ρ)`. -/
private lemma lt_pi_mul_norm_sq_of_sub_lt {n : ℕ} {τ ρ : ℝ} (hτ : 0 ≤ τ) (hτn : τ ≤ √n)
    (hρ : 0 ≤ ρ) (hρn : Real.pi * ρ ^ 2 ≤ n) {z : ℂ}
    (hz : √((n + √n * τ) / Real.pi) - ρ < ‖z‖) :
    n + √n * (τ - 3 * √Real.pi * ρ) < Real.pi * ‖z‖ ^ 2 := by
  set x : ℝ := n + √n * τ with hx
  set R := √(x / Real.pi) with hR
  have hπ := Real.pi_pos
  have hnx : (n : ℝ) ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hnx
  have hR2 : Real.pi * R ^ 2 = x := by
    rw [hR, Real.sq_sqrt (by positivity)]
    field_simp
  have hρR : ρ ≤ R := by
    rw [hR, Real.le_sqrt hρ (by positivity), le_div_iff₀ hπ, mul_comm]
    exact hρn.trans hnx
  have hπR : Real.pi * R = √Real.pi * √x := by
    rw [hR, Real.sqrt_div hx0, mul_div_assoc', div_eq_iff (Real.sqrt_pos.2 hπ).ne']
    linear_combination (-√x) * Real.mul_self_sqrt hπ.le
  have hsx : √x ≤ 3 / 2 * √n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have h2 := mul_le_mul_of_nonneg_left hτn (Real.sqrt_nonneg n)
    rw [hx]
    nlinarith
  have hkey : n + √n * (τ - 3 * √Real.pi * ρ) ≤ Real.pi * (R - ρ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsx (mul_nonneg (Real.sqrt_nonneg Real.pi) hρ)
    have h2 : Real.pi * (R - ρ) ^ 2 =
        Real.pi * R ^ 2 - 2 * ρ * (Real.pi * R) + Real.pi * ρ ^ 2 := by ring
    rw [h2, hR2, hπR, hx]
    have h3 : 0 ≤ Real.pi * ρ ^ 2 := by positivity
    linarith
  refine hkey.trans_lt (mul_lt_mul_of_pos_left ?_ hπ)
  exact pow_lt_pow_left₀ hz (sub_nonneg.2 hρR) two_ne_zero

/-- The upper bound of Theorem 4.1 on the disc `π|z|² ≤ n + √n τ`. -/
private lemma upperMZ_inter_fockDisc {Λ : Set ℂ} {B τ : ℝ} {n : ℕ}
    (hB : ∀ f : ℂ → ℂ, MemFock f → sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f)
    (hx : (0 : ℝ) ≤ n + √n * τ)
    (hn : erfc (τ / √2) / 4 ≤ incGamma n (n + √n * τ) / n.factorial) :
    UpperMZ (4 / erfc (τ / √2) * B) n (Λ ∩ fockDisc (n + √n * τ)) := by
  intro p _
  have he := erfc_pos (τ / √2)
  have h := sampleSum_le_mul_of_kernel_le (K := fockKernel) (K' := fockKernelN n)
    (Λ := Λ ∩ fockDisc (n + √n * τ)) (f := fun z ↦ p.eval z) (c := erfc (τ / √2) / 4)
    (by positivity) fun a ha ↦ by
      have ha' : Real.pi * ‖a‖ ^ 2 ≤ n + √n * τ := ha.2
      have h0 : (0 : ℝ) ≤ Real.pi * ‖a‖ ^ 2 := by positivity
      rw [fockKernel_self, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_fockKernelN_self,
        mul_comm]
      refine mul_le_mul_of_nonneg_left (hn.trans ?_) (Real.exp_pos _).le
      gcongr
      exact incGamma_antitoneOn n h0 hx ha'
  rw [inv_div] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / erfc (τ / √2)), mul_assoc]
  exact mul_le_mul_right
    ((sampleSum_mono inter_subset_left).trans (hB _ (memFock_eval p))) _

/-- The sum over the points outside the disc `π|z|² ≤ n + √n τ` is at most `ε ‖p‖²`, if `Λ` is a
union of `K` sets with separation `δ` and the mass of `p` outside a smaller disc is small. -/
private lemma sampleSum_sdiff_fockDisc_le {Λ : Set ℂ} {δ τ τ₁ ε : ℝ} {K n : ℕ}
    {P : Fin K → Set ℂ} (hδ : 0 < δ) (hP : ∀ i, IsSeparatedBy δ (P i)) (hU : ⋃ i, P i = Λ)
    (hτ1 : 0 ≤ τ₁) (hτ : τ₁ + 3 * √Real.pi * (δ / 2) ≤ τ) (hτn : τ ≤ √n)
    (hnρ : Real.pi * (δ / 2) ^ 2 ≤ n)
    (hQ : ∀ τ' ≥ τ₁, tailConst (δ / 2) * K *
      (incGamma n (n + √n * τ') / n.factorial) ≤ ε)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    sampleSum fockKernel (Λ \ fockDisc (n + √n * τ)) (fun z ↦ p.eval z) ≤
      ENNReal.ofReal ε * fockSq fun z ↦ p.eval z := by
  have hρ : 0 ≤ δ / 2 := (half_pos hδ).le
  have h3ρ : 0 ≤ 3 * √Real.pi * (δ / 2) := by positivity
  have hτ0 : 0 ≤ τ := by linarith
  have hx : (0 : ℝ) ≤ n + √n * τ := by positivity
  have hc : 0 ≤ tailConst (δ / 2) * K := by
    rw [tailConst]
    positivity
  have h13 := sampleSum_le_of_iUnion (Λ := Λ \ fockDisc (n + √n * τ))
    (memFock_eval p).differentiable hδ hP (sdiff_subset.trans hU.ge)
    (R := √((n + √n * τ) / Real.pi)) fun w hw ↦ by
      have hw' : ¬ w ∈ closedBall (0 : ℂ) √((n + √n * τ) / Real.pi) := by
        rw [← fockDisc_eq_closedBall hx]
        exact hw.2
      simpa using hw'
  obtain ⟨τ', hτ'⟩ : ∃ t, t = τ - 3 * √Real.pi * (δ / 2) := ⟨_, rfl⟩
  have hτ'1 : τ₁ ≤ τ' := by linarith
  have hτ'0 : 0 ≤ τ' := by linarith
  have hx' : (0 : ℝ) ≤ n + √n * τ' := by positivity
  have hsub : {z : ℂ | √((n + √n * τ) / Real.pi) - δ / 2 < ‖z‖} ⊆ (fockDisc (n + √n * τ'))ᶜ :=
    fun z hz ↦ not_le.2 (hτ' ▸ lt_pi_mul_norm_sq_of_sub_lt hτ0 hτn hρ hnρ hz)
  refine h13.trans ?_
  refine (mul_le_mul_right ((lintegral_mono_set hsub).trans (lemma2_2 hp hx')) _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hQ τ' hτ'1)) _

/-- **Theorem 4.1**, with the constants: if `Λ` is a sampling set with bounds `A`, `B`, the lower
bound for the sets `Λ ∩ B_{ρₙ}`, `πρₙ² = n + √n τ`, is as close to `A` as we want for `τ` large, and
the upper bound is `4 B / erfc(τ/√2)`. -/
theorem theorem4_1_bounds {Λ : Set ℂ} {A B : ℝ} (hA : 0 < A)
    (hΛ : SamplingBounds A B Λ) {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Λ ∩ fockDisc (n + √n * τ)).Finite ∧
        LowerMZ ((1 - η) * A) n (Λ ∩ fockDisc (n + √n * τ)) ∧
          UpperMZ (4 / erfc (τ / √2) * B) n (Λ ∩ fockDisc (n + √n * τ)) := by
  have hB := pos_of_samplingBounds hA hΛ
  have hrs : IsRelativelySeparated Λ :=
    exists_upper_iff_isRelativelySeparated.1 ⟨B, hB, fun f hf ↦ (hΛ f hf).2⟩
  obtain ⟨K, δ, P, hδ, hP, hU⟩ := id hrs
  set c := tailConst (δ / 2) * K with hcdef
  have hc : 0 ≤ c := by
    rw [hcdef, tailConst]
    positivity
  set ε := η * A / (c + 1) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨τ₁, hτ₁, n₁, h31⟩ := proposition3_1_i hε
  have h3ρ : 0 ≤ 3 * √Real.pi * (δ / 2) := by positivity
  refine ⟨τ₁ + 3 * √Real.pi * (δ / 2), by linarith, fun τ hτ ↦ ?_⟩
  have hτ0 : 0 ≤ τ := by linarith
  obtain ⟨n₂, h32⟩ := proposition3_1_ii τ
  refine ⟨max (max n₁ n₂) (max ⌈τ ^ 2⌉₊ ⌈Real.pi * (δ / 2) ^ 2⌉₊), fun n hn ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff, Nat.ceil_le] at hn
  obtain ⟨⟨hn1, hn2⟩, hnτ, hnρ⟩ := hn
  have hτn : τ ≤ √n := by
    rw [Real.le_sqrt hτ0 (Nat.cast_nonneg n)]
    exact hnτ
  have hx : (0 : ℝ) ≤ n + √n * τ := by positivity
  refine ⟨?_, fun p hp ↦ ?_, upperMZ_inter_fockDisc (fun f hf ↦ (hΛ f hf).2) hx (h32 n hn2)⟩
  · rw [fockDisc_eq_closedBall hx]
    exact hrs.finite_inter_closedBall _ _
  set f : ℂ → ℂ := fun z ↦ p.eval z
  set D := fockDisc (n + √n * τ)
  have hf : MemFock f := memFock_eval p
  have hout : sampleSum fockKernel (Λ \ D) f ≤ ENNReal.ofReal (η * A) * fockSq f := by
    refine sampleSum_sdiff_fockDisc_le hδ hP hU hτ₁.le hτ hτn hnρ (fun τ' hτ' ↦ ?_) hp
    refine (mul_le_mul_of_nonneg_left (h31 n hn1 τ' hτ').le hc).trans ?_
    rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : 0 ≤ η * A := by positivity
    nlinarith
  have hin : ENNReal.ofReal ((1 - η) * A) * fockSq f ≤ sampleSum fockKernel (Λ ∩ D) f := by
    rcases le_or_gt 1 η with h1 | h1
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hA.le), zero_mul]
      exact zero_le
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.fockSq_lt_top.ne
        (a := ENNReal.ofReal (η * A)))).1 ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (by linarith) hA.le) (by positivity),
      show (1 - η) * A + η * A = A by ring]
    refine (hΛ f hf).1.trans ?_
    conv_lhs => rw [← inter_union_sdiff Λ D]
    exact sampleSum_union_le.trans (add_le_add_right hout _)
  have h := sampleSum_le_mul_of_kernel_le (K := fockKernelN n) (K' := fockKernel)
    (Λ := Λ ∩ D) (f := f) one_pos fun a _ ↦ by
      rw [one_mul]
      exact norm_fockKernelN_self_le n a
  rw [inv_one, ENNReal.ofReal_one, one_mul] at h
  exact hin.trans h

/-- **Theorem 4.1** and **Theorem 1.1 (i)**: if `Λ` is a sampling set for the Fock space, then for
`τ` large enough the sets `Λ ∩ B_{ρₙ}`, `πρₙ² = n + √n τ`, form a Marcinkiewicz–Zygmund family. -/
theorem theorem4_1 {Λ : Set ℂ} (hΛ : IsSamplingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, IsMZFamily fun n ↦ Λ ∩ fockDisc (n + √n * τ) := by
  obtain ⟨A, B, hA, hB, hS⟩ := hΛ
  obtain ⟨τ₀, hτ₀, h⟩ := theorem4_1_bounds hA hS (η := 1 / 2) (by norm_num)
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := h τ hτ
  have he := erfc_pos (τ / √2)
  exact ⟨(1 - 1 / 2) * A, 4 / erfc (τ / √2) * B, mul_pos (by norm_num) hA, by positivity,
    n₀, hn₀⟩

/-- The lower Marcinkiewicz–Zygmund inequality for `𝒫ₙ` needs at least `n + 1` points. -/
theorem succ_le_encard_of_lowerMZ {A : ℝ} (hA : 0 < A) {n : ℕ} {Λ : Set ℂ} (h : LowerMZ A n Λ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ Λ.encard := by
  by_contra hlt
  have hle : Λ.encard ≤ n := by
    rw [not_le, Nat.cast_add, Nat.cast_one] at hlt
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).1 hlt
  have hfin : Λ.Finite := finite_of_encard_le_coe hle
  set s := hfin.toFinset with hs
  have hcard : s.card ≤ n := by
    rw [hfin.encard_eq_coe_toFinset_card] at hle
    exact_mod_cast hle
  set p : ℂ[X] := ∏ a ∈ s, (X - C a) with hp
  have hdeg : p.natDegree = s.card := natDegree_finsetProd_X_sub_C_eq_card s id
  have hmonic : p.Monic := monic_prod_X_sub_C id s
  have hzero : sampleSum (fockKernelN n) Λ (fun z ↦ p.eval z) = 0 := by
    refine tsum_eq_zero_iff.2 fun a ↦ ?_
    have : p.eval (a : ℂ) = 0 := by
      rw [hp, eval_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 a.property) (by simp)
    simp [this]
  have hpos : 0 < fockSq fun z ↦ p.eval z := by
    rw [fockSq_eval (hdeg.trans_le hcard), ENNReal.ofReal_pos]
    refine Finset.sum_pos' (fun k _ ↦ by positivity)
      ⟨s.card, Finset.mem_range_succ_iff.2 hcard, ?_⟩
    have h1 : p.coeff s.card = 1 := by
      rw [← hdeg]
      exact hmonic.coeff_natDegree
    rw [h1, norm_one]
    positivity
  have hfinal := h p (hdeg.trans_le hcard)
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hfinal
  rcases hfinal with h0 | h0
  · exact hA.not_ge h0
  · exact hpos.ne' h0

end MZFock

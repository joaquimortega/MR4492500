/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Distribution
public import MZFock.WeakLimits

/-!
# Marcinkiewicz–Zygmund inequalities imply sampling (Theorem 5.1)

Theorem 5.1 (Theorem 1.1 (ii)) of Gröchenig and Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities
for polynomials in Fock space*: every weak limit of a Marcinkiewicz–Zygmund family is a sampling
set.

The upper inequality follows from Lemma 5.1 (ii), which passes to the limit. For the lower one, fix
a polynomial and split the sum over `Λₙ` into the points in a large disc `|λ| ≤ R`, the points with
`|λ| > R` and `π|λ|² ≤ 3n/4`, where (13) makes the sum small, and the points near the boundary,
whose sum tends to `0`. In the limit only the first part remains, and the polynomials are dense.

## Implementation notes

The points of the weak limit are counted in open discs of radius `1`, since the bound for closed
discs does not pass to the limit. The error term of the points with `π|λ|² ≥ 3n/4` is bounded with
`√n ≤ n`. From (16) of the paper one gets the constant `A/4` for the lower bound of the sum, not
`A/2` (see E-09 in `NOTEBOOK.md`).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The error term `n! / (N! (3n/4)^{n-N}) * B (n + 1) / (3/4)ⁿ` of the points near the boundary
tends to `0`. -/
private lemma tendsto_boundary_error (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) / (N.factorial * (n * (1 - 1 / 4)) ^ (n - N)) *
      (B * (n + 1) / (1 - 1 / 4) ^ n)) atTop (𝓝 0) := by
  set r : ℝ := 16 / (9 * Real.exp 1) with hr
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hr1 : |r| < 1 := by
    rw [abs_of_nonneg (by positivity), hr, div_lt_one (by positivity)]
    linarith
  set c : ℝ := 2 * Real.exp 1 * B * (3 / 4) ^ N / N.factorial with hc
  have hlim : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) ^ (N + 2) * r ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (N + 2) hr1).const_mul c
  have h34 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by rw [h34]; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  obtain ⟨hNn, hn1⟩ := max_le_iff.1 hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  rw [h34]
  have hst : (n.factorial : ℝ) ≤ Real.exp 1 * n * (n / Real.exp 1) ^ n := by
    refine (factorial_le_stirling hn1).trans ?_
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
  have hpow : ((n : ℝ) * (3 / 4)) ^ (n - N) = (n * (3 / 4)) ^ n / (n * (3 / 4)) ^ N :=
    pow_sub₀ _ (by positivity) hNn
  have hkey : (n / Real.exp 1) ^ n / ((n * (3 / 4)) ^ n * (3 / 4) ^ n) = r ^ n := by
    rw [← mul_pow, ← div_pow, hr]
    congr 1
    field_simp
    ring
  calc (n.factorial : ℝ) / (N.factorial * (n * (3 / 4)) ^ (n - N)) *
        (B * (n + 1) / (3 / 4) ^ n)
      ≤ Real.exp 1 * n * (n / Real.exp 1) ^ n / (N.factorial * (n * (3 / 4)) ^ (n - N)) *
          (B * (2 * n) / (3 / 4) ^ n) := by
        gcongr
        linarith
    _ = c * ((n : ℝ) ^ (N + 2) *
          ((n / Real.exp 1) ^ n / ((n * (3 / 4)) ^ n * (3 / 4) ^ n))) := by
        rw [hpow, hc, mul_pow (n : ℝ) (3 / 4) N, pow_add]
        field_simp
    _ = c * ((n : ℝ) ^ (N + 2) * r ^ n) := by rw [hkey]

/-- For `π|a|² ≥ 3n/4` the kernel of degree `N ≤ n` is small compared with the one of degree `n`. -/
private lemma norm_fockKernelN_self_le_mul {N n : ℕ} (hNn : N ≤ n) (hn : 1 ≤ n) {a : ℂ}
    (ha : n * (1 - 1 / 4) ≤ Real.pi * ‖a‖ ^ 2) :
    ‖fockKernelN N a a‖ ≤
      n.factorial / (N.factorial * (n * (1 - 1 / 4)) ^ (n - N)) * ‖fockKernelN n a a‖ := by
  set x := Real.pi * ‖a‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hy : (0 : ℝ) < n * (1 - 1 / 4) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h : (n * (1 - 1 / 4)) ^ (n - N) * incGamma N x ≤ incGamma n x :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le ha _) (incGamma_pos N hx0).le).trans
      (pow_mul_incGamma_le hNn hx0)
  rw [norm_fockKernelN_self, norm_fockKernelN_self, ← hx]
  have h2 : n.factorial / (N.factorial * (n * (1 - 1 / 4)) ^ (n - N)) *
      (Real.exp x * (incGamma n x / n.factorial)) =
        Real.exp x * (incGamma n x / (n * (1 - 1 / 4)) ^ (n - N) / N.factorial) := by
    field_simp
  rw [h2]
  gcongr
  rwa [le_div_iff₀ (pow_pos hy _), mul_comm]

/-- The sum over the points with `π|a|² ≥ 3n/4`, the term `Cₙ` of the proof. -/
private lemma sampleSum_boundary_le {B : ℝ} {n : ℕ} {Λ : Set ℂ} (hup : UpperMZ B n Λ)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (hn : 1 ≤ n) :
    sampleSum (fockKernelN n) (Λ ∩ {z | n * (1 - 1 / 4) ≤ Real.pi * ‖z‖ ^ 2})
        (fun z ↦ p.eval z) ≤
      fockSq (fun z ↦ p.eval z) * ENNReal.ofReal (n.factorial /
        (p.natDegree.factorial * (n * (1 - 1 / 4)) ^ (n - p.natDegree)) *
          (B * (n + 1) / (1 - 1 / 4) ^ n)) := by
  set S := Λ ∩ {z : ℂ | n * (1 - 1 / 4) ≤ Real.pi * ‖z‖ ^ 2}
  set t : ℝ := n.factorial /
    (p.natDegree.factorial * (n * (1 - 1 / 4)) ^ (n - p.natDegree))
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ n * (1 - 1 / 4) := mul_nonneg (Nat.cast_nonneg n) (by norm_num)
    positivity
  set P := fockSq fun z ↦ p.eval z
  have hterm : ∀ a ∈ S, ‖p.eval a‖ₑ ^ 2 / ‖fockKernelN n a a‖ₑ ≤ P * ENNReal.ofReal t := by
    intro a ha
    refine ENNReal.div_le_of_le_mul ((enorm_eval_sq_le le_rfl a).trans ?_)
    rw [mul_assoc, ← ofReal_norm, ← ofReal_norm (fockKernelN n a a), ← ENNReal.ofReal_mul ht0]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (norm_fockKernelN_self_le_mul hp hn ha.2)) _
  have hcard := lemma5_1_i hup (ε := 1 / 4) (by norm_num) (by norm_num)
  refine (tsum_le_tsum fun a : S ↦ hterm a a.property).trans ?_
  rw [ENNReal.tsum_set_const, ENNReal.ofReal_mul ht0]
  exact (mul_le_mul_left hcard _).trans_eq (by ring)

/-- A radius `R ≥ 1` such that the mass of `p` outside the disc of radius `R - 1/2` is small. -/
private lemma exists_radius_mass_le (p : ℂ[X]) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ENNReal.ofReal c *
      ∫⁻ z in {z | R - 1 / 2 < ‖z‖},
        ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal ε * fockSq fun z ↦ p.eval z := by
  have hx : Tendsto (fun R : ℝ ↦ Real.pi * (R - 1 / 2) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ (-(1 / 2)) tendsto_id)).const_mul_atTop Real.pi_pos
  have hQ : Tendsto (fun R : ℝ ↦ c * (incGamma p.natDegree (Real.pi * (R - 1 / 2) ^ 2) /
      p.natDegree.factorial)) atTop (𝓝 0) := by
    simpa using (((tendsto_incGamma_atTop p.natDegree).comp hx).div_const _).const_mul c
  obtain ⟨R, hR, hR1⟩ := ((hQ.eventually_le_const hε).and (eventually_ge_atTop 1)).exists
  refine ⟨R, hR1, ?_⟩
  have hx0 : 0 ≤ Real.pi * (R - 1 / 2) ^ 2 := by positivity
  have hsub : {z : ℂ | R - 1 / 2 < ‖z‖} ⊆ (fockDisc (Real.pi * (R - 1 / 2) ^ 2))ᶜ :=
    fun z hz ↦ not_le.2 <| mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hz (by linarith) two_ne_zero) Real.pi_pos
  refine (mul_le_mul_right ((lintegral_mono_set hsub).trans (lemma2_2 le_rfl hx0)) _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
  gcongr

/-- `φ(j) (1 - 1/4)` tends to infinity along a subsequence. -/
private lemma tendsto_natCast_comp_mul_atTop {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun j ↦ (φ j : ℝ) * (1 - 1 / 4)) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const (by norm_num)

/-- The estimate of the proof of Theorem 5.1 for one degree `n`: only the sum over the points in the
disc of radius `R` and an error term remain. -/
private lemma le_sampleSum_disc_add {Λ : Set ℂ} {A B R : ℝ} {n N : ℕ} (hA : 0 < A) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hn : 1 ≤ n) (hlow : LowerMZ A n Λ) (hup : UpperMZ B n Λ)
    {P : Fin N → Set ℂ} (hP : ∀ i, IsSeparatedBy 1 (P i))
    (hU : ⋃ i, P i = Λ ∩ fockDisc (n * (1 - 1 / 4))) (hR : Real.pi * R ^ 2 ≤ n * (1 - 1 / 4))
    (hfar : ENNReal.ofReal (2 * (tailConst (1 / 2) * N)) *
      ∫⁻ z in {z | R - 1 / 2 < ‖z‖},
        ‖p.eval z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal (A / 2) * fockSq fun z ↦ p.eval z) :
    ENNReal.ofReal (A / 2) * fockSq (fun z ↦ p.eval z) ≤
      2 * sampleSum fockKernel (Λ ∩ closedBall 0 R) (fun z ↦ p.eval z) +
        fockSq (fun z ↦ p.eval z) * ENNReal.ofReal (n.factorial /
          (p.natDegree.factorial * (n * (1 - 1 / 4)) ^ (n - p.natDegree)) *
            (B * (n + 1) / (1 - 1 / 4) ^ n)) := by
  set f : ℂ → ℂ := fun z ↦ p.eval z
  set I := Λ ∩ closedBall 0 R
  set II := Λ ∩ fockDisc (n * (1 - 1 / 4)) ∩ {z | R < ‖z‖}
  set III := Λ ∩ {z : ℂ | n * (1 - 1 / 4) ≤ Real.pi * ‖z‖ ^ 2}
  have hcover : Λ ⊆ I ∪ II ∪ III := by
    intro a ha
    rcases le_or_gt ‖a‖ R with h1 | h1
    · exact Or.inl (Or.inl ⟨ha, mem_closedBall_zero_iff.2 h1⟩)
    rcases le_total (Real.pi * ‖a‖ ^ 2) (n * (1 - 1 / 4)) with h2 | h2
    · exact Or.inl (Or.inr ⟨⟨ha, h2⟩, h1⟩)
    · exact Or.inr ⟨ha, h2⟩
  have hcomp : ∀ S : Set ℂ, (∀ a ∈ S, Real.pi * ‖a‖ ^ 2 ≤ n) →
      sampleSum (fockKernelN n) S f ≤ 2 * sampleSum fockKernel S f := fun S hS ↦ by
    have h := sampleSum_le_mul_of_kernel_le (K := fockKernel) (K' := fockKernelN n)
      (Λ := S) (f := f) (c := 1 / 2) (by norm_num) fun a ha ↦
        half_mul_norm_fockKernel_self_le (hS a ha)
    rwa [one_div, inv_inv, ENNReal.ofReal_ofNat] at h
  have h34 : (n : ℝ) * (1 - 1 / 4) ≤ n := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hI : sampleSum (fockKernelN n) I f ≤ 2 * sampleSum fockKernel I f := by
    refine hcomp I fun a ha ↦ le_trans ?_ (hR.trans h34)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a)
      (mem_closedBall_zero_iff.1 ha.2) 2) Real.pi_pos.le
  have hII : sampleSum (fockKernelN n) II f ≤ ENNReal.ofReal (A / 2) * fockSq f := by
    refine (hcomp II fun a ha ↦ le_trans ha.1.2 h34).trans ?_
    have h13 := sampleSum_le_of_iUnion (Λ := II) (memFock_eval p).differentiable one_pos hP
      (hU ▸ inter_subset_left) (R := R) fun w hw ↦ hw.2
    refine (mul_le_mul_right h13 _).trans (le_trans (le_of_eq ?_) hfar)
    rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hIII := sampleSum_boundary_le hup hp hn
  have htot := (hlow p hp).trans <| (sampleSum_mono hcover).trans <| sampleSum_union_le.trans <|
    add_le_add (sampleSum_union_le.trans (add_le_add hI hII)) hIII
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memFock_eval p).fockSq_lt_top.ne
      (a := ENNReal.ofReal (A / 2)))).1 ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    add_right_comm]
  exact htot

/-- The inequality (16) for one polynomial: a weak limit of the families satisfies the lower
sampling inequality for the polynomials, with a constant that does not depend on the polynomial. -/
private lemma fockSq_le_sampleSum_eval {Λ : ℕ → Set ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {n₀ : ℕ} (hmz : ∀ n ≥ n₀, LowerMZ A n (Λ n) ∧ UpperMZ B n (Λ n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ} (hw : WeaklyConverges (Λ ∘ φ) L)
    (hLfin : ∀ r, (L ∩ closedBall 0 r).Finite) {C : ℕ}
    (hC : ∀ b : ℂ, ∀ᶠ j in atTop, (Λ (φ j) ∩ ball b 1).encard ≤ C) (p : ℂ[X]) :
    ENNReal.ofReal (A / 2) * fockSq (fun z ↦ p.eval z) ≤
      2 * (C * sampleSum fockKernel L (fun z ↦ p.eval z)) := by
  set f : ℂ → ℂ := fun z ↦ p.eval z
  obtain ⟨N, n₂, hunion⟩ := lemma5_1_union (ε := 1 / 4) (by norm_num) B one_pos
  have hc : 0 ≤ 2 * (tailConst (1 / 2) * N) :=
    mul_nonneg zero_le_two (mul_nonneg (tailConst_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨R, -, hfar⟩ := exists_radius_mass_le p hc (half_pos hA)
  set e : ℕ → ℝ≥0∞ := fun n ↦ fockSq f * ENNReal.ofReal (n.factorial /
    (p.natDegree.factorial * (n * (1 - 1 / 4)) ^ (n - p.natDegree)) *
      (B * (n + 1) / (1 - 1 / 4) ^ n))
  have he0 : Tendsto (fun j ↦ e (φ j)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (tendsto_boundary_error p.natDegree hB))
      (Or.inr (memFock_eval p).fockSq_lt_top.ne)
    rw [ENNReal.ofReal_zero, mul_zero] at h
    exact h.comp hφ.tendsto_atTop
  have hup : limsup (fun j ↦ sampleSum fockKernel (Λ (φ j) ∩ closedBall 0 R) f) atTop ≤
      C * sampleSum fockKernel (L ∩ closedBall 0 R) f :=
    hw.limsup_le hLfin (isCompact_closedBall 0 R) (K := C) (fun b _ ↦ ⟨1, one_pos, hC b⟩)
      (continuous_enorm_sq_div_fockKernel (memFock_eval p).differentiable.continuous).continuousOn
  have hev : ∀ᶠ j in atTop, ENNReal.ofReal (A / 2) * fockSq f ≤
      2 * sampleSum fockKernel (Λ (φ j) ∩ closedBall 0 R) f + e (φ j) := by
    filter_upwards [(tendsto_natCast_comp_mul_atTop hφ).eventually_ge_atTop (Real.pi * R ^ 2),
      hφ.tendsto_atTop.eventually_ge_atTop (max (max p.natDegree n₀) (max n₂ 1))] with j hj hjn
    simp only [max_le_iff] at hjn
    obtain ⟨⟨hpn, hn0⟩, hn2, hn1⟩ := hjn
    obtain ⟨hlow, hupj⟩ := hmz _ hn0
    obtain ⟨P, hP, hU⟩ := hunion _ hn2 _ hupj
    exact le_sampleSum_disc_add hA hpn hn1 hlow hupj hP hU hj hfar
  have hlim : ENNReal.ofReal (A / 2) * fockSq f ≤
      2 * limsup (fun j ↦ sampleSum fockKernel (Λ (φ j) ∩ closedBall 0 R) f) atTop := by
    refine (le_limsup_of_frequently_le hev.frequently).trans ?_
    refine (ENNReal.limsup_add_le _ _).trans_eq ?_
    rw [he0.limsup_eq, add_zero, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofNat_ne_top]
  exact hlim.trans <| mul_le_mul_right (hup.trans <|
    mul_le_mul_right (sampleSum_mono inter_subset_left) _) _

/-- The density argument: the lower sampling inequality for the polynomials extends to all of the
Fock space if the upper one is known. -/
private lemma fockSq_le_of_forall_eval {L : Set ℂ} {A₁ BL : ℝ} (hA₁ : 0 < A₁) (hBL0 : 0 < BL)
    (hBL : ∀ g : ℂ → ℂ, MemFock g →
      sampleSum fockKernel L g ≤ ENNReal.ofReal BL * fockSq g)
    (hpoly : ∀ p : ℂ[X], 2 * fockSq (fun z ↦ p.eval z) ≤
      ENNReal.ofReal A₁ * sampleSum fockKernel L (fun z ↦ p.eval z))
    {f : ℂ → ℂ} (hf : MemFock f) :
    fockSq f ≤ ENNReal.ofReal (2 * A₁) * sampleSum fockKernel L f := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hden : 0 < 2 * A₁ * BL + 2 := by positivity
  set η : ℝ := ε / (2 * A₁ * BL + 2) with hηdef
  have hη : 0 < η := div_pos (NNReal.coe_pos.2 hε) hden
  obtain ⟨p, hp⟩ := exists_polynomial_fockSq_sub_lt hf hη
  have hfp : MemFock fun z ↦ f z - p.eval z := hf.sub (memFock_eval p)
  have h1 : fockSq f ≤ 2 * fockSq (fun z ↦ p.eval z) + 2 * ENNReal.ofReal η := by
    have := fockSq_add_le (g := fun z ↦ f z - p.eval z) p.continuous
    simp only [add_sub_cancel] at this
    exact this.trans (add_le_add_right (mul_le_mul_right hp.le _) _)
  have h2 : sampleSum fockKernel L (fun z ↦ p.eval z) ≤
      2 * sampleSum fockKernel L f + 2 * (ENNReal.ofReal BL * ENNReal.ofReal η) := by
    have := sampleSum_add_le (K := fockKernel) (Λ := L) (f := f)
      (g := fun z ↦ p.eval z - f z)
    simp only [add_sub_cancel] at this
    have hrev : sampleSum fockKernel L (fun z ↦ p.eval z - f z) =
        sampleSum fockKernel L (fun z ↦ f z - p.eval z) :=
      tsum_congr fun a ↦ by rw [← ofReal_norm, norm_sub_rev, ofReal_norm]
    rw [hrev] at this
    exact this.trans (add_le_add_right (mul_le_mul_right
      ((hBL _ hfp).trans (mul_le_mul_right hp.le _)) _) _)
  have hε' : (ε : ℝ≥0∞) = ENNReal.ofReal (2 * A₁ * BL * η + 2 * η) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [hηdef]
    field_simp
  have h3 : ENNReal.ofReal (2 * A₁) = 2 * ENNReal.ofReal A₁ := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h4 : ENNReal.ofReal (2 * A₁ * BL * η + 2 * η) =
      ENNReal.ofReal A₁ * (2 * (ENNReal.ofReal BL * ENNReal.ofReal η)) +
        2 * ENNReal.ofReal η := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), h3, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
    ring
  refine h1.trans ?_
  rw [hε', h4, h3, ← add_assoc]
  refine add_le_add_left ((hpoly p).trans ((mul_le_mul_right h2 _).trans_eq ?_)) _
  ring

/-- **Theorem 5.1**: a weak limit of a Marcinkiewicz–Zygmund family, or of one of its subsequences,
is a sampling set for the Fock space. -/
theorem theorem5_1 {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ}
    (hL : WeaklyConverges (Λ ∘ φ) L) : IsSamplingFock L := by
  obtain ⟨A, B, hA, hB, n₀, hmz⟩ := hΛ
  obtain ⟨n₁, hcount⟩ := lemma5_1_ii (ε := 1 / 4) (by norm_num) 1
  set C : ℕ := ⌈4 * B * Real.exp (Real.pi * 1 ^ 2)⌉₊
  have hC0 : 0 < C := Nat.ceil_pos.2 (by positivity)
  have hC : ∀ b : ℂ, ∀ᶠ j in atTop, (Λ (φ j) ∩ ball b 1).encard ≤ C := by
    intro b
    filter_upwards [(tendsto_natCast_comp_mul_atTop hφ).eventually_ge_atTop (Real.pi * ‖b‖ ^ 2),
      hφ.tendsto_atTop.eventually_ge_atTop (max n₀ n₁)] with j hj hjn
    obtain ⟨hn0, hn1⟩ := max_le_iff.1 hjn
    exact (encard_le_encard (inter_subset_inter_right _ ball_subset_closedBall)).trans
      (encard_le_natCeil_of_le_ofReal (hcount _ hn1 B _ (hmz _ hn0).2.2 b hj))
  have hLC : ∀ w ∈ L, (L ∩ ball w 1).encard ≤ C := fun w _ ↦
    hL.encard_inter_ball_le (hC w).frequently
  obtain ⟨P, hP, hU⟩ := exists_partition_of_encard_le one_pos hLC
  have hrs : IsRelativelySeparated L := ⟨C, 1, P, one_pos, hP, hU⟩
  set BL : ℝ := tailConst (1 / 2) * C
  have hBL0 : 0 < BL := by
    rw [show BL = tailConst (1 / 2) * C from rfl, tailConst]
    positivity
  have hupper : ∀ g : ℂ → ℂ, MemFock g →
      sampleSum fockKernel L g ≤ ENNReal.ofReal BL * fockSq g := fun g hg ↦
    sampleSum_le_fockSq_of_iUnion hg.differentiable one_pos hP hU.ge
  set A₁ : ℝ := 8 * C / A with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  have hpoly : ∀ p : ℂ[X], 2 * fockSq (fun z ↦ p.eval z) ≤
      ENNReal.ofReal A₁ * sampleSum fockKernel L (fun z ↦ p.eval z) := by
    intro p
    have h := fockSq_le_sampleSum_eval hA hB.le (fun n hn ↦ (hmz n hn).2) hφ hL
      (fun r ↦ hrs.finite_inter_closedBall 0 r) hC p
    have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal (4 / A) * ENNReal.ofReal (A / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2]
      congr 1
      field_simp
      ring
    have h5 : ENNReal.ofReal A₁ = ENNReal.ofReal (4 / A) * (2 * C) := by
      rw [← ENNReal.ofReal_natCast C, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity), hA₁]
      congr 1
      field_simp
      ring
    rw [h4, h5, mul_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul_right h _
  refine ⟨(2 * A₁)⁻¹, BL, by positivity, hBL0, fun f hf ↦ ⟨?_, hupper f hf⟩⟩
  have h := fockSq_le_of_forall_eval hA₁0 hBL0 hupper hpoly hf
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **Theorem 1.1 (ii)**: every weak limit of a Marcinkiewicz–Zygmund family is a sampling set. -/
theorem theorem1_1_ii {Λ : ℕ → Set ℂ} (hΛ : IsMZFamily Λ) {L : Set ℂ} (hL : WeaklyConverges Λ L) :
    IsSamplingFock L :=
  theorem5_1 hΛ strictMono_id hL

end MZFock

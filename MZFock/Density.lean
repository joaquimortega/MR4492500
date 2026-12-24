/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.SamplingToMZ
public import MZFock.Interpolation
public import FockHypersurfaces.Interpolation
public import FockHypersurfaces.Sampling
public import FockHypersurfaces.Planar
public import MZFock.DensityTransfer
public import MZFock.Lattice

/-!
# Density conditions and families with nearly optimal cardinality (Corollaries 4.1 and 6.1)

The sufficient density conditions of Lyubarskii, Seip and Seip–Wallstén for sampling and
interpolation in the Fock space, and the corollaries for square lattices.

## Implementation notes

* The sampling and interpolation theorems are those of the hypersurfaces in `ℂ¹`, applied to the
  zero set of an entire function with simple zeros on the points (`MZFock.DensityTransfer`).
* In the densities the open discs of the hypothesis are compared with the closed discs of the
  Beurling densities by a small change of the radius.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The area of a closed disc. -/
private theorem volume_closedBall_eq (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr,
    mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

/-- The number of points of the square lattice in a closed disc. -/
private theorem encard_lattice_bounds {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (z : ℂ) :
    ((lattice a ∩ closedBall z r).encard : ℝ≥0∞) ≤
        ENNReal.ofReal ((a ^ 2)⁻¹ * (Real.pi * (r + 2 * a) ^ 2)) ∧
      (a ≤ r → ENNReal.ofReal ((a ^ 2)⁻¹ * (Real.pi * (r - a) ^ 2)) ≤
        ((lattice a ∩ closedBall z r).encard : ℝ≥0∞)) := by
  have hfin : (lattice a ∩ closedBall z r).Finite :=
    (isSeparated_lattice ha).finite_inter (isCompact_closedBall z r)
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, fun har ↦ ENNReal.ofReal_le_ofReal ?_⟩
  · rw [le_inv_mul_iff₀ (pow_pos ha 2)]
    have h1 := ncard_lattice_le ha (add_nonneg hr ha.le) z
    rw [show r + a + a = r + 2 * a by ring] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h1
    exact_mod_cast ncard_le_ncard
      (inter_subset_inter_right _ (closedBall_subset_ball (lt_add_of_pos_right r ha)))
      (finite_lattice_inter_ball ha z (r + a))
  · rw [inv_mul_le_iff₀ (pow_pos ha 2)]
    refine (le_ncard_lattice ha har z).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ ball_subset_closedBall) hfin

/-- Both Beurling densities of the square lattice `aℤ[i]` are `a⁻²`. -/
private theorem beurling_lattice {a : ℝ} (ha0 : 0 < a) :
    lowerBeurling (lattice a) = ENNReal.ofReal (a ^ 2)⁻¹ ∧
      upperBeurling (lattice a) = ENNReal.ofReal (a ^ 2)⁻¹ := by
  set d : ℝ := (a ^ 2)⁻¹
  set f : ℝ → ℂ → ℝ≥0∞ := fun r z ↦
    ((lattice a ∩ closedBall z r).encard : ℝ≥0∞) / volume (closedBall z r) with hf
  have hbounds : ∀ r, a ≤ r → ∀ z, ENNReal.ofReal (d * (1 - a / r) ^ 2) ≤ f r z ∧
      f r z ≤ ENNReal.ofReal (d * (1 + 2 * a / r) ^ 2) := by
    intro r har z
    have hr0 : 0 < r := ha0.trans_le har
    have hv : 0 < Real.pi * r ^ 2 := by positivity
    have hsc (s : ℝ) : ENNReal.ofReal (d * (1 + s / r) ^ 2) =
        ENNReal.ofReal (d * (Real.pi * (r + s) ^ 2)) / ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [← ENNReal.ofReal_div_of_pos hv]
      congr 1
      field_simp
    obtain ⟨h1, h2⟩ := encard_lattice_bounds ha0 hr0.le z
    rw [hf]
    dsimp only
    rw [volume_closedBall_eq z hr0.le, sub_eq_add_neg, ← neg_div, hsc, hsc, ← sub_eq_add_neg]
    exact ⟨ENNReal.div_le_div_right (h2 har) _, ENNReal.div_le_div_right h1 _⟩
  have hlim (s : ℝ) : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (d * (1 + s / r) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal d)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun r : ℝ ↦ s / r) atTop (𝓝 0) := tendsto_id.const_div_atTop s
    simpa using ((h1.const_add 1).pow 2).const_mul d
  have hlo : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (d * (1 - a / r) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal d)) := by
    simpa only [neg_div, ← sub_eq_add_neg] using hlim (-a)
  constructor
  · refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (hlim (2 * a))
      (f := fun r ↦ ⨅ z, f r z) ?_ ?_).liminf_eq
    · filter_upwards [eventually_ge_atTop a] with r hr
      exact le_iInf fun z ↦ (hbounds r hr z).1
    · filter_upwards [eventually_ge_atTop a] with r hr
      exact (iInf_le _ 0).trans (hbounds r hr 0).2
  · refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (hlim (2 * a))
      (f := fun r ↦ ⨆ z, f r z) ?_ ?_).limsup_eq
    · filter_upwards [eventually_ge_atTop a] with r hr
      exact (hbounds r hr 0).1.trans (le_iSup (f r) 0)
    · filter_upwards [eventually_ge_atTop a] with r hr
      exact iSup_le fun z ↦ (hbounds r hr z).2

/-- A separated set with at least `(1 + c) πr²` points in every disc of one radius `r` is a sampling
set. -/
theorem isSamplingFock_of_le_encard {Λ : Set ℂ} {δ r c : ℝ} (hδ : 0 < δ) (hΛ : IsSeparatedBy δ Λ)
    (hr : 0 < r) (hc : 0 < c)
    (h : ∀ z, ENNReal.ofReal ((1 + c) * (Real.pi * r ^ 2)) ≤ (Λ ∩ ball z r).encard) :
    IsSamplingFock Λ := by
  obtain ⟨T, hT, hflat, -, -, hmass, htr⟩ := exists_hypersurface hδ hΛ
  obtain ⟨K, hK⟩ := FH.exists_sampling_constant 1 (m := Real.pi / 2) (M := Real.pi / 2)
    (half_pos hδ) hr hc (p := 2) two_ne_zero
  have hdens : ∀ z : FH.Cn 1, ∃ v ≠ 0,
      ENNReal.ofReal (1 + c) * FH.leviMass gaussWeight z r v ≤
        FH.leviMass (fun x ↦ Real.log ‖T x‖) z r v := by
    intro z
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    have hfin : (Λ ∩ ball (z 0) r).Finite :=
      (FH.IsSeparated.finite_inter ⟨hδ, hΛ⟩ (isCompact_closedBall (z 0) r)).subset
        (inter_subset_inter_right _ ball_subset_closedBall)
    have hcount := h (z 0)
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hcount
    rw [hmass, leviMass_gaussWeight _ _ hr.le, ← ENNReal.ofReal_mul (by positivity),
      PiLp.norm_single, norm_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hcount (half_pos Real.pi_pos).le
    linarith
  set B : ℝ≥0 := K ^ 2 + 1 with hB
  have hB0 : (0 : ℝ) < B := by
    rw [hB]
    positivity
  have hKB : (K : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_coe_nnreal, hB]
    exact_mod_cast le_self_add
  refine ⟨(B : ℝ)⁻¹, B, inv_pos.2 hB0, hB0, fun f hf ↦ ?_⟩
  set F : FH.Cn 1 → ℂ := fun x ↦ f (x 0)
  have hFd : Differentiable ℂ F :=
    hf.differentiable.comp (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable
  have hF (w : ℂ) : F (!₂[w]) = f w := by simp [F]
  have hnorm := fockNorm_sq_eq_fockSq hFd.continuous hF
  have htrace := htr F f hF
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hnorm htrace
  have hmem : FH.MemFock gaussWeight 2 F := by
    refine ⟨hFd, lt_top_iff_ne_top.2 fun htop ↦ hf.fockSq_lt_top.ne ?_⟩
    rw [← hnorm, htop, ENNReal.top_pow two_ne_zero]
  obtain ⟨h1, h2⟩ := hK gaussWeight T isWeight_gaussWeight hT hflat hdens F hmem
  have h3 := pow_le_pow_left h1 2
  have h4 := pow_le_pow_left h2 2
  rw [mul_pow, hnorm, htrace] at h3 h4
  refine ⟨?_, h4.trans (mul_le_mul_left hKB _)⟩
  rw [ENNReal.ofReal_inv_of_pos hB0, ENNReal.inv_mul_le_iff
    (ENNReal.ofReal_pos.2 hB0).ne' ENNReal.ofReal_ne_top]
  exact h3.trans (mul_le_mul_left hKB _)

/-- A separated set with at most `(1 - c) πr²` points in every disc of one radius `r` is a set of
interpolation. -/
theorem isInterpolatingFock_of_encard_le {Λ : Set ℂ} {δ r c : ℝ} (hδ : 0 < δ)
    (hΛ : IsSeparatedBy δ Λ) (hr : 0 < r) (hc : 0 < c)
    (h : ∀ z, ((Λ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - c) * (Real.pi * r ^ 2))) :
    IsInterpolatingFock Λ := by
  obtain ⟨T, hT, hflat, hzero, hhol, hmass, htr⟩ := exists_hypersurface hδ hΛ
  set c' : ℝ := min c (1 / 2)
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  have hc'1 : 0 ≤ 1 - c' := by linarith [min_le_right c (1 / 2)]
  obtain ⟨C, hC⟩ := FH.exists_extension 1 (m := Real.pi / 2) (M := Real.pi / 2)
    (half_pos hδ) hr hc'0 (p := 2) two_ne_zero
  have hdens : ∀ z v : FH.Cn 1, FH.leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
      ENNReal.ofReal (1 - c') * FH.leviMass gaussWeight z r v := by
    intro z v
    have hfin : (Λ ∩ ball (z 0) r).Finite :=
      (FH.IsSeparated.finite_inter ⟨hδ, hΛ⟩ (isCompact_closedBall (z 0) r)).subset
        (inter_subset_inter_right _ ball_subset_closedBall)
    have hcount : ((Λ ∩ ball (z 0) r).ncard : ℝ) ≤ (1 - c') * (Real.pi * r ^ 2) := by
      have h1 := (h (z 0)).trans (ENNReal.ofReal_le_ofReal (q := (1 - c') * (Real.pi * r ^ 2))
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (by positivity)))
      rwa [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc'1 (by positivity))] at h1
    rw [hmass, leviMass_gaussWeight _ _ hr.le, ← ENNReal.ofReal_mul hc'1]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hcount
      (show 0 ≤ Real.pi / 2 * ‖v‖ ^ 2 by positivity)
    linarith
  intro a ha
  set f : ℂ → ℂ := fun w ↦ a w * Real.exp (Real.pi * ‖w‖ ^ 2 / 2) with hf
  set F : FH.Cn 1 → ℂ := fun x ↦ f (x 0)
  have hF (w : ℂ) : F (!₂[w]) = f w := by simp [F]
  have hfa (w : ℂ) : f w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) = a w := by
    rw [hf]
    dsimp only
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, mul_one]
  have htrace := htr F f hF
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at htrace
  have hsum : sampleSum fockKernel Λ f = ∑' w : Λ, ‖a w‖ₑ ^ 2 := by
    refine tsum_congr fun w ↦ ?_
    have he : ‖Real.exp (Real.pi * ‖(w : ℂ)‖ ^ 2 / 2)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(Real.pi * ‖(w : ℂ)‖ ^ 2))) = 1 := by
      rw [Real.eNorm_of_nonneg (Real.exp_nonneg _), ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add,
        ← ENNReal.ofReal_one, ← Real.exp_zero]
      ring_nf
    rw [enorm_sq_div_fockKernel, hf]
    dsimp only
    rw [eNorm_mul, mul_pow, mul_assoc, ← ofReal_norm (Complex.ofReal _), Complex.norm_real,
      ofReal_norm, he, mul_one]
  have htrtop : FH.traceNorm gaussWeight 2 T F < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop ↦ ha.ne ?_
    rw [← hsum, ← htrace, htop, ENNReal.top_pow two_ne_zero]
  obtain ⟨G, hGd, hGF, hG⟩ :=
    hC gaussWeight T isWeight_gaussWeight hT hflat hdens F (hhol F) htrtop
  set g : ℂ → ℂ := fun w ↦ G (!₂[w])
  have hgd : Differentiable ℂ g := by
    have he : Differentiable ℂ fun w : ℂ ↦ (!₂[w] : FH.Cn 1) := by
      refine differentiable_euclidean.2 fun i ↦ ?_
      rw [Subsingleton.elim i 0]
      simp
    exact hGd.comp he
  have hGg (w : ℂ) : G (!₂[w]) = g w := rfl
  have hnorm := fockNorm_sq_eq_fockSq hGd.continuous hGg
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hnorm
  refine ⟨g, ⟨hgd, ?_⟩, fun w hw ↦ ?_⟩
  · rw [← hnorm]
    exact ENNReal.pow_lt_top (hG.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htrtop))
  · have h1 : g w = f w := by
      rw [← hF w]
      exact hGF _ ((hzero _).2 (by simpa using hw))
    rw [h1, hfa]


/-- Statement (i) of Section 4, sufficiency: a relatively separated set that contains a uniformly
separated set `Λ'` with `D⁻(Λ') > 1` is a sampling set. -/
theorem isSamplingFock_of_one_lt_lowerBeurling {Λ Λ' : Set ℂ} (hΛ : IsRelativelySeparated Λ)
    (hsub : Λ' ⊆ Λ) {δ : ℝ} (hδ : 0 < δ) (hsep : IsSeparatedBy δ Λ')
    (hD : 1 < lowerBeurling Λ') : IsSamplingFock Λ := by
  obtain ⟨b, hb1, hbL⟩ := exists_between hD
  have hbtop : b ≠ ⊤ := (hbL.trans_le le_top).ne
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b.toReal := ⟨_, rfl⟩
  have hβ1 : 1 < β := by
    rw [hβ, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbtop).2 hb1
  have hbβ : b = ENNReal.ofReal β := by rw [hβ, ENNReal.ofReal_toReal hbtop]
  obtain ⟨r, hr, hr0⟩ := ((eventually_lt_of_lt_liminf hbL).and (eventually_gt_atTop 0)).exists
  set c : ℝ := (β - 1) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hq : 1 < β / (1 + c) := (one_lt_div (by linarith)).2 (by linarith)
  set r' : ℝ := r * √(β / (1 + c)) with hr'
  have hrr' : r < r' := lt_mul_of_one_lt_right hr0 (Real.lt_sqrt_of_sq_lt (by simpa using hq))
  have hsq : (1 + c) * (Real.pi * r' ^ 2) = β * (Real.pi * r ^ 2) := by
    rw [hr', mul_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hS : IsSamplingFock Λ' := by
    refine isSamplingFock_of_le_encard hδ hsep (hr0.trans hrr') hc0 fun z ↦ ?_
    have h1 := hr.trans_le (iInf_le _ z)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (measure_closedBall_pos volume z hr0).ne')
      (Or.inl measure_closedBall_lt_top.ne), volume_closedBall_eq z hr0.le, hbβ,
      ← ENNReal.ofReal_mul (by linarith), ← hsq] at h1
    refine h1.le.trans (ENat.toENNReal_le.2 (encard_le_encard ?_))
    exact inter_subset_inter_right _ (closedBall_subset_ball hrr')
  obtain ⟨A, A', hA, -, h⟩ := hS
  obtain ⟨B, hB, hu⟩ := exists_upper_iff_isRelativelySeparated.2 hΛ
  exact ⟨A, B, hA, hB, fun f hf ↦ ⟨(h f hf).1.trans (sampleSum_mono hsub), hu f hf⟩⟩

/-- A uniformly separated set with `D⁺(Λ) < 1` is a set of interpolation. -/
theorem isInterpolatingFock_of_upperBeurling_lt_one {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : IsSeparatedBy δ Λ) (hD : upperBeurling Λ < 1) : IsInterpolatingFock Λ := by
  obtain ⟨b, hbL, hb1⟩ := exists_between hD
  have hbtop : b ≠ ⊤ := (hb1.trans ENNReal.one_lt_top).ne
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b.toReal := ⟨_, rfl⟩
  have hβ1 : β < 1 := by
    rw [hβ, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hbtop ENNReal.one_ne_top).2 hb1
  have hβ0 : 0 < β := hβ ▸ ENNReal.toReal_pos (pos_of_gt hbL).ne' hbtop
  have hbβ : b = ENNReal.ofReal β := by rw [hβ, ENNReal.ofReal_toReal hbtop]
  obtain ⟨r, hr, hr0⟩ := ((eventually_lt_of_limsup_lt hbL).and (eventually_gt_atTop 0)).exists
  set c : ℝ := (1 - β) / 2 with hc
  have hc0 : 0 < c := by linarith
  have h1c : 0 < 1 - c := by linarith
  set r' : ℝ := r * √(β / (1 - c)) with hr'
  have hr'0 : 0 < r' := mul_pos hr0 (Real.sqrt_pos.2 (div_pos hβ0 h1c))
  have hrr' : r' < r := by
    refine mul_lt_of_lt_one_right hr0 ((Real.sqrt_lt' one_pos).2 ?_)
    rw [one_pow, div_lt_one h1c]
    linarith
  have hsq : (1 - c) * (Real.pi * r' ^ 2) = β * (Real.pi * r ^ 2) := by
    rw [hr', mul_pow, Real.sq_sqrt (div_pos hβ0 h1c).le]
    field_simp
  refine isInterpolatingFock_of_encard_le hδ hsep hr'0 hc0 fun z ↦ ?_
  have h1 := (le_iSup (fun z : ℂ ↦ ((Λ ∩ closedBall z r).encard : ℝ≥0∞) /
    volume (closedBall z r)) z).trans_lt hr
  rw [ENNReal.div_lt_iff (Or.inl (measure_closedBall_pos volume z hr0).ne')
    (Or.inl measure_closedBall_lt_top.ne), volume_closedBall_eq z hr0.le, hbβ,
    ← ENNReal.ofReal_mul hβ0.le, ← hsq] at h1
  refine le_trans (ENat.toENNReal_le.2 (encard_le_encard ?_)) h1.le
  exact inter_subset_inter_right _ (ball_subset_closedBall.trans (closedBall_subset_closedBall
    hrr'.le))

/-- For every density `d > 0` there is a separated set (a square lattice) with
`D⁻(Λ) = D⁺(Λ) = d`. -/
theorem exists_isSeparatedBy_beurling_eq {d : ℝ} (hd : 0 < d) :
    ∃ (Λ : Set ℂ) (δ : ℝ), 0 < δ ∧ IsSeparatedBy δ Λ ∧ lowerBeurling Λ = ENNReal.ofReal d ∧
      upperBeurling Λ = ENNReal.ofReal d := by
  have ha0 : (0 : ℝ) < (√d)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hd)
  have h := beurling_lattice ha0
  rw [inv_pow, inv_inv, Real.sq_sqrt hd.le] at h
  exact ⟨lattice (√d)⁻¹, _, ha0, dist_le_of_mem_lattice ha0, h⟩

/-- The upper sampling inequality fails for the whole plane, so that the statement (i) of Section 4
needs that `Λ` is relatively separated. -/
theorem fact_i_printed_false :
    ∃ Λ Λ' : Set ℂ, Λ' ⊆ Λ ∧ (∃ δ : ℝ, 0 < δ ∧ IsSeparatedBy δ Λ') ∧ 1 < lowerBeurling Λ' ∧
      ¬ IsSamplingFock Λ := by
  obtain ⟨Λ', δ, hδ, hsep, hlow, -⟩ := exists_isSeparatedBy_beurling_eq (d := 2) two_pos
  refine ⟨univ, Λ', subset_univ _, ⟨δ, hδ, hsep⟩, ?_, ?_⟩
  · rw [hlow]
    norm_num
  · rintro ⟨A, B, -, -, h⟩
    have h1 := encard_inter_closedBall_le (Λ := univ) (B := B) (fun f hf ↦ (h f hf).2) 0 1
    have h2 : (univ ∩ closedBall (0 : ℂ) 1).Infinite := by
      rw [univ_inter]
      exact infinite_of_mem_nhds 0 (closedBall_mem_nhds 0 one_pos)
    rw [h2.encard_eq, ENat.toENNReal_top, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1

/-- `(n + √n yₙ) / (n + 1) → 1` if `yₙ = o(√n)`. -/
private theorem tendsto_add_sqrt_mul_div {y : ℕ → ℝ}
    (hy : Tendsto (fun n ↦ y n / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + √n * y n) / (n + 1)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul (hy.const_add 1)
  rw [add_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have h1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  field_simp
  linear_combination (-(y n)) * h1

/-- The area `π (ρₙ + c)²` with `π ρₙ² = xₙ ~ n` is asymptotically `n`. -/
private theorem eventually_disc {x : ℕ → ℝ} {a c d : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ x n / (n + 1)) atTop (𝓝 1)) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ x n ∧ a ≤ √(x n / Real.pi)) ∧
      Tendsto (fun n : ℕ ↦ d * (Real.pi * (√(x n / Real.pi) + c) ^ 2) / (n + 1)) atTop (𝓝 d) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop :=
    (hx.pos_mul_atTop one_pos hn).congr fun n ↦ div_mul_cancel₀ _ (by positivity)
  have hpos : ∀ᶠ n in atTop, 0 ≤ x n := hxt.eventually_ge_atTop 0
  refine ⟨hpos.and ?_, ?_⟩
  · filter_upwards [(Real.tendsto_sqrt_atTop.comp (hxt.atTop_div_const Real.pi_pos)
      ).eventually_ge_atTop a] with n h using h
  have h1 : Tendsto (fun n : ℕ ↦ c * √Real.pi / √((n : ℝ) + 1)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop _
  have h2 := (((Real.continuous_sqrt.tendsto 1).comp hx).add h1).pow 2 |>.const_mul d
  rw [Real.sqrt_one, add_zero, one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hpos] with n h
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have e : Real.pi * (√(x n / Real.pi) + c) ^ 2 = (√(x n) + c * √Real.pi) ^ 2 := by
    conv_lhs => enter [1]; rw [← Real.sq_sqrt Real.pi_pos.le]
    rw [← mul_pow, Real.sqrt_div h]
    congr 1
    field_simp
  rw [Function.comp_apply, Real.sqrt_div h, ← add_div, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), e, mul_div_assoc]

/-- **Corollary 4.1**: for every `ε > 0` there are Marcinkiewicz–Zygmund families with at most
`(1 + ε) (n + 1)` points. -/
theorem corollary4_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℕ → Set ℂ, IsMZFamily Λ ∧
      ∀ n : ℕ, ((Λ n).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε) * (n + 1)) := by
  set e : ℝ := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  set d : ℝ := 1 + e / 4 with hd
  have hd0 : 0 < d := by linarith
  set a : ℝ := (√d)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hd0)
  have had : (a ^ 2)⁻¹ = d := by rw [ha, inv_pow, inv_inv, Real.sq_sqrt hd0.le]
  have hsep : IsSeparatedBy a (lattice a) := dist_le_of_mem_lattice ha0
  have hsamp : IsSamplingFock (lattice a) := by
    refine isSamplingFock_of_one_lt_lowerBeurling
      ⟨1, a, fun _ ↦ lattice a, ha0, fun _ ↦ hsep, iUnion_const _⟩ subset_rfl ha0 hsep ?_
    rw [(beurling_lattice ha0).1, had, ENNReal.one_lt_ofReal]
    linarith
  obtain ⟨τ₀, -, h4⟩ := theorem4_1 hsamp
  obtain ⟨A, B, hA, hB, n₀, hMZ⟩ := h4 τ₀ le_rfl
  set x : ℕ → ℝ := fun n ↦ n + √n * τ₀
  have hx : Tendsto (fun n : ℕ ↦ x n / (n + 1)) atTop (𝓝 1) :=
    tendsto_add_sqrt_mul_div (y := fun _ ↦ τ₀)
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _)
  obtain ⟨hev, hlim⟩ := eventually_disc (a := a) (c := 2 * a) (d := d) hx
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hev.and (hlim.eventually_le_const (show d < 1 + e by linarith)))
  refine ⟨fun n ↦ if n₁ ≤ n then lattice a ∩ fockDisc (x n) else ∅,
    ⟨A, B, hA, hB, max n₀ n₁, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · dsimp only
    rw [ite_eq_left (le_of_max_le_right hn)]
    exact hMZ n (le_of_max_le_left hn)
  dsimp only
  split_ifs with hn
  swap
  · simp
  obtain ⟨⟨hx0, -⟩, hle⟩ := hn₁ n hn
  rw [fockDisc_eq_closedBall hx0]
  refine (encard_lattice_bounds ha0 (Real.sqrt_nonneg _) 0).1.trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [had]
  refine ((div_le_iff₀ (by positivity)).1 hle).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ε 1) 1) (by positivity)

/-- **Corollary 6.1**: for every `ε > 0` there are uniform interpolating families with at least
`(1 - ε) (n + 1)` points. -/
theorem corollary6_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℕ → Set ℂ, IsUniformRiesz Λ ∧
      ∀ n : ℕ, ENNReal.ofReal ((1 - ε) * (n + 1)) ≤ ((Λ n).encard : ℝ≥0∞) := by
  set e : ℝ := min ε (1 / 2)
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  set d : ℝ := 1 - e / 2 with hd
  have hd0 : 0 < d := by linarith
  set a : ℝ := (√d)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hd0)
  have had : (a ^ 2)⁻¹ = d := by rw [ha, inv_pow, inv_inv, Real.sq_sqrt hd0.le]
  have hint : IsInterpolatingFock (lattice a) := by
    refine isInterpolatingFock_of_upperBeurling_lt_one ha0 (dist_le_of_mem_lattice ha0) ?_
    rw [(beurling_lattice ha0).2, had, ENNReal.ofReal_lt_one]
    linarith
  obtain ⟨τ₀, -, h6⟩ := theorem6_1 hint
  obtain ⟨A, B, hA, hB, n₀, hR⟩ := h6 τ₀ le_rfl
  set x : ℕ → ℝ := fun n ↦ n - √n * (√(2 * Real.log n) + τ₀)
  have hx : Tendsto (fun n : ℕ ↦ x n / (n + 1)) atTop (𝓝 1) := by
    have h := tendsto_add_sqrt_mul_div (y := fun n ↦ -(√(2 * Real.log n) + τ₀)) <| by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h2 := ((h1.const_mul 2).sqrt.add ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).const_div_atTop τ₀)).neg
      rw [mul_zero, Real.sqrt_zero, add_zero, neg_zero] at h2
      refine h2.congr fun n ↦ ?_
      rw [Function.comp_apply, ← mul_div_assoc, Real.sqrt_div' _ (Nat.cast_nonneg n),
        ← add_div, neg_div]
    refine h.congr fun n ↦ ?_
    rw [mul_neg, ← sub_eq_add_neg]
  obtain ⟨hev, hlim⟩ := eventually_disc (a := a) (c := -a) (d := d) hx
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hev.and (hlim.eventually_const_le (show 1 - e < d by linarith)))
  refine ⟨fun n ↦ if n₁ ≤ n then lattice a ∩ fockDisc (x n)
      else (fun k : ℕ ↦ (k : ℂ)) '' Iio (n + 1),
    ⟨A, B, hA, hB, max n₀ n₁, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · dsimp only
    rw [ite_eq_left (le_of_max_le_right hn)]
    exact hR n (le_of_max_le_left hn)
  have hεe : (1 - ε) * (n + 1) ≤ (1 - e) * (n + 1) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (by positivity)
  dsimp only
  split_ifs with hn
  swap
  · rw [Nat.cast_injective.injOn.encard_image, ← Finset.coe_range, encard_coe_eq_coe_finsetCard,
      Finset.card_range, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (hεe.trans ?_)
    rw [Nat.cast_add_one]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  obtain ⟨⟨hx0, hxa⟩, hle⟩ := hn₁ n hn
  rw [fockDisc_eq_closedBall hx0]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    ((encard_lattice_bounds ha0 (Real.sqrt_nonneg _) 0).2 hxa)
  rw [had, sub_eq_add_neg _ a]
  exact hεe.trans ((le_div_iff₀ (by positivity)).1 hle)

end MZFock

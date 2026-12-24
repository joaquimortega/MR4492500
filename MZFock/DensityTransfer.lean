/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail
public import FockHypersurfaces.Planar
import TauCeti.Analysis.Complex.PrescribedZeros

/-!
# Transfer from discrete sets in the plane to hypersurfaces in `ℂ¹`

A separated set `Γ ⊆ ℂ` is the zero set of an entire function `σ` with simple zeros, and
`x ↦ σ (x 0)` defines a uniformly flat hypersurface of `ℂ¹`. With the weight
`φ(x) = (π/2) ‖x‖²` the norms of the hypersurface theorems are the norm of the Fock space and the
sampling sum over `Γ`.

This is used for the density theorems of Section 4 of K. Gröchenig, J. Ortega-Cerdà,
*Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*, Math. Z. 302 (2022), 1409–1428.

**Provenance.** `exists_entire_zeros` and `lintegral_area_one` are copied from the sibling project
MR2217685, commit `6847d29`, file `FockHypersurfaces/Lines.lean` (Apache-2.0, same author).
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

public section

namespace MZFock

/-- A separated set is the zero set of an entire function with simple zeros (Weierstrass). -/
theorem exists_entire_zeros {δ : ℝ} {Γ : Set ℂ} (hΓ : FH.IsSeparated δ Γ) :
    ∃ σ : ℂ → ℂ, Differentiable ℂ σ ∧ (∀ z, σ z = 0 ↔ z ∈ Γ) ∧ ∀ z ∈ Γ, deriv σ z ≠ 0 := by
  let m : Function.locallyFinsuppWithin (univ : Set ℂ) ℕ :=
    { toFun := Γ.indicator fun _ ↦ (1 : ℕ)
      supportWithinDomain' := subset_univ _
      supportLocallyFiniteWithinDomain' := fun z _ ↦ by
        refine ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩
        refine (hΓ.finite_inter (isCompact_closedBall z 1)).subset fun w hw ↦ ⟨?_, hw.1⟩
        exact mem_of_indicator_ne_zero hw.2 }
  obtain ⟨σ, hσ, hord⟩ := TauCeti.exists_holomorphic_with_zero_orders isOpen_univ m
  have hσ' : Differentiable ℂ σ := differentiableOn_univ.1 hσ
  have hm (z : ℂ) : analyticOrderAt σ z = (m z : ℕ∞) := hord z (mem_univ z)
  have hm1 (z : ℂ) (hz : z ∈ Γ) : m z = 1 :=
    show Γ.indicator (fun _ ↦ (1 : ℕ)) z = 1 from indicator_of_mem hz _
  have hm0 (z : ℂ) (hz : z ∉ Γ) : m z = 0 :=
    show Γ.indicator (fun _ ↦ (1 : ℕ)) z = 0 from indicator_of_notMem hz _
  refine ⟨σ, hσ', fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · by_contra h
    have h1 := hm z
    rw [hm0 z h, Nat.cast_zero, (hσ'.analyticAt z).analyticOrderAt_eq_zero] at h1
    exact h1 hz
  · have h1 := hm z
    rw [hm1 z hz, Nat.cast_one] at h1
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
  · have h1 := hm z
    rw [hm1 z hz, Nat.cast_one] at h1
    have h0 : σ z = 0 :=
      apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [h1]; exact one_ne_zero)
    have h2 := (hσ'.analyticAt z).analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at h2
    rw [h1] at h2
    have h3 : analyticOrderAt (deriv σ) z = 0 :=
      (ENat.add_left_injective_of_ne_top ENat.one_ne_top) (h2.trans (zero_add 1).symm)
    exact (hσ'.analyticAt z).deriv.analyticOrderAt_eq_zero.1 h3

/-- For `n = 1` the area of the zero set is the counting measure. -/
theorem lintegral_area_one {σ : ℂ → ℂ} {Γ : Set ℂ} (h0 : ∀ z, σ z = 0 ↔ z ∈ Γ)
    (hΓ : Γ.Countable) (h : FH.Cn 1 → ℝ≥0∞) :
    ∫⁻ x, h x ∂FH.area (fun x : FH.Cn 1 ↦ σ (x 0)) = ∑' γ : Γ, h !₂[(γ : ℂ)] := by
  set e : ℂ → FH.Cn 1 := fun z ↦ !₂[z] with hee
  have hinj : Function.Injective e := fun a b h ↦ by
    simpa [hee] using congrArg (fun x : FH.Cn 1 ↦ x 0) h
  have hW : FH.zeroSet (fun x : FH.Cn 1 ↦ σ (x 0)) = e '' Γ := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, (h0 _).1 hx, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp [hee]
    · rintro ⟨γ, hγ, rfl⟩
      simpa [FH.zeroSet, hee] using (h0 γ).2 hγ
  rw [FH.area, hW, show (2 * (1 : ℕ) - 2 : ℝ) = 0 by norm_num,
    lintegral_countable _ (hΓ.image e), ← (Equiv.Set.image e Γ hinj).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [Measure.hausdorffMeasure_zero_singleton, mul_one]
  rfl

/-- The area of a disc of the plane, `π r²`. -/
theorem volume_complex_ball_eq_ofReal (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm]

/-- The weight `(π/2) ‖x‖²` of the Fock space on `ℂ¹`. -/
@[expose] noncomputable def gaussWeight (x : FH.Cn 1) : ℝ := Real.pi / 2 * ‖x‖ ^ 2

private theorem contDiff_gaussWeight : ContDiff ℝ 2 gaussWeight :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private theorem levi_gaussWeight (z v : FH.Cn 1) :
    FH.levi gaussWeight z v = Real.pi / 2 * ‖v‖ ^ 2 := by
  unfold gaussWeight
  rw [FH.levi_const_mul _ (contDiff_norm_sq ℝ).contDiffAt]
  have := FH.levi_norm_sub_sq (0 : FH.Cn 1) z v
  simp only [sub_zero] at this
  rw [this]

/-- `(π/2) ‖x‖²` is a weight with `m = M = π/2`. -/
theorem isWeight_gaussWeight : FH.IsWeight (Real.pi / 2) (Real.pi / 2) gaussWeight :=
  (FH.isWeight_iff_of_contDiff contDiff_gaussWeight).2
    ⟨by positivity, fun z v ↦ ⟨(levi_gaussWeight z v).ge, (levi_gaussWeight z v).le⟩⟩

/-- The mass of the weight `(π/2) ‖x‖²` in a ball of radius `r`. -/
theorem leviMass_gaussWeight (z v : FH.Cn 1) {r : ℝ} (hr : 0 ≤ r) :
    FH.leviMass gaussWeight z r v =
      ENNReal.ofReal (Real.pi / 2 * ‖v‖ ^ 2 * (Real.pi * r ^ 2)) := by
  have h0 : ∀ x w : FH.Cn 1, 0 ≤ FH.levi gaussWeight x w := fun x w ↦ by
    rw [levi_gaussWeight]
    positivity
  have hpre : (fun w : ℂ ↦ (!₂[w] : FH.Cn 1)) ⁻¹' ball z r = ball (z 0) r := by
    ext w
    simp [EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]
  have hvol : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [← FH.measurePreserving_cn_one.measure_preimage measurableSet_ball.nullMeasurableSet,
      hpre, volume_complex_ball_eq_ofReal _ hr]
  rw [FH.leviMass_eq_lintegral contDiff_gaussWeight h0]
  simp only [levi_gaussWeight]
  rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]

private theorem ofReal_rpow_two_exp (F : FH.Cn 1 → ℂ) (f : ℂ → ℂ) (w : ℂ) (h : F (!₂[w]) = f w) :
    ENNReal.ofReal ((‖F (!₂[w])‖ * Real.exp (-gaussWeight (!₂[w]))) ^ (2 : ℝ≥0∞).toReal) =
      ‖f w‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖w‖ ^ 2))) := by
  have hn : ‖(!₂[w] : FH.Cn 1)‖ = ‖w‖ := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq (norm_nonneg _)]
  have he : Real.exp (-gaussWeight (!₂[w])) ^ 2 = Real.exp (-(Real.pi * ‖w‖ ^ 2)) := by
    rw [← Real.exp_natCast_mul, gaussWeight, hn]
    ring_nf
  rw [h, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, he,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The norm of `BF²_φ` of `x ↦ f (x 0)` is the norm of `f` in the Fock space. -/
theorem fockNorm_sq_eq_fockSq {f : ℂ → ℂ} {F : FH.Cn 1 → ℂ} (hF : Continuous F)
    (h : ∀ w, F (!₂[w]) = f w) :
    FH.fockNorm gaussWeight 2 F ^ (2 : ℝ≥0∞).toReal = fockSq f := by
  rw [FH.fockNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hF contDiff_gaussWeight.continuous,
    ← FH.measurePreserving_cn_one.lintegral_comp_emb FH.measurableEmbedding_cn_one, fockSq]
  exact lintegral_congr fun w ↦ ofReal_rpow_two_exp F f w (h w)

/-- The hypersurface of `ℂ¹` that corresponds to a separated set of the plane. -/
theorem exists_hypersurface {δ : ℝ} (hδ : 0 < δ) {Γ : Set ℂ} (hΓ : IsSeparatedBy δ Γ) :
    ∃ T : FH.Cn 1 → ℂ, FH.IsDefining T ∧ FH.IsUniformlyFlat (δ / 2) T ∧
      (∀ x, x ∈ FH.zeroSet T ↔ x 0 ∈ Γ) ∧ (∀ F, FH.IsHolomorphicOn T F) ∧
      (∀ (z v : FH.Cn 1) (r : ℝ), FH.leviMass (fun x ↦ Real.log ‖T x‖) z r v =
        ENNReal.ofReal (Real.pi / 2 * ‖v‖ ^ 2 * (Γ ∩ ball (z 0) r).ncard)) ∧
      ∀ (F : FH.Cn 1 → ℂ) (f : ℂ → ℂ), (∀ w, F (!₂[w]) = f w) →
        FH.traceNorm gaussWeight 2 T F ^ (2 : ℝ≥0∞).toReal = sampleSum fockKernel Γ f := by
  have hs : FH.IsSeparated δ Γ := ⟨hδ, hΓ⟩
  obtain ⟨σ, hσ, h0, h1⟩ := exists_entire_zeros hs
  have hT := FH.isDefining_coord (n := 0) hσ h0 h1
  have hhol := fun F ↦ FH.isHolomorphicOn_of_isSeparated hs h0 F
  refine ⟨_, hT, FH.isUniformlyFlat_coord hs hσ h0, fun x ↦ h0 (x 0), hhol,
    fun z v r ↦ FH.leviMass_log_line hs hσ h0 h1 z v r, fun F f h ↦ ?_⟩
  rw [FH.traceNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hT (hhol F)
    contDiff_gaussWeight.continuous, lintegral_area_one h0 hs.countable, sampleSum]
  refine tsum_congr fun γ ↦ ?_
  rw [enorm_sq_div_fockKernel]
  exact ofReal_rpow_two_exp F f γ (h γ)

end MZFock

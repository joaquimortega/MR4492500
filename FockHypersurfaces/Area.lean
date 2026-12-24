/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Levi
public import FockHypersurfaces.Flat
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The area measure of a uniformly flat hypersurface

See `blueprint/M10_Area.md` (Propositions 3.2 (B) and 6.1, and inequality (8) of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-! ### The graph map of a chart -/

section Chart

variable {m : ℕ} {T : Cn (m + 1) → ℂ} {w : Cn (m + 1)} {ρ : ℝ} (c : GraphChart T w ρ)

/-- The parametrisation `x ↦ w + A (x, γ x)` of the hypersurface given by a chart. -/
private def graphMap (x : Cn m) : Cn (m + 1) := w + c.A (WithLp.toLp 2 (x, c.γ x))

private lemma norm_graphMap_sub_sq (x x' : Cn m) :
    ‖graphMap c x - graphMap c x'‖ ^ 2 = ‖x - x'‖ ^ 2 + ‖c.γ x - c.γ x'‖ ^ 2 := by
  have h : graphMap c x - graphMap c x' =
      c.A (WithLp.toLp 2 (x - x', c.γ x - c.γ x')) := by
    rw [graphMap, graphMap, add_sub_add_left_eq_sub, ← map_sub]
    rfl
  rw [h, c.A.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma norm_sub_le_norm_graphMap_sub (x x' : Cn m) :
    ‖x - x'‖ ≤ ‖graphMap c x - graphMap c x'‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_graphMap_sub_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma lipschitzOnWith_graphMap : LipschitzOnWith 2 (graphMap c) (ball 0 ρ) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_graphMap_sub_sq]
  nlinarith [c.lipschitz x hx x' hx', norm_nonneg (c.γ x - c.γ x'), norm_nonneg (x - x')]

private lemma graphMap_mem_zeroSet {x : Cn m} (hx : x ∈ ball (0 : Cn m) ρ) :
    graphMap c x ∈ zeroSet T := by
  refine (c.mem_iff x hx _ ?_).2 rfl
  have h := c.norm_le x hx
  rw [mem_ball_zero_iff] at hx
  linarith [norm_nonneg x]

private lemma graphMap_zero (hρ : 0 < ρ) : graphMap c 0 = w := by
  have h : c.γ 0 = 0 := by simpa using c.norm_le 0 (mem_ball_self hρ)
  rw [graphMap, h, show WithLp.toLp 2 ((0 : Cn m), (0 : ℂ)) = 0 from rfl, map_zero, add_zero]

private lemma zeroSet_inter_ball_subset :
    zeroSet T ∩ ball w ρ ⊆ graphMap c '' ball 0 ρ := by
  rintro z ⟨hz, hzw⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, c.A.symm (z - w) = WithLp.toLp 2 (x, y) := ⟨_, _, rfl⟩
  have hz' : z = w + c.A (WithLp.toLp 2 (x, y)) := by
    rw [← hxy, c.A.apply_symm_apply, add_sub_cancel]
  have hn : ‖x‖ ^ 2 + ‖y‖ ^ 2 < ρ ^ 2 := by
    have h : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z - w‖ ^ 2 := by
      rw [← c.A.symm.norm_map (z - w), hxy, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [mem_ball, dist_eq_norm] at hzw
    rw [h]
    gcongr
  have hρ : 0 ≤ ρ := (dist_nonneg.trans_lt hzw).le
  have hx : x ∈ ball (0 : Cn m) ρ := mem_ball_zero_iff.2 <|
    lt_of_pow_lt_pow_left₀ 2 hρ ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hn)
  have hy : ‖y‖ < ρ :=
    lt_of_pow_lt_pow_left₀ 2 hρ ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hn)
  have hyγ : y = c.γ x := (c.mem_iff x hx y hy).1 (hz' ▸ hz)
  exact ⟨x, hx, by rw [graphMap, ← hyγ, ← hz']⟩

private lemma analyticAt_graphMap {x : Cn m} (hx : x ∈ ball (0 : Cn m) ρ) :
    AnalyticAt ℂ (graphMap c) x := by
  have hγ : AnalyticAt ℂ c.γ x :=
    c.differentiableOn.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hx)
  exact analyticAt_const.add (((coordsCLM c.A).analyticAt _).comp (analyticAt_id.prod hγ))

/-- The inverse of the graph map does not increase distances, hence not Hausdorff measures. -/
private lemma hausdorffMeasure_le_image_graphMap {d : ℝ} (hd : 0 ≤ d) (E : Set (Cn m)) :
    μH[d] E ≤ μH[d] (graphMap c '' E) := by
  let g : Cn (m + 1) → Cn m := fun z ↦ (c.A.symm (z - w)).fst
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h : ‖c.A.symm (z - w) - c.A.symm (z' - w)‖ = ‖z - z'‖ := by
      rw [← map_sub, c.A.symm.norm_map, sub_sub_sub_cancel_right]
    rw [← h]
    exact WithLp.norm_fst_le (x := c.A.symm (z - w) - c.A.symm (z' - w))
  have hgΓ : g '' (graphMap c '' E) = E := by
    rw [image_image]
    have h : ∀ x, g (graphMap c x) = x := fun x ↦ by
      simp only [g, graphMap, add_sub_cancel_left, c.A.symm_apply_apply]
      rfl
    simp only [h, image_id']
  have := hg.hausdorffMeasure_image_le hd (graphMap c '' E)
  rwa [hgΓ, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at this

end Chart

/-! ### Lebesgue and Hausdorff measure on `ℂᵐ` -/

/-- The cast of the exponent of the area measure. -/
private lemma area_eq {m : ℕ} (T : Cn (m + 1) → ℂ) :
    area T = (μH[((2 * m : ℕ) : ℝ)]).restrict (zeroSet T) := by
  rw [area]
  congr 2
  push_cast
  ring

private lemma finrank_real_Cn (m : ℕ) : Module.finrank ℝ (Cn m) = 2 * m := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

private lemma isAddHaarMeasure_hausdorff_Cn (m : ℕ) :
    Measure.IsAddHaarMeasure (μH[((2 * m : ℕ) : ℝ)] : Measure (Cn m)) := by
  rw [← finrank_real_Cn]
  infer_instance

private lemma hausdorff_ball_lt_top (m : ℕ) (ρ : ℝ) :
    μH[((2 * m : ℕ) : ℝ)] (ball (0 : Cn m) ρ) < (⊤ : ℝ≥0∞) :=
  have := isAddHaarMeasure_hausdorff_Cn m
  measure_ball_lt_top

private lemma exists_volume_le_hausdorff (m : ℕ) :
    ∃ K : ℝ≥0, ∀ E : Set (Cn m), volume E ≤ K * μH[((2 * m : ℕ) : ℝ)] E := by
  have := isAddHaarMeasure_hausdorff_Cn m
  set μ : Measure (Cn m) := μH[((2 * m : ℕ) : ℝ)]
  refine ⟨Measure.addHaarScalarFactor volume μ, fun E ↦ le_of_eq ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul volume μ]
  rfl

/-! ### The area of small balls, and covering -/

private lemma hausdorff_zeroSet_inter_ball_le {m : ℕ} {T : Cn (m + 1) → ℂ} {w : Cn (m + 1)}
    {ρ : ℝ} (c : GraphChart T w ρ) :
    μH[((2 * m : ℕ) : ℝ)] (zeroSet T ∩ ball w ρ) ≤
      2 ^ ((2 * m : ℕ) : ℝ) * μH[((2 * m : ℕ) : ℝ)] (ball (0 : Cn m) ρ) :=
  (measure_mono (zeroSet_inter_ball_subset c)).trans <|
    (lipschitzOnWith_graphMap c).hausdorffMeasure_image_le (Nat.cast_nonneg _)

/-! ### The transfer of integrals and the local sub-mean value inequality -/

/-- Integrals in the parameter of a chart are controlled by integrals for the area measure. -/
private lemma lintegral_graphMap_le {m : ℕ} {T : Cn (m + 1) → ℂ} {w : Cn (m + 1)} {ρ : ℝ}
    (c : GraphChart T w ρ) {K : ℝ≥0}
    (hK : ∀ E : Set (Cn m), volume E ≤ K * μH[((2 * m : ℕ) : ℝ)] E) {U : Set (Cn (m + 1))}
    (hU : graphMap c '' ball 0 ρ ⊆ zeroSet T ∩ U) {h : Cn (m + 1) → ℝ≥0∞}
    (hh : AEMeasurable h ((μH[((2 * m : ℕ) : ℝ)]).restrict (zeroSet T ∩ U))) :
    ∫⁻ x in ball 0 ρ, h (graphMap c x) ≤
      K * ∫⁻ z in zeroSet T ∩ U, h z ∂μH[((2 * m : ℕ) : ℝ)] := by
  set μ := (μH[((2 * m : ℕ) : ℝ)] : Measure (Cn (m + 1))).restrict (zeroSet T ∩ U) with hμ
  have hΓ : AEMeasurable (graphMap c) (volume.restrict (ball 0 ρ)) :=
    (lipschitzOnWith_graphMap c).continuousOn.aemeasurable measurableSet_ball
  have hle : Measure.map (graphMap c) (volume.restrict (ball 0 ρ)) ≤ (K : ℝ≥0∞) • μ := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hΓ hS, Measure.restrict_apply' measurableSet_ball,
      _root_.smul_apply, smul_eq_mul, hμ, Measure.restrict_apply hS]
    refine (hK _).trans (mul_le_mul_right ?_ _)
    refine (hausdorffMeasure_le_image_graphMap c (Nat.cast_nonneg _) _).trans (measure_mono ?_)
    rintro _ ⟨x, ⟨hxS, hxρ⟩, rfl⟩
    exact ⟨hxS, hU (mem_image_of_mem _ hxρ)⟩
  have hh' : AEMeasurable h (Measure.map (graphMap c) (volume.restrict (ball 0 ρ))) :=
    (hh.smul_measure (K : ℝ≥0∞)).mono_measure hle
  rw [← lintegral_map' hh' hΓ, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hle le_rfl

/-- The weighted sub-mean value inequality over a ball, with values in `[0, ∞]`. -/
private lemma ofReal_le_lintegral_ball (k : ℕ) {R M p : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ (F : Cn k → ℂ) (φ : Cn k → ℝ) (z : Cn k), DifferentiableOn ℂ F (ball z R) →
      ContDiffOn ℝ 2 φ (ball z R) → (∀ x ∈ ball z R, ∀ v, levi φ x v ≤ M * ‖v‖ ^ 2) →
      ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p) ≤
        C * ∫⁻ x in ball z R, ENNReal.ofReal ((‖F x‖ * Real.exp (-φ x)) ^ p) := by
  obtain ⟨κ, hκ⟩ := exists_isCutoff k (half_pos hR) (half_lt_self hR)
  set I := ∫ ζ, κ ζ
  have hI : 0 < I := hκ.integral_pos (half_pos hR)
  set E := Real.exp (p * M * R ^ 2)
  refine ⟨(E / I).toNNReal, fun F φ z hF hφ hφM ↦ ?_⟩
  set g : Cn k → ℝ := fun x ↦ (‖F x‖ * Real.exp (-φ x)) ^ p
  have hg (x) : 0 ≤ g x := by positivity
  have hsub : g z * I ≤ E * ∫ ζ, κ ζ * g (z + ζ) :=
    weighted_submean hM hp hκ.isCircledKernel hF hφ hφM
  have hint : ENNReal.ofReal (∫ ζ, κ ζ * g (z + ζ)) ≤ ∫⁻ x in ball z R, ENNReal.ofReal (g x) := by
    have htr : ∫⁻ ζ in ball 0 R, ENNReal.ofReal (g (z + ζ)) =
        ∫⁻ x in ball z R, ENNReal.ofReal (g x) := by
      have h := (measurePreserving_add_left volume z).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft z) (fun x ↦ ENNReal.ofReal (g x)) (ball z R)
      rwa [preimage_add_ball, sub_self] at h
    rw [← htr, ← lintegral_indicator measurableSet_ball]
    refine (Real.ofReal_le_eNorm _).trans <|
      (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ ball (0 : Cn k) R
    · rw [indicator_of_mem hζ,
        Real.eNorm_of_nonneg (mul_nonneg (hκ.mem_Icc ζ).1 (hg _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg _) (hκ.mem_Icc ζ).2)
    · have h0 : κ ζ = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hζ (hκ.isTest.tsupport_subset h)
      simp [h0]
  have h1 : g z ≤ E / I * ∫ ζ, κ ζ * g (z + ζ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hI]
    exact hsub
  calc ENNReal.ofReal (g z) ≤ ENNReal.ofReal (E / I * ∫ ζ, κ ζ * g (z + ζ)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (E / I) * ENNReal.ofReal (∫ ζ, κ ζ * g (z + ζ)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_right hint _

/-- In dimension zero there is no hypersurface. -/
private lemma zeroSet_eq_empty_of_dim_zero {T : Cn 0 → ℂ} (hT : IsDefining T) : zeroSet T = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ hT.fderiv_ne_zero x hx (Subsingleton.elim _ _)

/-- **Proposition 3.2 (B).** The area of `W ∩ B(z, R)` is bounded uniformly in `z`. -/
theorem area_ball_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ z, area T (ball z R) ≤ C := by
  obtain _ | m := n
  · exact ⟨0, fun T hT _ z ↦ by simp [area, zeroSet_eq_empty_of_dim_zero hT]⟩
  set ρ : ℝ := min (ε / 16) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Cn (m + 1)) R) (half_pos hρ)
  set a : ℝ≥0∞ := 2 ^ ((2 * m : ℕ) : ℝ) * μH[((2 * m : ℕ) : ℝ)] (ball (0 : Cn m) ρ)
  have ha : a ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.ofNat_ne_top)
    (hausdorff_ball_lt_top m ρ).ne
  refine ⟨(htfin.toFinset.card * a).toNNReal, fun T hT hflat z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha), area_eq,
    Measure.restrict_apply measurableSet_ball, inter_comm]
  have hsub : zeroSet T ∩ ball z R ⊆
      ⋃ c ∈ htfin.toFinset, zeroSet T ∩ ball (z + c) (ρ / 2) := by
    rintro x ⟨hx, hxz⟩
    have h : x - z ∈ closedBall (0 : Cn (m + 1)) R := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hxz).le
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov h)
    refine mem_iUnion₂.2 ⟨c, htfin.mem_toFinset.2 hc, hx, ?_⟩
    rwa [mem_ball, dist_eq_norm, ← sub_sub, ← dist_eq_norm]
  have hpiece (c : Cn (m + 1)) :
      μH[((2 * m : ℕ) : ℝ)] (zeroSet T ∩ ball (z + c) (ρ / 2)) ≤ a := by
    rcases (zeroSet T ∩ ball (z + c) (ρ / 2)).eq_empty_or_nonempty with h | ⟨v, hv, hvc⟩
    · simp [h]
    obtain ⟨chart⟩ := nonempty_graphChart hT hflat hv (ρ := ρ) (min_le_left _ _)
    refine (measure_mono (inter_subset_inter_right _ ?_)).trans
      (hausdorff_zeroSet_inter_ball_le chart)
    refine ball_subset_ball' ?_
    rw [mem_ball'] at hvc
    linarith
  calc μH[((2 * m : ℕ) : ℝ)] (zeroSet T ∩ ball z R)
      ≤ ∑ c ∈ htfin.toFinset, μH[((2 * m : ℕ) : ℝ)] (zeroSet T ∩ ball (z + c) (ρ / 2)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _c ∈ htfin.toFinset, a := Finset.sum_le_sum fun c _ ↦ hpiece c
    _ = htfin.toFinset.card * a := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The area measure of a uniformly flat hypersurface is locally finite. -/
theorem isLocallyFiniteMeasure_area {ε : ℝ} (hε : 0 < ε) {T : Cn n → ℂ} (hT : IsDefining T)
    (hflat : IsUniformlyFlat ε T) : IsLocallyFiniteMeasure (area T) := by
  obtain ⟨N, hN⟩ := area_ball_le n hε 1
  exact ⟨fun z ↦
    ⟨ball z 1, ball_mem_nhds z one_pos, (hN T hT hflat z).trans_lt ENNReal.coe_lt_top⟩⟩

/-- Inequality (8) of the paper: the weighted sub-mean value inequality on `W`. -/
theorem trace_submean (n : ℕ) {ε M p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ φ : Cn n → ℝ, ContDiff ℝ 2 φ → (∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ w ∈ zeroSet T,
        ENNReal.ofReal ((‖f w‖ * Real.exp (-φ w)) ^ p) ≤
          C * ∫⁻ z in ball w 1, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p) ∂area T := by
  obtain _ | m := n
  · refine ⟨0, fun T hT _ φ _ _ f _ w hw ↦ ?_⟩
    exact absurd (Subsingleton.elim _ _) (hT.fderiv_ne_zero w hw)
  set ρ : ℝ := min (ε / 16) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hM' : (0 : ℝ) ≤ 4 * max M 0 := by positivity
  obtain ⟨C, hC⟩ := ofReal_le_lintegral_ball m hρ hM' hp
  obtain ⟨K, hK⟩ := exists_volume_le_hausdorff m
  refine ⟨C * K, fun T hT hflat φ hφ hφM f hf w hw ↦ ?_⟩
  obtain ⟨c⟩ := nonempty_graphChart hT hflat hw (ρ := ρ) (min_le_left _ _)
  have han (x) (hx : x ∈ ball (0 : Cn m) ρ) := analyticAt_graphMap c hx
  have hf' : DifferentiableOn ℂ (fun x ↦ f (graphMap c x)) (ball 0 ρ) :=
    fun x hx ↦ (hf.differentiableAt_comp (han x hx).differentiableAt <|
      eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ ↦ graphMap_mem_zeroSet c
      ).differentiableWithinAt
  have hφ' : ContDiffOn ℝ 2 (fun x ↦ φ (graphMap c x)) (ball 0 ρ) := fun x hx ↦
    (hφ.contDiffAt.comp x ((han x hx).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hlevi : ∀ x ∈ ball (0 : Cn m) ρ, ∀ v,
      levi (fun x ↦ φ (graphMap c x)) x v ≤ 4 * max M 0 * ‖v‖ ^ 2 := by
    intro x hx v
    have hD : ‖fderiv ℂ (graphMap c) x‖ ≤ 2 :=
      norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds hx) (lipschitzOnWith_graphMap c)
    have hDv : ‖fderiv ℂ (graphMap c) x v‖ ≤ 2 * ‖v‖ :=
      (fderiv ℂ (graphMap c) x).le_of_opNorm_le hD v
    rw [levi_comp_analyticAt hφ.contDiffAt (han x hx)]
    calc _ ≤ M * ‖fderiv ℂ (graphMap c) x v‖ ^ 2 := hφM _ _
      _ ≤ max M 0 * (2 * ‖v‖) ^ 2 := by gcongr; exact le_max_left _ _
      _ = 4 * max M 0 * ‖v‖ ^ 2 := by ring
  have hsub : graphMap c '' ball 0 ρ ⊆ zeroSet T ∩ ball w 1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨graphMap_mem_zeroSet c hx, ?_⟩
    have h := (lipschitzOnWith_graphMap c).dist_le_mul x hx 0 (mem_ball_self hρ)
    rw [graphMap_zero c hρ, NNReal.coe_ofNat] at h
    rw [mem_ball] at hx ⊢
    have : ρ ≤ 1 / 4 := min_le_right _ _
    linarith
  set h : Cn (m + 1) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ p)
  have hh : AEMeasurable h ((μH[((2 * m : ℕ) : ℝ)]).restrict (zeroSet T ∩ ball w 1)) := by
    have hf1 : AEMeasurable f ((μH[((2 * m : ℕ) : ℝ)]).restrict (zeroSet T ∩ ball w 1)) :=
      (hf.continuousOn.aemeasurable hT.isClosed_zeroSet.measurableSet).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    have hφm : Measurable φ := hφ.continuous.measurable
    exact ((hf1.norm.mul hφm.neg.exp.aemeasurable).pow_const p).ennreal_ofReal
  have h0 := hC _ _ 0 hf' hφ' hlevi
  rw [graphMap_zero c hρ] at h0
  rw [area_eq, Measure.restrict_restrict measurableSet_ball, inter_comm, ENNReal.coe_mul,
    mul_assoc]
  exact h0.trans (mul_le_mul_right (lintegral_graphMap_le c hK hsub hh) _)

/-- **Corollary 6.2.** The restriction to `W` is bounded from `BF^p_φ(ℂⁿ)` to `bf^p_φ(W)`. -/
theorem lintegral_area_le (n : ℕ) {ε M p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T →
      ∀ φ : Cn n → ℝ, ContDiff ℝ 2 φ → (∀ z v, levi φ z v ≤ M * ‖v‖ ^ 2) →
      ∀ F : Cn n → ℂ, Differentiable ℂ F →
        ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p) ∂area T ≤
          C * ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p) := by
  obtain _ | m := n
  · exact ⟨0, fun T hT _ φ _ _ F _ ↦ by simp [area, zeroSet_eq_empty_of_dim_zero hT]⟩
  have hM' : (0 : ℝ) ≤ max M 0 := le_max_right _ _
  obtain ⟨C, hC⟩ := ofReal_le_lintegral_ball (m + 1) one_pos hM' hp
  obtain ⟨N, hN⟩ := area_ball_le (m + 1) hε 1
  refine ⟨C * N, fun T hT hflat φ hφ hφM F hF ↦ ?_⟩
  set G : Cn (m + 1) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ p)
  have hG : Measurable G := by
    have hFm : Measurable F := hF.continuous.measurable
    have hφm : Measurable φ := hφ.continuous.measurable
    exact ((hFm.norm.mul hφm.neg.exp).pow_const p).ennreal_ofReal
  have hpt (z) : G z ≤ C * ∫⁻ x in ball z 1, G x :=
    hC F φ z hF.differentiableOn hφ.contDiffOn fun x _ v ↦
      (hφM x v).trans (by gcongr; exact le_max_left _ _)
  have := isLocallyFiniteMeasure_area hε hT hflat
  set S : Set (Cn (m + 1) × Cn (m + 1)) := {q | dist q.2 q.1 < 1}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  set H : Cn (m + 1) → Cn (m + 1) → ℝ≥0∞ := fun z x ↦ S.indicator (fun q ↦ G q.2) (z, x)
  have hH : Measurable (Function.uncurry H) := (hG.comp measurable_snd).indicator hS
  have hleft (z) : ∫⁻ x, H z x = ∫⁻ x in ball z 1, G x := by
    rw [← lintegral_indicator measurableSet_ball]
    rfl
  have hright (x) : ∫⁻ z, H z x ∂area T = G x * area T (ball x 1) := by
    rw [← lintegral_indicator_const measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    have h : (z, x) ∈ S ↔ z ∈ ball x 1 := by
      rw [mem_ball, dist_comm]
      rfl
    by_cases hz : z ∈ ball x 1
    · simp only [H, indicator_of_mem (h.2 hz), indicator_of_mem hz]
    · simp only [H, indicator_of_notMem (mt h.1 hz), indicator_of_notMem hz]
  calc ∫⁻ z, G z ∂area T ≤ ∫⁻ z, C * (∫⁻ x, H z x) ∂area T :=
        lintegral_mono fun z ↦ (hpt z).trans_eq (by rw [hleft])
    _ = C * ∫⁻ x, ∫⁻ z, H z x ∂area T := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_lintegral_swap hH.aemeasurable]
    _ ≤ C * ∫⁻ x, G x * N := by
        refine mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
        rw [hright]
        exact mul_le_mul_right (hN T hT hflat x) _
    _ = ↑(C * N) * ∫⁻ x, G x := by
        rw [lintegral_mul_const _ hG, ENNReal.coe_mul, mul_comm (∫⁻ x, G x), mul_assoc]

end FH

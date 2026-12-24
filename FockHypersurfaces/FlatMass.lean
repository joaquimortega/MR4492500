/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Kernel
public import FockHypersurfaces.Division
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The mass of `√-1 ∂∂̄ log |T|` for a uniformly flat hypersurface, and the singularity

See `blueprint/M12_FlatMass.md` (Section 4 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-! ### Defining functions -/

/-- A defining function is not identically zero. -/
theorem IsDefining.exists_ne_zero {T : Cn n → ℂ} (hT : IsDefining T) : ∃ z, T z ≠ 0 := by
  by_contra! h
  refine hT.fderiv_ne_zero 0 (h 0) ?_
  rw [show T = fun _ ↦ 0 from funext h]
  exact fderiv_const_apply 0

/-- A defining function is nonzero almost everywhere. -/
theorem IsDefining.ae_ne_zero {T : Cn n → ℂ} (hT : IsDefining T) : ∀ᵐ z : Cn n, T z ≠ 0 := by
  rw [ae_iff]
  simpa [zeroSet] using volume_zeroSet hT.differentiable hT.exists_ne_zero

/-! ### Helpers -/

/- The next three lemmas are stated for general spaces: elaborating them directly on `Cn n` or
`WithLp 2 (Cn m × ℂ)` makes instance search time out. -/
private lemma hasFDerivAt_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) {f : E → F} {f' : E →L[ℂ] F} {x : E} (h : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ L (f y)) (L.comp f') x :=
  L.hasFDerivAt.comp x h

private lemma exists_fderiv_two_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ B :=
  ((hχ.fderiv_right (m := ∞) le_rfl).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hc.fderiv ℝ).fderiv ℝ)

private lemma hasFDerivAt_clm_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ℓ : E →L[ℂ] F) (w z : E) :
    HasFDerivAt (fun y ↦ ℓ (y - w)) ℓ z := by
  have := ℓ.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℂ) z).sub_const w)
  rwa [ContinuousLinearMap.comp_id] at this

/-- A uniform bound for the Levi form of a test function. -/
private lemma exists_levi_bound {χ : Cn n → ℝ} {U : Set (Cn n)} (hχ : IsTest U χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, |levi χ x v| ≤ B * ‖v‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_fderiv_two_bound hχ.contDiff hχ.hasCompactSupport
  refine ⟨B, (ContinuousLinearMap.opNorm_nonneg _).trans (hB 0), fun x v ↦ ?_⟩
  have key (w : Cn n) : |fderiv ℝ (fderiv ℝ χ) x w w| ≤ B * ‖w‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (fderiv ℝ (fderiv ℝ χ) x w).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ χ) x).le_of_opNorm_le (hB x) w) w
  have hI : ‖I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := key v
  have h3 := key (I • v)
  rw [hI] at h3
  have hB0 : 0 ≤ B * ‖v‖ ^ 2 := (abs_nonneg _).trans h1
  unfold levi
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integral_mul_levi_sum {ι : Type*} {u : Cn n → ℝ} (hu : LocallyIntegrable u)
    (t : Finset ι) {χ : ι → Cn n → ℝ} (hχ : ∀ i, IsTest univ (χ i)) (v : Cn n) :
    IsTest univ (fun x ↦ ∑ i ∈ t, χ i x) ∧
      ∫ x, u x * levi (fun y ↦ ∑ i ∈ t, χ i y) x v = ∑ i ∈ t, ∫ x, u x * levi (χ i) x v := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : IsTest univ (fun _ : Cn n ↦ (0 : ℝ)) :=
      ⟨contDiff_const, HasCompactSupport.zero, subset_univ _⟩
    refine ⟨by simpa using h0, ?_⟩
    have : ∀ x : Cn n, levi (fun _ : Cn n ↦ (0 : ℝ)) x v = 0 := fun x ↦
      levi_eq_zero_of_notMem_tsupport (by simp [tsupport])
    simp [this]
  | insert a t ha ih =>
    obtain ⟨ht, he⟩ := ih
    simp only [Finset.sum_insert ha]
    have hsum : IsTest univ (fun x ↦ χ a x + ∑ i ∈ t, χ i x) :=
      ⟨(hχ a).contDiff.add ht.contDiff, (hχ a).hasCompactSupport.add ht.hasCompactSupport,
        subset_univ _⟩
    refine ⟨hsum, ?_⟩
    rw [← he, ← integral_add (integrable_mul_levi hu (hχ a) v) (integrable_mul_levi hu ht v)]
    congr 1 with x
    rw [levi_add (contDiff_infty.1 (hχ a).contDiff 2).contDiffAt
      (contDiff_infty.1 ht.contDiff 2).contDiffAt, mul_add]

/-- `log |s|` is integrable on discs. -/
private lemma integrableOn_log_norm_complex (R : ℝ) :
    IntegrableOn (fun s : ℂ ↦ Real.log ‖s‖) (ball 0 R) := by
  set e : ℂ ≃ₗᵢ[ℝ] Cn 1 :=
    { (OrthonormalBasis.singleton (Fin 1) ℂ).repr.toLinearEquiv.restrictScalars ℝ with
      norm_map' := (OrthonormalBasis.singleton (Fin 1) ℂ).repr.norm_map }
  have he0 (s : ℂ) : e s 0 = s := by
    change (OrthonormalBasis.singleton (Fin 1) ℂ).repr s 0 = s
    simp
  have hF : Differentiable ℂ (fun z : Cn 1 ↦ z 0) := by fun_prop
  have h0 : ∃ z : Cn 1, z 0 ≠ 0 := ⟨e 1, by rw [he0]; exact one_ne_zero⟩
  have h : IntegrableOn (fun z : Cn 1 ↦ Real.log ‖z 0‖) (ball 0 R) :=
    ((locallyIntegrable_log_norm hF h0).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h' := (e.measurePreserving.integrableOn_comp_preimage
    e.toHomeomorph.measurableEmbedding).2 h
  have hb : e ⁻¹' ball 0 R = ball 0 R := by
    ext x; simp
  rw [hb] at h'
  refine h'.congr_fun (fun s _ ↦ ?_) measurableSet_ball
  simp only [Function.comp_apply, he0]

/-- The integral of `|log |y - γ(x)||` over a polydisc is bounded independently of `γ`. -/
private lemma lintegral_log_graph_le {m : ℕ} {ρ : ℝ} {γ : Cn m → ℂ}
    (hγ : ContinuousOn γ (ball 0 ρ)) (hγρ : ∀ x ∈ ball (0 : Cn m) ρ, ‖γ x‖ ≤ ρ) :
    ∫⁻ q in ball (0 : Cn m) ρ ×ˢ ball (0 : ℂ) ρ,
        ENNReal.ofReal |Real.log ‖q.2 - γ q.1‖| ≤
      volume (ball (0 : Cn m) ρ) *
        ∫⁻ s in ball (0 : ℂ) (2 * ρ), ENNReal.ofReal |Real.log ‖s‖| := by
  set f : ℂ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal |Real.log ‖s‖| with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hc : ContinuousOn (fun q : Cn m × ℂ ↦ q.2 - γ q.1) (ball 0 ρ ×ˢ ball 0 ρ) :=
    continuousOn_snd.sub (hγ.comp continuousOn_fst fun q hq ↦ hq.1)
  have hm : AEMeasurable (fun q : Cn m × ℂ ↦ f (q.2 - γ q.1))
      (volume.restrict (ball 0 ρ ×ˢ ball 0 ρ)) :=
    hfm.comp_aemeasurable (hc.aemeasurable (measurableSet_ball.prod measurableSet_ball))
  rw [Measure.volume_eq_prod] at hm ⊢
  rw [← Measure.prod_restrict] at hm ⊢
  rw [lintegral_prod _ hm, mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx ↦ ?_
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_right_eq_self ((ball (0 : ℂ) (2 * ρ)).indicator f) (γ x)]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ ball (0 : ℂ) ρ
  · have : y - γ x ∈ ball (0 : ℂ) (2 * ρ) := by
      rw [mem_ball_zero_iff] at hy ⊢
      exact (norm_sub_le _ _).trans_lt (by linarith [hγρ x hx])
    rw [indicator_of_mem hy, indicator_of_mem this]
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- If `P = T q` near a zero `z` of `T` and `P` has a nonzero derivative along some line through
`z`, then `q z ≠ 0`. -/
private lemma quotient_ne_zero {T P q : Cn n → ℂ} {z e : Cn n} (hT : DifferentiableAt ℂ T z)
    (hq : DifferentiableAt ℂ q z) (hTz : T z = 0) (he : P =ᶠ[𝓝 z] fun y ↦ T y * q y)
    (hline : HasDerivAt (fun t : ℂ ↦ P (z + t • e)) 1 0) : q z ≠ 0 := by
  intro h
  have hd : fderiv ℂ P z = 0 := by
    rw [he.fderiv_eq, fderiv_fun_mul hT hq, hTz, h]
    ext y
    simp
  have hP : DifferentiableAt ℂ P z := (hT.mul hq).congr_of_eventuallyEq he
  have h2 : HasDerivAt (fun t : ℂ ↦ P (z + t • e)) (fderiv ℂ P z e) 0 := by
    have h3 : HasDerivAt (fun t : ℂ ↦ z + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add z
    have h4 : HasFDerivAt P (fderiv ℂ P z) (z + (0 : ℂ) • e) := by
      rw [zero_smul, add_zero]; exact hP.hasFDerivAt
    exact h4.comp_hasDerivAt 0 h3
  have := hline.unique h2
  rw [hd] at this
  exact one_ne_zero this

/-- Near a point of `W`, `log |T|` differs from `log |y - γ(x)|` by a pluriharmonic function. -/
private lemma integral_log_mul_levi_eq_of_chart {m : ℕ} {T : Cn (m + 1) → ℂ}
    (hT : IsDefining T) {w : Cn (m + 1)} {ρ : ℝ} (G : GraphChart T w ρ) {χ : Cn (m + 1) → ℝ}
    (hχ : IsTest (ball w (ρ / 2)) χ) (v : Cn (m + 1)) :
    ∫ z, Real.log ‖T z‖ * levi χ z v =
      ∫ z, Real.log ‖(G.A.symm (z - w)).snd - G.γ (G.A.symm (z - w)).fst‖ * levi χ z v := by
  set ℓ : Cn (m + 1) →L[ℂ] WithLp 2 (Cn m × ℂ) :=
    G.A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  set Φ : Cn (m + 1) → WithLp 2 (Cn m × ℂ) := fun z ↦ ℓ (z - w) with hΦ
  set P : Cn (m + 1) → ℂ := fun z ↦ (Φ z).snd - G.γ (Φ z).fst with hP
  set U := ball w (ρ / 2) with hU
  have hA (z : Cn (m + 1)) : w + G.A (WithLp.toLp 2 ((Φ z).fst, (Φ z).snd)) = z := by
    change w + G.A (G.A.symm (z - w)) = z
    simp
  have hmem : ∀ z ∈ U, (Φ z).fst ∈ ball (0 : Cn m) ρ ∧ ‖(Φ z).snd‖ < ρ := by
    intro z hz
    rw [hU, mem_ball, dist_eq_norm] at hz
    have hn : ‖Φ z‖ < ρ := by
      change ‖G.A.symm (z - w)‖ < ρ
      rw [LinearIsometryEquiv.norm_map]
      linarith [norm_nonneg (z - w)]
    exact ⟨mem_ball_zero_iff.2 ((WithLp.norm_fst_le _ _).trans_lt hn),
      (WithLp.norm_snd_le _ _).trans_lt hn⟩
  have hzero : ∀ z ∈ U, (z ∈ zeroSet T ↔ P z = 0) := by
    intro z hz
    have h := G.mem_iff _ (hmem z hz).1 _ (hmem z hz).2
    rw [hA] at h
    rw [h, hP, sub_eq_zero]
  have hΦd (z : Cn (m + 1)) : HasFDerivAt Φ ℓ z := hasFDerivAt_clm_sub ℓ w z
  have hfstd (z : Cn (m + 1)) : HasFDerivAt (fun y ↦ (Φ y).fst)
      ((WithLp.fstL 2 ℂ (Cn m) ℂ).comp ℓ) z :=
    hasFDerivAt_clm_comp (WithLp.fstL 2 ℂ (Cn m) ℂ) (hΦd z)
  have hsndd (z : Cn (m + 1)) : HasFDerivAt (fun y ↦ (Φ y).snd)
      ((WithLp.sndL 2 ℂ (Cn m) ℂ).comp ℓ) z :=
    hasFDerivAt_clm_comp (WithLp.sndL 2 ℂ (Cn m) ℂ) (hΦd z)
  have hPd : ∀ z ∈ U, DifferentiableAt ℂ P z := fun z hz ↦
    (hsndd z).differentiableAt.sub <|
      ((G.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmem z hz).1)).comp z
        (hfstd z).differentiableAt)
  obtain ⟨q, hq, hPq⟩ := exists_eq_mul hT isOpen_ball (U := U) (Q := P)
    (fun z hz ↦ (hPd z hz).differentiableWithinAt) fun z hz hzW ↦ (hzero z hz).1 hzW
  have hq0 : ∀ z ∈ U, q z ≠ 0 := by
    intro z hz h
    have hTz : T z = 0 := (hzero z hz).2 (by rw [hPq z hz, h, mul_zero])
    set e : Cn (m + 1) := G.A (WithLp.toLp 2 (0, 1))
    have hℓe : ℓ e = WithLp.toLp 2 (0, 1) := G.A.symm_apply_apply _
    have hline : HasDerivAt (fun t : ℂ ↦ P (z + t • e)) 1 0 := by
      have hΦt (t : ℂ) : Φ (z + t • e) = Φ z + t • WithLp.toLp 2 ((0 : Cn m), (1 : ℂ)) := by
        simp only [hΦ]
        rw [add_sub_right_comm, map_add, map_smul, hℓe]
      have h1 : (fun t : ℂ ↦ P (z + t • e)) = fun t ↦ P z + t := by
        funext t
        simp only [hP, hΦt, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
          WithLp.toLp_fst, WithLp.toLp_snd, smul_zero, add_zero, smul_eq_mul, mul_one]
        ring
      rw [h1]
      exact (hasDerivAt_id 0).const_add _
    exact quotient_ne_zero (hT.differentiable z) (hq.differentiableAt (isOpen_ball.mem_nhds hz)) hTz
      (eventually_of_mem (isOpen_ball.mem_nhds hz) hPq) hline h
  have hTae := hT.ae_ne_zero
  have hlog : LocallyIntegrable (fun z ↦ Real.log ‖T z‖) :=
    locallyIntegrable_log_norm hT.differentiable hT.exists_ne_zero
  have hqh := integral_log_norm_mul_levi_eq_zero isOpen_ball hq hq0 hχ v
  have hae : ∀ᵐ z : Cn (m + 1), Real.log ‖P z‖ * levi χ z v =
      Real.log ‖T z‖ * levi χ z v + Real.log ‖q z‖ * levi χ z v := by
    filter_upwards [hTae] with z hz
    by_cases hzs : z ∈ tsupport χ
    · have hzU := hχ.tsupport_subset hzs
      rw [hPq z hzU, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz)
        (norm_ne_zero_iff.2 (hq0 z hzU)), add_mul]
    · simp [levi_eq_zero_of_notMem_tsupport hzs]
  have hiq : Integrable (fun z ↦ Real.log ‖q z‖ * levi χ z v) := by
    have hcont : ContinuousOn (fun z ↦ Real.log ‖q z‖) (tsupport χ) :=
      ((hq.continuousOn.mono hχ.tsupport_subset).norm).log fun z hz ↦
        norm_ne_zero_iff.2 (hq0 z (hχ.tsupport_subset hz))
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport χ) fun z hz ↦ ?_).1
      ((hcont.mul
        (continuous_levi (contDiff_infty.1 hχ.contDiff 2) v).continuousOn).integrableOn_compact
        hχ.hasCompactSupport)
    by_contra h
    exact hz (by simp [levi_eq_zero_of_notMem_tsupport h])
  change _ = ∫ z, Real.log ‖P z‖ * levi χ z v
  rw [integral_congr_ae hae, integral_add (integrable_mul_levi hlog hχ v) hiq, hqh,
    add_zero]

/-- The mass near a point of `W`, for a fixed test function. -/
private lemma integral_le_near (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Cn (m + 1) → ℂ), IsDefining T → ∀ w, GraphChart T w ρ →
      ∀ χ : Cn (m + 1) → ℝ, IsTest (ball w (ρ / 2)) χ → ∀ v,
      (∀ x, |levi χ x v| ≤ B * ‖v‖ ^ 2) →
      ∫ z, Real.log ‖T z‖ * levi χ z v ≤ C * ‖v‖ ^ 2 := by
  set J : ℝ≥0∞ := volume (ball (0 : Cn m) ρ) *
    ∫⁻ s in ball (0 : ℂ) (2 * ρ), ENNReal.ofReal |Real.log ‖s‖|
  have hJtop : J ≠ ⊤ := by
    refine ENNReal.mul_ne_top measure_ball_lt_top.ne ?_
    have := (integrableOn_log_norm_complex (2 * ρ)).abs.lintegral_lt_top
    exact this.ne
  refine ⟨B * J.toReal, mul_nonneg hB ENNReal.toReal_nonneg, fun T hT w G χ hχ v hb ↦ ?_⟩
  rw [integral_log_mul_levi_eq_of_chart hT G hχ v]
  set P : Cn (m + 1) → ℂ :=
    fun z ↦ (G.A.symm (z - w)).snd - G.γ (G.A.symm (z - w)).fst with hP
  set ψ : Cn m × ℂ → Cn (m + 1) := fun q ↦ w + G.A (WithLp.toLp 2 q)
  set S := ball (0 : Cn m) ρ ×ˢ ball (0 : ℂ) ρ
  have hsub : ball w (ρ / 2) ⊆ ψ '' S := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hn : ‖G.A.symm (z - w)‖ < ρ := by
      rw [LinearIsometryEquiv.norm_map]; linarith [norm_nonneg (z - w)]
    refine ⟨((G.A.symm (z - w)).fst, (G.A.symm (z - w)).snd),
      ⟨mem_ball_zero_iff.2 ((WithLp.norm_fst_le _ _).trans_lt hn),
        mem_ball_zero_iff.2 ((WithLp.norm_snd_le _ _).trans_lt hn)⟩, ?_⟩
    change w + G.A (G.A.symm (z - w)) = z
    simp
  have hPψ (q : Cn m × ℂ) : P (w + G.A (WithLp.toLp 2 q)) = q.2 - G.γ q.1 := by
    simp only [hP, add_sub_cancel_left, G.A.symm_apply_apply, WithLp.toLp_fst,
      WithLp.toLp_snd]
  have hint : ∫⁻ z in ball w (ρ / 2), ENNReal.ofReal |Real.log ‖P z‖| ≤ J := by
    refine (lintegral_mono_set hsub).trans ?_
    rw [← (measurePreserving_coords G.A w).setLIntegral_comp_emb
      (measurableEmbedding_coords G.A w)]
    simp_rw [hPψ]
    refine lintegral_log_graph_le G.differentiableOn.continuousOn fun x hx ↦ ?_
    have := G.norm_le x hx
    rw [mem_ball_zero_iff] at hx
    linarith
  have hfin : ‖∫ z, Real.log ‖P z‖ * levi χ z v‖ₑ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2) * J := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine le_trans ?_ (mul_le_mul_right hint _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ ball w (ρ / 2)
    · rw [indicator_of_mem hz, eNorm_mul, mul_comm, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb z)) _
    · rw [indicator_of_notMem hz,
        levi_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ.tsupport_subset h), mul_zero, eNorm_zero]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJtop) hfin
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.norm_eq_abs] at h
  calc ∫ z, Real.log ‖P z‖ * levi χ z v ≤ B * ‖v‖ ^ 2 * J.toReal := (le_abs_self _).trans h
    _ = B * J.toReal * ‖v‖ ^ 2 := by ring

/-- The mass of a small ball is bounded, uniformly in `T` and the centre. -/
private lemma exists_small_ball_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) {b : Cn n → ℝ}
    (hb : IsTest (ball 0 (ε / 16 / 4)) b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ p v,
      ∫ x, Real.log ‖T x‖ * levi (fun y ↦ b (y - p)) x v ≤ C * ‖v‖ ^ 2 := by
  cases n with
  | zero =>
    refine ⟨0, le_rfl, fun T _ _ p v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv, levi]
  | succ m =>
    set ρ := ε / 16
    have hρ0 : 0 < ρ := by positivity
    obtain ⟨B, hB, hBb⟩ := exists_levi_bound hb
    obtain ⟨C, hC, hnear⟩ := integral_le_near m hρ0 hB
    refine ⟨C, hC, fun T hT hflat p v ↦ ?_⟩
    have ht := hb.comp_sub p
    by_cases hfar : ∀ w ∈ zeroSet T, ρ / 4 ≤ dist p w
    · have h0 : ∀ z ∈ ball p (ρ / 4), T z ≠ 0 := fun z hz h ↦ by
        rw [mem_ball, dist_comm] at hz
        exact (hfar z h).not_gt hz
      rw [integral_log_norm_mul_levi_eq_zero isOpen_ball
        hT.differentiable.differentiableOn h0 ht]
      positivity
    push Not at hfar
    obtain ⟨w, hw, hpw⟩ := hfar
    obtain ⟨G⟩ := nonempty_graphChart hT hflat hw (le_refl ρ)
    refine hnear T hT w G _ ⟨ht.contDiff, ht.hasCompactSupport,
      ht.tsupport_subset.trans (ball_subset_ball' (by linarith))⟩ v fun x ↦ ?_
    rw [levi_comp_sub]
    exact hBb _ _

/-- A smooth function with Levi form `≤ C` exceeds its value by a bounded amount on average. -/
private lemma avg_le_of_levi_le {r₁ r₂ C : ℝ} {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k)
    (hC : 0 ≤ C) {g : Cn n → ℝ} (hg : ContDiff ℝ 2 g) (h : ∀ x v, levi g x v ≤ C * ‖v‖ ^ 2)
    (x : Cn n) : avg k g x ≤ g x * (∫ ζ, k ζ) + C * r₂ ^ 2 * ∫ ζ, k ζ := by
  have hint {f : Cn n → ℝ} (hf : Continuous f) : Integrable (fun ζ ↦ k ζ * f (x + ζ)) :=
    hk.isTest.integrable_mul_comp_add hf x
  set q : Cn n → ℝ := fun y ↦ C * ‖y - x‖ ^ 2 with hq
  have hq2 : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sub_sq x)
  have hm := mul_integral_le_of_levi_nonneg hk.isCircledKernel (u := fun y ↦ (-1) * g y + q y)
    (z := x) ((contDiff_const.mul hg).add hq2).contDiffOn fun y _ v ↦ by
      rw [hq, levi_add_const_mul_norm_sub_sq (contDiffAt_const.mul hg.contDiffAt),
        levi_const_mul _ hg.contDiffAt]
      linarith [h y v]
  simp only [add_comm ((-1) * g _)] at hm
  have hsplit : (∫ ζ, k ζ * (q (x + ζ) + (-1) * g (x + ζ))) =
      (∫ ζ, k ζ * q (x + ζ)) - avg k g x := by
    rw [avg, ← integral_sub (hint hq2.continuous) (hint hg.continuous)]
    congr 1 with ζ
    ring
  have hqx : q x = 0 := by simp [hq]
  have hqle : (∫ ζ, k ζ * q (x + ζ)) ≤ C * r₂ ^ 2 * ∫ ζ, k ζ := by
    rw [← integral_const_mul]
    refine integral_mono (hint hq2.continuous) (hk.isTest.integrable.const_mul _) fun ζ ↦ ?_
    simp only [hq, add_sub_cancel_left]
    by_cases hz : k ζ = 0
    · simp [hz]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hk.mem_Icc ζ).1
    have := hk.norm_lt_of_ne_zero hz
    gcongr
  rw [hsplit, hqx] at hm
  linarith

/-- Averages with two kernels commute. -/
private lemma avg_comm {k₁ k₂ u : Cn n → ℝ} (h₁ : Continuous k₁) (c₁ : HasCompactSupport k₁)
    (h₂ : Continuous k₂) (c₂ : HasCompactSupport k₂) (hum : Measurable u)
    (hu : LocallyIntegrable u) (x : Cn n) : avg k₁ (avg k₂ u) x = avg k₂ (avg k₁ u) x := by
  have hint : Integrable (Function.uncurry fun a b ↦ k₁ a * (k₂ b * u (x + a + b)))
      (volume.prod volume) := by
    set K : Set (Cn n) := (fun p : Cn n × Cn n ↦ x + p.1 + p.2) '' (tsupport k₁ ×ˢ tsupport k₂)
    have hK : IsCompact K := (c₁.prod c₂).image (by fun_prop)
    obtain ⟨M₁, hM₁⟩ := h₁.bounded_above_of_compact_support c₁
    obtain ⟨M₂, hM₂⟩ := h₂.bounded_above_of_compact_support c₂
    have hbig : Integrable (fun p : Cn n × Cn n ↦
        (tsupport k₁).indicator (fun _ ↦ M₁) p.1 * (K.indicator fun y ↦ ‖u y‖) p.2)
        (volume.prod volume) :=
      Integrable.mul_prod
        ((integrableOn_const c₁.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport k₁).measurableSet)
        (IntegrableOn.integrable_indicator (Integrable.norm (hu.integrableOn_isCompact hK))
          hK.measurableSet)
    have hshear := measurePreserving_prod_add (volume : Measure (Cn n)) volume
    have htr : MeasurePreserving (fun p : Cn n × Cn n ↦ (p.1, x + p.1 + p.2))
        (volume.prod volume) (volume.prod volume) := by
      have h3 : MeasurePreserving (fun p : Cn n × Cn n ↦ (p.1, x + p.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_left volume x)
      have h4 := h3.comp hshear
      simpa [Function.comp_def, add_assoc] using h4
    have hcomp := (htr.integrable_comp hbig.aestronglyMeasurable).2 hbig
    refine (hcomp.mul_const M₂).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((h₁.measurable.comp measurable_fst).mul ((h₂.measurable.comp measurable_snd).mul
        (hum.comp ((measurable_const.add measurable_fst).add measurable_snd)))
        ).aestronglyMeasurable
    obtain ⟨a, b⟩ := p
    have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
    have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
    simp only [Function.uncurry_apply_pair, Function.comp_apply]
    have hi1 : 0 ≤ (tsupport k₁).indicator (fun _ ↦ M₁) a :=
      indicator_nonneg (fun _ _ ↦ hM₁0) _
    have hi2 : 0 ≤ K.indicator (fun y ↦ ‖u y‖) (x + a + b) :=
      indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    by_cases ha : k₁ a = 0
    · rw [ha, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hi1 hi2) hM₂0
    by_cases hb : k₂ b = 0
    · rw [hb, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hi1 hi2) hM₂0
    have has : a ∈ tsupport k₁ := subset_tsupport k₁ ha
    have hmem : x + a + b ∈ K := ⟨(a, b), ⟨has, subset_tsupport k₂ hb⟩, rfl⟩
    rw [indicator_of_mem has, indicator_of_mem hmem, norm_mul, norm_mul]
    calc ‖k₁ a‖ * (‖k₂ b‖ * ‖u (x + a + b)‖) ≤ M₁ * (M₂ * ‖u (x + a + b)‖) :=
          mul_le_mul (hM₁ a) (mul_le_mul_of_nonneg_right (hM₂ b) (norm_nonneg _))
            (by positivity) hM₁0
      _ = M₁ * ‖u (x + a + b)‖ * M₂ := by ring
  have h := integral_integral_swap hint
  simp only [avg, ← integral_const_mul]
  refine h.trans ?_
  congr 1 with b
  congr 1 with a
  rw [add_right_comm]
  ring

/-- The mass of the current of integration on `W` in a ball is bounded uniformly in the centre. -/
theorem leviMass_log_le_of_flat (n : ℕ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ z v,
      leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨b, hb⟩ := exists_isCutoff n (r₁ := ε / 16 / 8) (r₂ := ε / 16 / 4)
    (by positivity) (by linarith)
  obtain ⟨C, hC, hsmall⟩ := exists_small_ball_bound n hε hb.isTest
  obtain ⟨t, -, htfin, hcover⟩ := (isCompact_closedBall (0 : Cn n) r).finite_cover_balls
    (e := ε / 16 / 8) (by positivity)
  refine ⟨htfin.toFinset.card * C, by positivity, fun T hT hflat z v ↦ ?_⟩
  have h0 := hT.exists_ne_zero
  have hu := locallyIntegrable_log_norm hT.differentiable h0
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ iSup_le fun h01 ↦ ENNReal.ofReal_le_ofReal ?_
  have hχ' := hχ.to_univ
  have hbp (p : Cn n) : IsTest univ (fun y ↦ b (y - (z + p))) := hb.isTest.comp_sub_univ (z + p)
  obtain ⟨hsum, hsplit⟩ := integral_mul_levi_sum hu htfin.toFinset hbp v
  set g : Cn n → ℝ := fun y ↦ ∑ p ∈ htfin.toFinset, b (y - (z + p)) with hg
  have hdiff : IsTest univ (fun x ↦ g x - χ x) := hsum.sub hχ'
  have hge : ∀ x, 0 ≤ g x - χ x := by
    intro x
    have hg0 : 0 ≤ g x := Finset.sum_nonneg fun p _ ↦ (hb.mem_Icc _).1
    by_cases hx : χ x = 0
    · simpa [hx] using hg0
    have hxz := hχ.tsupport_subset (subset_tsupport χ hx)
    have hx0 : x - z ∈ closedBall (0 : Cn n) r := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hxz).le
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcover hx0)
    have h1 : b (x - (z + p)) = 1 := by
      refine hb.eq_one _ ?_
      rw [mem_closedBall_zero_iff, ← sub_sub, ← dist_eq_norm]
      exact (mem_ball.1 hxp).le
    have : 1 ≤ g x := h1 ▸ Finset.single_le_sum (f := fun p ↦ b (x - (z + p)))
      (fun p _ ↦ (hb.mem_Icc _).1) (htfin.mem_toFinset.2 hp)
    linarith [(h01 x).2]
  have h := integral_log_norm_mul_levi_nonneg hT.differentiable h0 hdiff hge v
  rw [integral_mul_levi_sub hu hsum hχ'] at h
  have hle : ∫ x, Real.log ‖T x‖ * levi g x v ≤ htfin.toFinset.card * C * ‖v‖ ^ 2 := by
    rw [hg, hsplit, mul_assoc, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ hsmall T hT hflat (z + p) v
  linarith

/-- Away from `W`, the difference of `avg k (log |T|)` and `(∫ k) log |T|` is plurisubharmonic, so
it lies below its average against a second cut-off `k'`. -/
private lemma avg_log_sub_le {T : Cn n → ℂ} (hT : IsDefining T) {r₁ r₂ s₁ s₂ : ℝ}
    {k k' : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) (hk' : IsCutoff s₁ s₂ k') {z : Cn n}
    (hne : ∀ x ∈ ball z s₂, T x ≠ 0) :
    (avg k (fun x ↦ Real.log ‖T x‖) z + (-∫ ζ, k ζ) * Real.log ‖T z‖) * ∫ ζ, k' ζ ≤
      avg k' (avg k fun x ↦ Real.log ‖T x‖) z -
        (∫ ζ, k ζ) * avg k' (fun x ↦ Real.log ‖T x‖) z := by
  set K := ∫ ζ, k ζ
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have h0 := hT.exists_ne_zero
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hT.differentiable h0
  have hsm2 : ContDiff ℝ 2 (avg k u) := contDiff_infty.1 (contDiff_avg hk.isTest.to_univ hui) 2
  have han (x : Cn n) : AnalyticAt ℂ T x :=
    hT.differentiable.differentiableOn.analyticAt_of_finiteDimensional univ_mem
  have hu2 : ∀ x ∈ ball z s₂, ContDiffAt ℝ 2 u x := fun x hx ↦
    (((han x).contDiffAt.restrict_scalars ℝ).norm ℂ (hne x hx)).log
      (norm_ne_zero_iff.2 (hne x hx))
  set d : Cn n → ℝ := fun x ↦ avg k u x + (-K) * u x with hd
  have hmean := mul_integral_le_of_levi_nonneg hk'.isCircledKernel (u := d) (z := z)
    (fun x hx ↦ (hsm2.contDiffAt.add (contDiffAt_const.mul (hu2 x hx))).contDiffWithinAt)
    fun x hx v ↦ by
      rw [hd, levi_add hsm2.contDiffAt (contDiffAt_const.mul (hu2 x hx)),
        levi_const_mul _ (hu2 x hx), levi_log_norm_eq_zero (han x) (hne x hx), mul_zero,
        add_zero, levi_avg hk.isTest.to_univ hui]
      exact integral_log_norm_mul_levi_nonneg hT.differentiable h0
        (hk.isTest.comp_sub_univ x) (fun _ ↦ (hk.mem_Icc _).1) v
  have hi1 : Integrable (fun ζ ↦ k' ζ * avg k u (z + ζ)) :=
    hk'.isTest.integrable_mul_comp_add hsm2.continuous z
  have hi2 : Integrable (fun ζ ↦ k' ζ * u (z + ζ)) :=
    hk'.isTest.integrable_mul_comp_add_of_locallyIntegrable hui z
  have hsplit : ∫ ζ, k' ζ * d (z + ζ) = avg k' (avg k u) z - K * avg k' u z := by
    rw [avg, avg, ← integral_const_mul, ← integral_sub hi1 (hi2.const_mul K)]
    congr 1 with ζ
    simp only [hd]
    ring
  rwa [hsplit] at hmean

/-- **Lemma 4.2 (a), (b).** The singularity `s = log |T| - (average of log |T|)` is `≤ 0`, and it is
bounded below at distance `≥ η` from `W`, uniformly. -/
theorem singularity_bounds (n : ℕ) {ε r₁ r₂ η : ℝ} (hε : 0 < ε) (h₁ : 0 < r₁)
    (hη : 0 < η) {k : Cn n → ℝ} (hk : IsCutoff r₁ r₂ k) :
    ∃ C : ℝ, ∀ T : Cn n → ℂ, IsDefining T → IsUniformlyFlat ε T → ∀ z, z ∉ zeroSet T →
      Real.log ‖T z‖ * ∫ ζ, k ζ ≤ avg k (fun x ↦ Real.log ‖T x‖) z ∧
      ((∀ w ∈ zeroSet T, η ≤ dist z w) →
        avg k (fun x ↦ Real.log ‖T x‖) z ≤ Real.log ‖T z‖ * (∫ ζ, k ζ) + C) := by
  set K := ∫ ζ, k ζ
  have hK : 0 < K := hk.integral_pos h₁
  obtain ⟨k', hk'⟩ := exists_isCutoff n (r₁ := η / 8) (r₂ := η / 4) (by positivity)
    (by linarith)
  set K' := ∫ ζ, k' ζ
  have hK' : 0 < K' := hk'.integral_pos (by positivity)
  obtain ⟨Cm, hCm, hmass⟩ := leviMass_log_le_of_flat n hε (η / 4)
  refine ⟨Cm / K' * r₂ ^ 2 * K, fun T hT hflat z hz ↦
    ⟨log_norm_mul_integral_le hT.differentiable hz hk.isCircledKernel, fun hfar ↦ ?_⟩⟩
  have h0 : ∃ z, T z ≠ 0 := ⟨z, hz⟩
  set u : Cn n → ℝ := fun x ↦ Real.log ‖T x‖
  have hui : LocallyIntegrable u := locallyIntegrable_log_norm hT.differentiable h0
  have hum : Measurable u :=
    Real.measurable_log.comp hT.differentiable.continuous.norm.measurable
  have hsm' := contDiff_avg hk'.isTest.to_univ hui
  set C₁ := Cm / K' with hC₁
  have hC₁0 : 0 ≤ C₁ := div_nonneg hCm hK'.le
  -- the average of `u` at the small scale has a bounded Levi form
  set u₁ : Cn n → ℝ := fun x ↦ K'⁻¹ * avg k' u x with hu₁
  have hu₁2 : ContDiff ℝ 2 u₁ := contDiff_infty.1 (contDiff_const.mul hsm') 2
  have hlevi₁ (x v : Cn n) : levi u₁ x v ≤ C₁ * ‖v‖ ^ 2 := by
    have h := (ofReal_levi_avg_log_le hT.differentiable h0 hk' x v).trans (hmass T hT hflat x v)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [hu₁, levi_const_mul _ (contDiff_infty.1 hsm' 2).contDiffAt, inv_mul_eq_div, hC₁,
      div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hK').2 h
  have hsub₁ (x : Cn n) : avg k u₁ x ≤ u₁ x * K + C₁ * r₂ ^ 2 * K :=
    avg_le_of_levi_le hk hC₁0 hu₁2 hlevi₁ x
  have hcomm (x : Cn n) : avg k' (avg k u) x = avg k (avg k' u) x :=
    avg_comm hk'.isTest.contDiff.continuous hk'.isTest.hasCompactSupport
      hk.isTest.contDiff.continuous hk.isTest.hasCompactSupport hum hui x
  have hmain : avg k' (avg k u) z ≤ K * avg k' u z + C₁ * r₂ ^ 2 * K * K' := by
    have h1 : avg k u₁ z = K'⁻¹ * avg k (avg k' u) z := by
      simp only [avg, hu₁]
      rw [← integral_const_mul]
      congr 1 with ζ
      ring
    have h2 := hsub₁ z
    rw [h1, ← hcomm, inv_mul_eq_div, div_le_iff₀ hK'] at h2
    refine h2.trans_eq ?_
    simp only [hu₁]
    field_simp
  have hne : ∀ x ∈ ball z (η / 4), T x ≠ 0 := fun x hx h ↦ by
    rw [mem_ball, dist_comm] at hx
    exact absurd (hfar x h) (by linarith)
  have hmean := avg_log_sub_le hT hk hk' hne
  change avg k u z ≤ u z * K + C₁ * r₂ ^ 2 * K
  have h : (avg k u z + (-K) * u z) * K' ≤ C₁ * r₂ ^ 2 * K * K' := by linarith
  linarith [le_of_mul_le_mul_right h hK']

end FH

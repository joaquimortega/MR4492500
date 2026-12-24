/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Flat
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Division by the defining function

See `blueprint/M09_Division.md`.

## Implementation notes

* The Weierstrass division of Tau Ceti is not prebuilt. Instead, in the coordinates
  `(x, t) = (x, T)` (`exists_chart`), the quotient `Q / t` is the Cauchy integral of
  `Q (x, τ) / τ` (`exists_eq_snd_mul`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-- A function analytic on a polydisc and vanishing on `{t = 0}` is `t` times an analytic
function. -/
theorem exists_eq_snd_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {G : E × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball 0 r)) (h0 : ∀ x ∈ ball (0 : E) r, G (x, 0) = 0) :
    ∃ H : E × ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (r / 2)) ∧
      ∀ p ∈ ball (0 : E × ℂ) (r / 2), G p = p.2 * H p := by
  set R := r / 2 with hR
  have hR0 : 0 < R := half_pos hr
  have hGa : ∀ p ∈ ball (0 : E × ℂ) r, AnalyticAt ℂ G p := fun p hp ↦
    hG.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hp)
  have hmem : ∀ x : E, ‖x‖ < R → ∀ s : ℂ, ‖s‖ ≤ R → (x, s) ∈ ball (0 : E × ℂ) r := by
    intro x hx s hs
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hx.trans (by linarith)) (hs.trans_lt (by linarith))
  set f : (E × ℂ) × ℂ → ℂ := fun q ↦ (q.2 - q.1.2)⁻¹ * (G (q.1.1, q.2) / q.2) with hf
  refine ⟨fun p ↦ (2 * Real.pi * I)⁻¹ * ∮ τ in C(0, R), f (p, τ), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  all_goals
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
  · have han : ∀ τ ∈ sphere (0 : ℂ) |R|, AnalyticAt ℂ f (p, τ) := by
      intro τ hτ
      rw [abs_of_pos hR0, mem_sphere_zero_iff_norm] at hτ
      have hτ0 : τ ≠ 0 := norm_pos_iff.1 (hτ ▸ hR0)
      have hτp : τ - p.2 ≠ 0 := sub_ne_zero.2 fun h ↦ (h ▸ hp.2).ne hτ
      have h1 : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ (q.1.1, q.2)) (p, τ) :=
        (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
      have h2 : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ G (q.1.1, q.2)) (p, τ) :=
        (hGa _ (hmem _ hp.1 _ hτ.le)).comp_of_eq h1 rfl
      exact ((analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)).inv hτp).mul
        (h2.div analyticAt_snd hτ0)
    exact (analyticAt_const.mul
      (TauCeti.analyticAt_circleIntegral han)).differentiableAt.differentiableWithinAt
  · set g : ℂ → ℂ := fun s ↦ G (p.1, s)
    have hgd : DifferentiableOn ℂ g (closedBall 0 R) := fun s hs ↦
      ((hGa _ (hmem _ hp.1 _ (mem_closedBall_zero_iff.1 hs))).differentiableAt.comp s
        (f := fun s : ℂ ↦ (p.1, s)) (by fun_prop)).differentiableWithinAt
    have hg0 : g 0 = 0 := h0 _ (mem_ball_zero_iff.2 (hp.1.trans (by linarith)))
    have hds : DifferentiableOn ℂ (dslope g 0) (closedBall 0 R) :=
      (differentiableOn_dslope (closedBall_mem_nhds 0 hR0)).2 hgd
    have hcauchy := (hds.mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (w := p.2) (mem_ball_zero_iff.2 hp.2)
    have hcongr : (∮ τ in C(0, R), (τ - p.2)⁻¹ • dslope g 0 τ) = ∮ τ in C(0, R), f (p, τ) := by
      refine circleIntegral.integral_congr hR0.le fun τ hτ ↦ ?_
      have hτ0 : τ ≠ 0 := ne_of_mem_sphere hτ hR0.ne'
      simp only [hf, smul_eq_mul]
      rw [dslope_of_ne _ hτ0, slope_def_field, hg0, sub_zero, sub_zero]
    rw [hcongr, smul_eq_mul] at hcauchy
    have h := sub_smul_dslope g 0 p.2
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at h
    change G p = p.2 * ((2 * Real.pi * I)⁻¹ * ∮ τ in C(0, R), f (p, τ))
    rw [hcauchy, h]

/-- Division by `T` near a point of `W`. -/
theorem exists_eq_mul_nhds {T : Cn n → ℂ} (hT : IsDefining T) {U : Set (Cn n)} (hU : IsOpen U)
    {Q : Cn n → ℂ} (hQ : DifferentiableOn ℂ Q U) (h0 : ∀ z ∈ U, z ∈ zeroSet T → Q z = 0)
    {w : Cn n} (hwU : w ∈ U) (hw : w ∈ zeroSet T) :
    ∃ q : Cn n → ℂ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ q z ∧ Q z = T z * q z := by
  have hL := hT.fderiv_ne_zero w hw
  obtain _ | m := n
  · exact absurd (Subsingleton.elim _ _) hL
  obtain ⟨A, -, -, hA1⟩ := exists_adapted hL
  set t : Cn m × ℂ → ℂ := fun p ↦ T (w + A (WithLp.toLp 2 p))
  set φ : Cn m × ℂ → Cn (m + 1) := fun p ↦ w + A (WithLp.toLp 2 p) with hφ
  have ht : Differentiable ℂ t := fun p ↦
    (hasFDerivAt_comp_coords hT.differentiable A w p).differentiableAt
  have hφ0 : φ 0 = w := by simp [hφ]
  have hφd : Differentiable ℂ φ := (coordsCLM A).differentiable.const_add w
  have ht0 : t 0 = 0 := (congrArg T hφ0).trans hw
  have ht1 : fderiv ℂ t 0 (0, 1) ≠ 0 := by
    have h : w + A (WithLp.toLp 2 (0 : Cn m × ℂ)) = w := hφ0
    rwa [fderiv_comp_coords_apply hT.differentiable, h]
  obtain ⟨e, hsrc, he, hsymm⟩ := exists_chart ht ht1
  have he0 : e 0 = 0 := by rw [he, ht0]; rfl
  have htgt : (0 : Cn m × ℂ) ∈ e.target := he0 ▸ e.map_source hsrc
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv hsrc
    rwa [he0] at this
  set V := e.target ∩ e.symm ⁻¹' (φ ⁻¹' U)
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm (hU.preimage hφd.continuous)
  have h0V : (0 : Cn m × ℂ) ∈ V := ⟨htgt, by
    change φ (e.symm 0) ∈ U
    rwa [hsymm0, hφ0]⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo 0 h0V
  have hG : DifferentiableOn ℂ (fun p ↦ Q (φ (e.symm p))) (ball 0 r) := fun p hp ↦
    ((hQ.differentiableAt (hU.mem_nhds (hrV hp).2)).comp p
      ((hφd _).comp p (hsymm.differentiableAt
        (e.open_target.mem_nhds (hrV hp).1)))).differentiableWithinAt
  have hG0 : ∀ x ∈ ball (0 : Cn m) r, Q (φ (e.symm (x, 0))) = 0 := by
    intro x hx
    have hp : (x, (0 : ℂ)) ∈ ball (0 : Cn m × ℂ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.1 hx) (by simpa using hr)
    refine h0 _ (hrV hp).2 ?_
    have h1 := e.right_inv (hrV hp).1
    rw [he] at h1
    exact congrArg Prod.snd h1
  obtain ⟨H, hH, heq⟩ := exists_eq_snd_mul hr hG hG0
  set ψ : Cn (m + 1) → Cn m × ℂ := fun z ↦ WithLp.ofLp (A.symm (z - w)) with hψ
  have hψd : Differentiable ℂ ψ := by
    set N := ((WithLp.prodContinuousLinearEquiv 2 ℂ (Cn m) ℂ) :
        WithLp 2 (Cn m × ℂ) →L[ℂ] Cn m × ℂ).comp
      (A.symm.toContinuousLinearEquiv : Cn (m + 1) →L[ℂ] WithLp 2 (Cn m × ℂ))
    exact N.differentiable.comp (differentiable_id.sub_const w)
  have hφψ (z : Cn (m + 1)) : φ (ψ z) = z := by simp [hφ, hψ]
  have hψw : ψ w = 0 := by simp [hψ]
  have hed : Differentiable ℂ e := by
    rw [show ⇑e = fun p ↦ (p.1, t p) from funext he]
    exact differentiable_fst.prodMk ht
  refine ⟨fun z ↦ H (e (ψ z)), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 w, ψ z ∈ e.source :=
    hψd.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hψw ▸ hsrc))
  have h2 : ∀ᶠ z in 𝓝 w, e (ψ z) ∈ ball (0 : Cn m × ℂ) (r / 2) := by
    refine (hed.continuous.comp hψd.continuous).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds ?_)
    rw [Function.comp_apply, hψw, he0]
    exact mem_ball_self (half_pos hr)
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨(hH.differentiableAt (isOpen_ball.mem_nhds hz2)).comp z ((hed _).comp z (hψd z)), ?_⟩
  have h3 := heq _ hz2
  rw [e.left_inv hz1, hφψ, he] at h3
  have h4 : t (ψ z) = T z := congrArg T (hφψ z)
  rw [h3, h4, ← h4, he]

/-- The complement of `W` is dense at each point of `W`. -/
theorem neBot_nhdsWithin_compl_zeroSet {T : Cn n → ℂ} (hT : IsDefining T) {z : Cn n}
    (hz : z ∈ zeroSet T) : (𝓝[(zeroSet T)ᶜ] z).NeBot := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ T z v ≠ 0 := by
    by_contra! h
    exact hT.fderiv_ne_zero z hz (ContinuousLinearMap.ext h)
  have hline : HasDerivAt (fun s : ℂ ↦ z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have hd : HasDerivAt (fun s : ℂ ↦ T (z + s • v)) (fderiv ℂ T z v) 0 :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := T) (f := fun s : ℂ ↦ z + s • v) 0
      (by rw [zero_smul, add_zero]; exact (hT.differentiable z).hasFDerivAt) hline
  have htend : Tendsto (fun s : ℂ ↦ z + s • v) (𝓝[≠] 0) (𝓝[(zeroSet T)ᶜ] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hd.eventually_ne hv⟩
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.neBot

/-- A holomorphic function which vanishes on `W = {T = 0}` is a multiple of `T`. -/
theorem exists_eq_mul {T : Cn n → ℂ} (hT : IsDefining T) {U : Set (Cn n)} (hU : IsOpen U)
    {Q : Cn n → ℂ} (hQ : DifferentiableOn ℂ Q U) (h0 : ∀ z ∈ U, z ∈ zeroSet T → Q z = 0) :
    ∃ q : Cn n → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, Q z = T z * q z := by
  classical
  have key : ∀ w : Cn n, ∃ q : Cn n → ℂ, w ∈ U → w ∈ zeroSet T →
      ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ q z ∧ Q z = T z * q z := by
    intro w
    by_cases h : w ∈ U ∧ w ∈ zeroSet T
    · obtain ⟨q, hq⟩ := exists_eq_mul_nhds hT hU hQ h0 h.1 h.2
      exact ⟨q, fun _ _ ↦ hq⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose qloc hqloc using key
  set q : Cn n → ℂ := fun z ↦ if T z = 0 then qloc z z else Q z / T z
  have hoff : ∀ z, T z ≠ 0 → q z = Q z / T z := fun z hz ↦ ite_eq_right hz
  have hTc := hT.differentiable.continuous
  refine ⟨q, fun w hwU ↦ DifferentiableAt.differentiableWithinAt ?_, fun z hzU ↦ ?_⟩
  · by_cases hw : T w = 0
    · have hev : q =ᶠ[𝓝 w] qloc w := by
        filter_upwards [(hqloc w hwU hw).eventually_nhds, hU.mem_nhds hwU] with z hz hzU
        by_cases hTz : T z = 0
        · have : (𝓝[(zeroSet T)ᶜ] z).NeBot := neBot_nhdsWithin_compl_zeroSet hT hTz
          have h1 := hqloc z hzU hTz
          have hev : qloc z =ᶠ[𝓝[(zeroSet T)ᶜ] z] qloc w := by
            filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hz,
              self_mem_nhdsWithin] with y hy hy' hyT
            exact mul_left_cancel₀ hyT (hy.2.symm.trans hy'.2)
          have h2 := tendsto_nhds_unique_of_eventuallyEq
            (h1.self_of_nhds.1.continuousAt.mono_left nhdsWithin_le_nhds)
            (hz.self_of_nhds.1.continuousAt.mono_left nhdsWithin_le_nhds) hev
          exact (ite_eq_left hTz).trans h2
        · rw [hoff z hTz, hz.self_of_nhds.2, mul_div_cancel_left₀ _ hTz]
      exact (hqloc w hwU hw).self_of_nhds.1.congr_of_eventuallyEq hev
    · have hev : q =ᶠ[𝓝 w] fun z ↦ Q z / T z :=
        (hTc.continuousAt.eventually_ne hw).mono hoff
      have h1 : DifferentiableAt ℂ (fun z ↦ Q z * (T z)⁻¹) w :=
        (hQ.differentiableAt (hU.mem_nhds hwU)).mul ((hT.differentiable w).inv hw)
      exact h1.congr_of_eventuallyEq (hev.trans (.of_forall fun z ↦ div_eq_mul_inv _ _))
  · by_cases hz : T z = 0
    · rw [hz, zero_mul, h0 z hzU hz]
    · rw [hoff z hz, mul_div_cancel₀ _ hz]

/-- `‖y - c‖⁻²` is not integrable on a disc of `ℂ` centred at `c`. -/
theorem not_integrableOn_norm_sub_rpow (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬IntegrableOn (fun y : ℂ ↦ ‖y - c‖ ^ (-2 : ℝ)) (ball c ρ) := by
  simp only [norm_sub_rev _ c]
  rw [TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball,
    TauCeti.integrableOn_norm_rpow_ball_iff hρ, Complex.finrank_real_complex]
  norm_num

/-- If `|f| ≥ a > 0` and `|h y| ≤ C |y - c|` on a disc of `ℂ` centred at `c`, with `h ≠ 0` off `c`,
then `|f / h|²` is not integrable on the disc. -/
theorem not_integrableOn_norm_div_sq {c : ℂ} {ρ a C : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    {f h : ℂ → ℂ} (hf : ∀ y ∈ ball c ρ, a ≤ ‖f y‖)
    (hh : ∀ y ∈ ball c ρ, y ≠ c → h y ≠ 0 ∧ ‖h y‖ ≤ C * ‖y - c‖) :
    ¬IntegrableOn (fun y ↦ ‖f y / h y‖ ^ 2) (ball c ρ) := by
  intro hint
  refine not_integrableOn_norm_sub_rpow c hρ ?_
  refine (hint.const_mul ((C / a) ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hne : ∀ᵐ y ∂volume.restrict (ball c ρ), y ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with y hy hyb
  obtain ⟨h0, hle⟩ := hh y hyb hy
  have hyc : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖y - c‖⁻¹ ≤ C / a * (‖f y‖ / ‖h y‖) := by
    rw [inv_eq_one_div, div_mul_div_comm,
      div_le_div_iff₀ hyc (mul_pos ha (norm_pos_iff.2 h0)), one_mul]
    calc a * ‖h y‖ ≤ ‖f y‖ * (C * ‖y - c‖) :=
          mul_le_mul (hf y hyb) hle (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _), Real.rpow_two,
    norm_div, ← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- `1 / |T|²` is not integrable near any point of `W` (Lemma 4.2 (c)): a function `u`
continuous at `w ∈ W` with `u / T` square integrable near `w` vanishes at `w`. -/
theorem eq_zero_of_integrableOn {T : Cn n → ℂ} (hT : IsDefining T) {w : Cn n}
    (hw : w ∈ zeroSet T) {u : Cn n → ℂ} (hu : ContinuousAt u w) {r : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun z ↦ ‖u z / T z‖ ^ 2) (ball w r)) : u w = 0 := by
  have hL := hT.fderiv_ne_zero w hw
  obtain _ | m := n
  · exact absurd (Subsingleton.elim _ _) hL
  by_contra huw
  obtain ⟨A, -, -, hA1⟩ := exists_adapted hL
  set t : Cn m × ℂ → ℂ := fun p ↦ T (w + A (WithLp.toLp 2 p))
  set φ : Cn m × ℂ → Cn (m + 1) := fun p ↦ w + A (WithLp.toLp 2 p) with hφ
  have ht : Differentiable ℂ t := fun p ↦
    (hasFDerivAt_comp_coords hT.differentiable A w p).differentiableAt
  have hφ0 : φ 0 = w := by simp [hφ]
  have hφc : Continuous φ := ((coordsCLM A).continuous.const_add w :)
  have ht0 : t (0, 0) = 0 := (congrArg T hφ0).trans hw
  have ht1 : fderiv ℂ t (0, 0) (0, 1) ≠ 0 := by
    have h : w + A (WithLp.toLp 2 ((0 : Cn m), (0 : ℂ))) = w := hφ0
    rwa [fderiv_comp_coords_apply hT.differentiable, h]
  obtain ⟨g, hg0, hg, huniq⟩ := exists_implicit ht ht0 ht1
  obtain ⟨r₂, hr₂, hr₂u⟩ := Metric.eventually_nhds_iff_ball.1 huniq
  rw [Prod.mk_zero_zero] at hr₂u
  -- `t` is Lipschitz near `0`
  obtain ⟨K, s, hs, hK⟩ := (ht.contDiff_of_finiteDimensional
    (n := 1)).contDiffAt.exists_lipschitzOnWith (x := (0 : Cn m × ℂ))
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhds_iff.1 hs
  -- `u` is bounded below near `w`
  set a := ‖u w‖ / 2
  have hapos : 0 < a := half_pos (norm_pos_iff.2 huw)
  have hua : ∀ᶠ p in 𝓝 (0 : Cn m × ℂ), a < ‖u (φ p)‖ ∧ φ p ∈ ball w r := by
    have h1 : Tendsto φ (𝓝 0) (𝓝 w) := hφ0 ▸ hφc.tendsto 0
    exact h1.eventually ((hu.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 huw))).and
      (ball_mem_nhds w hr))
  obtain ⟨r₁, hr₁, hr₁u⟩ := Metric.eventually_nhds_iff_ball.1 hua
  set δ := min (min r₀ r₁) r₂
  have hδ0 : 0 < δ := lt_min (lt_min hr₀ hr₁) hr₂
  have hδ₀ : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hprod : ball (0 : Cn m) δ ×ˢ ball (0 : ℂ) δ = ball (0 : Cn m × ℂ) δ :=
    ball_prod_same _ _ _
  -- transport the integrability to the product
  have hF : IntegrableOn (fun p ↦ ‖u (φ p) / t p‖ ^ 2)
      (ball (0 : Cn m) δ ×ˢ ball (0 : ℂ) δ) := by
    refine (((measurePreserving_coords A w).integrableOn_comp_preimage
      (measurableEmbedding_coords A w)).2 hint).mono_set fun p hp ↦ ?_
    rw [hprod] at hp
    exact (hr₁u p (ball_subset_ball hδ₁ hp)).2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  -- choose a good slice
  have hgc : ContinuousAt g 0 := hg.self_of_nhds.1.continuousAt
  have hsmall : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ ball (0 : Cn m) δ ∧ ‖g x‖ < δ / 2 ∧ t (x, g x) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : Cn m), ‖g x‖ < δ / 2 :=
      hgc.norm.eventually_lt_const (u := δ / 2) (show ‖g 0‖ < δ / 2 by simpa [hg0])
    filter_upwards [ball_mem_nhds (0 : Cn m) hδ0, h1, hg] with x hx hx' hx''
    exact ⟨hx, hx', hx''.2⟩
  obtain ⟨δ', hδ', hδ's⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  have : (ae (volume.restrict (ball (0 : Cn m) δ'))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos volume _ hδ').ne'
  have hsub : ball (0 : Cn m) δ' ⊆ ball 0 δ := fun x hx ↦ (hδ's x hx).1
  obtain ⟨x, hx, hxint⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae_restrict_of_subset hsub hF.prod_right_ae)).exists
  obtain ⟨hxδ, hgx, htx⟩ := hδ's x hx
  have hdisc : ball (g x) (δ / 2) ⊆ ball 0 δ := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith
  have hint' : IntegrableOn (fun y ↦ ‖u (φ (x, y)) / t (x, y)‖ ^ 2) (ball (g x) (δ / 2)) :=
    IntegrableOn.mono_set hxint hdisc
  have hmem : ∀ y ∈ ball (g x) (δ / 2), (x, y) ∈ ball (0 : Cn m × ℂ) δ := fun y hy ↦
    hprod ▸ ⟨hxδ, hdisc hy⟩
  have hgmem : (x, g x) ∈ ball (0 : Cn m × ℂ) δ :=
    hprod ▸ ⟨hxδ, mem_ball_zero_iff.2 (hgx.trans (half_lt_self hδ0))⟩
  refine not_integrableOn_norm_div_sq (C := K + 1) (half_pos hδ0) (a := a) hapos
    (fun y hy ↦ (hr₁u _ (ball_subset_ball hδ₁ (hmem y hy))).1.le) (fun y hy hyc ↦ ⟨?_, ?_⟩) hint'
  · exact fun h0 ↦ hyc (hr₂u _ (ball_subset_ball (min_le_right _ _) (hmem y hy)) h0)
  · have hlip := hK.norm_sub_le (hr₀s (ball_subset_ball hδ₀ (hmem y hy)))
      (hr₀s (ball_subset_ball hδ₀ hgmem))
    have hn : ‖((x, y) : Cn m × ℂ) - (x, g x)‖ = ‖y - g x‖ := by simp [Prod.norm_def]
    rw [htx, sub_zero, hn] at hlip
    exact hlip.trans (by gcongr; linarith)

end FH

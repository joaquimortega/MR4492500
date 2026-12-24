/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.BasicEstimate
import FockHypersurfaces.Hormander.Duality
import TauCeti.Analysis.Complex.Wirtinger.WholeSpace

/-!
# Hörmander's theorem on `ℂⁿ` for smooth strictly plurisubharmonic weights

See `blueprint/M05_Hormander.md`. The proof is split as follows: `Hormander/Weighted` (the measure
`e^{-φ} dV`), `Hormander/Mollify` (the estimate for compactly supported weak forms),
`Hormander/Estimate` (cut-off), `Hormander/Duality` (the weak solution); the regularity of the
solution is proved here.

## Implementation notes

* The space `N` of weakly closed forms is an orthogonal complement in `L²(e^{-φ}; ℂⁿ)`
  (`closedForms`), so that no separate closedness argument is needed.
* For compactly supported forms the equation is mollified without the weight: one mollifies
  `-∑ ∂ⱼβⱼ = b - ∑ (∂ⱼφ) βⱼ`, whose right-hand side is in `L²`. No commutator estimate occurs.
* The weak equation `⟨v, δα⟩ = ⟨g, α⟩` is obtained by Riesz representation after a Hahn–Banach
  extension (`exists_inner_eq_of_bound`, copied from the project MR1655834).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The adjoint of the test form `e^{φ} ψ dz̄ⱼ`. -/
private theorem dbarAdj_single {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {ψ : Cn n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin n) (z : Cn n) :
    dbarAdj φ (Pi.single j fun x ↦ (Real.exp (φ x) : ℂ) * ψ x) z =
      -((Real.exp (φ z) : ℂ) * wirtingerDeriv ψ z (cbasis j)) := by
  have he : HasFDerivAt (fun x ↦ (Real.exp (φ x) : ℂ))
      (ofRealCLM.comp (Real.exp (φ z) • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt.exp)
  have hφc : HasFDerivAt (fun x ↦ (φ x : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hφ.differentiable (by simp) z).hasFDerivAt
  have hm := he.mul (hψ.differentiable (by simp) z).hasFDerivAt
  rw [dbarAdj, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, wirtingerDeriv_apply, wirtingerDeriv_apply, wirtingerDeriv_apply,
      HasFDerivAt.fderiv (f := fun x ↦ (Real.exp (φ x) : ℂ) * ψ x) hm, hφc.fderiv]
    simp
    ring
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp [wirtingerDeriv_apply]
  · simp

private theorem integrable_mul_conjWirtingerDeriv {w χ : Cn n → ℂ} (hw : LocallyIntegrable w)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (v : Cn n) :
    Integrable fun z ↦ w z * conjWirtingerDeriv χ z v :=
  hw.integrable_smul_right_of_hasCompactSupport
    ((contDiff_infty.1 hχ 1).continuous_conjWirtingerDeriv_apply v)
    (hasCompactSupport_conjWirtingerDeriv_apply hχc v)

/-- A smooth solution of `∂̄u₀ = g` differs from a weak solution of the adjoint equation by a
function with `∂̄ = 0` in the sense of distributions. -/
private theorem integral_sub_mul_conjWirtingerDeriv {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} {u₀ v : Cn n → ℂ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hdu : ∀ z, conjWirtingerDeriv u₀ z = g z) (hv : LocallyIntegrable v)
    (hsol : ∀ α : Fin n → Cn n → ℂ, (∀ j, ContDiff ℝ ∞ (α j)) → (∀ j, HasCompactSupport (α j)) →
      ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        ∫ z, (∑ j, g z (cbasis j) * conj (α j z)) * Real.exp (-φ z))
    {χ : Cn n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (j : Fin n) :
    ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z (cbasis j) = 0 := by
  set ψ : Cn n → ℂ := fun x ↦ conj (χ x)
  have hψ : ContDiff ℝ ∞ ψ := conjCLE.contDiff.comp hχ
  have hψc : HasCompactSupport ψ := hχc.comp_left (map_zero _)
  set α : Fin n → Cn n → ℂ := Pi.single j fun x ↦ (Real.exp (φ x) : ℂ) * ψ x with hαdef
  have hexp : ContDiff ℝ ∞ fun x ↦ (Real.exp (φ x) : ℂ) := ofRealCLM.contDiff.comp hφ.exp
  have hα : ∀ i, ContDiff ℝ ∞ (α i) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hαdef, Pi.single_eq_same]; exact hexp.mul hψ
    · rw [hαdef, Pi.single_eq_of_ne hi]; exact contDiff_const
  have hαc : ∀ i, HasCompactSupport (α i) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hαdef, Pi.single_eq_same]; exact hψc.mul_left
    · rw [hαdef, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
  have hconj : ∀ z, conj (wirtingerDeriv ψ z (cbasis j)) =
      conjWirtingerDeriv χ z (cbasis j) := by
    intro z
    have h : HasFDerivAt ψ ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ χ z)) z :=
      conjCLE.hasFDerivAt.comp z (hχ.differentiable (by simp) z).hasFDerivAt
    rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply, h.fderiv]
    simp [map_ofNat]
  have hpt : ∀ (w : Cn n → ℂ) (z : Cn n), w z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
      -(w z * conjWirtingerDeriv χ z (cbasis j)) := by
    intro w z
    have h1 := ofReal_exp_mul_exp_neg (φ z)
    rw [hαdef, dbarAdj_single hφ hψ, map_neg, map_mul, conj_ofReal, hconj]
    linear_combination (-(w z * conjWirtingerDeriv χ z (cbasis j))) * h1
  have hint : ∀ w : Cn n → ℂ, LocallyIntegrable w →
      Integrable fun z ↦ w z * conjWirtingerDeriv χ z (cbasis j) := fun w hw ↦
    integrable_mul_conjWirtingerDeriv hw hχ hχc _
  have h1 := hsol α hα hαc
  have h2 := integral_dbarAdj hφ hα hαc hu₀
  simp only [hdu] at h2
  rw [← h2] at h1
  simp only [hpt] at h1
  rw [integral_neg, integral_neg, neg_inj] at h1
  simp only [sub_mul]
  rw [integral_sub (hint v hv) (hint u₀ hu₀.continuous.locallyIntegrable), h1, sub_self]

/-- **Hörmander's theorem** on `ℂⁿ`, for a smooth weight with `√-1 ∂∂̄φ ≥ c ω`. -/
theorem hormander {φ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ levi φ z v) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : IsClosedForm g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  obtain ⟨v, hv, hbound, hsol⟩ := exists_weak_solution hφ hc hφc hg hint
  obtain ⟨u₀, hu₀, hdu⟩ := exists_contDiff_conjWirtingerDeriv_eq hg.contDiff_apply hg.closed
  have hvloc := locallyIntegrable_of_wMeas hφ.continuous hv
  have hweak : ∀ χ : Cn n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ w,
      ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z w = 0 := by
    intro χ hχ hχc w
    have hsum : ∀ z, (v z - u₀ z) * conjWirtingerDeriv χ z w =
        ∑ j, conj (w j) * ((v z - u₀ z) * conjWirtingerDeriv χ z (cbasis j)) := by
      intro z
      conv_lhs => rw [← sum_smul_single w]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul]
      ring
    have hint : ∀ j, Integrable fun z ↦ (v z - u₀ z) * conjWirtingerDeriv χ z (cbasis j) :=
      fun j ↦ integrable_mul_conjWirtingerDeriv (hvloc.sub hu₀.continuous.locallyIntegrable)
        hχ hχc _
    simp only [hsum]
    rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_sub_mul_conjWirtingerDeriv hφ hu₀ hdu hvloc hsol hχ hχc, mul_zero]
  obtain ⟨H, hH, hae⟩ := exists_differentiable_ae_eq
    (hvloc.sub hu₀.continuous.locallyIntegrable) hweak
  have hHs : ContDiff ℝ ∞ H :=
    (hH.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  have huv : (fun z ↦ u₀ z + H z) =ᵐ[volume] v := by
    filter_upwards [hae] with z hz
    rw [← hz, Pi.sub_apply, add_sub_cancel]
  have hsq : (fun z ↦ ‖u₀ z + H z‖ ^ 2 * Real.exp (-φ z)) =ᵐ[volume]
      fun z ↦ ‖v z‖ ^ 2 * Real.exp (-φ z) := by
    filter_upwards [huv] with z hz
    rw [hz]
  refine ⟨fun z ↦ u₀ z + H z, hu₀.add hHs, fun z ↦ ?_, ?_, ?_⟩
  · have hH0 : conjWirtingerDeriv H z = 0 := (hH z).conjWirtingerDeriv_eq_zero
    change conjWirtingerDeriv (u₀ + H) z = g z
    rw [conjWirtingerDeriv_add (hu₀.differentiable (by simp) z) (hHs.differentiable (by simp) z),
      hdu, hH0, add_zero]
  · exact ((memLp_two_wMeas_iff hφ.continuous hvloc.aestronglyMeasurable).1 hv).congr hsq.symm
  · rwa [integral_congr_ae hsq]

end FH

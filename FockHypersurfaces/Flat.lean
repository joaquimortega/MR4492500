/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Defs
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Uniformly flat hypersurfaces are uniform graphs

See `blueprint/M08_Flat.md` (Proposition 3.2 (A) of the paper).

## Implementation notes

* Unitary coordinates adapted to a linear form (`exists_adapted`) and the holomorphic implicit
  function theorem (`exists_chart`, `exists_implicit`) are shared with `Division`.
* The facts on `W` used in several modules are here: `IsDefining.isClosed_zeroSet`,
  `IsHolomorphicOn.continuousOn` and `IsHolomorphicOn.differentiableAt_comp`.
* The affine coordinates `(x, y) ↦ w + A (x, y)` (`coordsCLM` and the lemmas around it) are
  shared with `Division`, `Area`, `FlatMass` and `LocalExtension`.
* In the count of the zeros, `h (a) = ε - √(ε² - a²)` of the blueprint is replaced by the weaker
  radius `a² / ε`, which follows from the same hourglass estimate.
* The differentiability of `γ` follows directly from the uniqueness of the zero and the implicit
  function theorem; no separate proof of continuity is needed.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

/-! ### The hypersurface and the functions on it -/

section

variable {T f : Cn n → ℂ}

/-- The hypersurface `W = {T = 0}` of a defining function is closed. -/
theorem IsDefining.isClosed_zeroSet (hT : IsDefining T) : IsClosed (zeroSet T) :=
  isClosed_eq hT.differentiable.continuous continuous_const

/-- A holomorphic function on `W` is continuous on `W`. -/
theorem IsHolomorphicOn.continuousOn (hf : IsHolomorphicOn T f) : ContinuousOn f (zeroSet T) := by
  intro w hw
  obtain ⟨F, hF, he⟩ := hf w hw
  refine (hF.continuousAt.continuousWithinAt (s := zeroSet T)).congr_of_eventuallyEq ?_
    (he.self_of_nhds hw).symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with z h1 h2
  exact (h1 h2).symm

/-- A holomorphic function on `W`, composed with a holomorphic map into `W`, is holomorphic. -/
theorem IsHolomorphicOn.differentiableAt_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hf : IsHolomorphicOn T f) {g : E → Cn n} {x : E}
    (hg : DifferentiableAt ℂ g x) (hW : ∀ᶠ y in 𝓝 x, g y ∈ zeroSet T) :
    DifferentiableAt ℂ (fun y ↦ f (g y)) x := by
  obtain ⟨F, hF, hFf⟩ := hf _ hW.self_of_nhds
  refine (hF.differentiableAt.comp x hg).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually hFf, hW] with y hy hyW
  exact (hy hyW).symm

end

/-! ### Local coordinates -/

/-- Unitary coordinates adapted to a nonzero linear form `L`: the last axis is the normal line
`(ker L)ᗮ` and the other ones span `ker L`. -/
theorem exists_adapted {m : ℕ} {L : Cn (m + 1) →L[ℂ] ℂ} (hL : L ≠ 0) :
    ∃ A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1),
      (∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ L.toLinearMap.kerᗮ) ∧
      (∀ x : Cn m, L (A (WithLp.toLp 2 (x, 0))) = 0) ∧ L (A (WithLp.toLp 2 (0, 1))) ≠ 0 := by
  set K := L.toLinearMap.ker with hK
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_of_ne_zero fun h ↦ hL (ContinuousLinearMap.coe_injective h)
  have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin, ← hK] at h1
  have h2 := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have hKm : Module.finrank ℂ K = m := by omega
  have hN : Module.finrank ℂ Kᗮ = 1 := by omega
  let eK : Cn m ≃ₗᵢ[ℂ] K := ((stdOrthonormalBasis ℂ K).reindex (finCongr hKm)).repr.symm
  let eN : ℂ ≃ₗᵢ[ℂ] Kᗮ :=
    (OrthonormalBasis.singleton (Fin 1) ℂ).equiv
      ((stdOrthonormalBasis ℂ Kᗮ).reindex (finCongr hN)) (Equiv.refl _)
  let A := (LinearIsometryEquiv.withLpProdCongr 2 eK eN).trans K.orthogonalDecomposition.symm
  have hA (x : Cn m) (y : ℂ) : A (WithLp.toLp 2 (x, y)) = (eK x : Cn (m + 1)) + eN y := rfl
  have hA0 (y : ℂ) : A (WithLp.toLp 2 (0, y)) = eN y := by simp [hA]
  refine ⟨A, fun y ↦ hA0 y ▸ (eN y).property, fun x ↦ ?_, fun h ↦ ?_⟩
  · have : A (WithLp.toLp 2 (x, 0)) = eK x := by simp [hA]
    rw [this]
    exact (eK x).property
  · rw [hA0] at h
    have h0 : (eN 1 : Cn (m + 1)) = 0 :=
      (Submodule.disjoint_def.1 K.orthogonal_disjoint) _ h (eN 1).property
    have : eN 1 = 0 := Subtype.ext h0
    simp at this

/-- The linear part `(x, y) ↦ A (x, y)` of the affine coordinates `(x, y) ↦ w + A (x, y)`, as a
continuous linear map on the product. -/
def coordsCLM {m : ℕ} (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) : Cn m × ℂ →L[ℂ] Cn (m + 1) :=
  (A.toContinuousLinearEquiv : WithLp 2 (Cn m × ℂ) →L[ℂ] Cn (m + 1)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ (Cn m) ℂ).symm :
      Cn m × ℂ →L[ℂ] WithLp 2 (Cn m × ℂ))

/-- The value of `coordsCLM`. -/
@[simp]
theorem coordsCLM_apply {m : ℕ} (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (p : Cn m × ℂ) :
    coordsCLM A p = A (WithLp.toLp 2 p) :=
  rfl

/-- The origin of the affine coordinates is `w`. -/
theorem add_coords_zero {m : ℕ} (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (w : Cn (m + 1)) :
    w + A (WithLp.toLp 2 ((0 : Cn m), (0 : ℂ))) = w := by
  rw [Prod.mk_zero_zero, WithLp.toLp_zero, map_zero, add_zero]

/-- The affine coordinates preserve Lebesgue measure. -/
theorem measurePreserving_coords {m : ℕ} (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1))
    (w : Cn (m + 1)) : MeasurePreserving (fun p : Cn m × ℂ ↦ w + A (WithLp.toLp 2 p)) :=
  let A' : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℝ] Cn (m + 1) :=
    { A.toLinearEquiv.restrictScalars ℝ with norm_map' := A.norm_map }
  (measurePreserving_add_left volume w).comp
    (A'.measurePreserving.comp (WithLp.volume_preserving_toLp (Cn m) ℂ))

/-- The affine coordinates are a measurable embedding. -/
theorem measurableEmbedding_coords {m : ℕ} (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1))
    (w : Cn (m + 1)) : MeasurableEmbedding (fun p : Cn m × ℂ ↦ w + A (WithLp.toLp 2 p)) :=
  (((WithLp.homeomorphProd 2 (Cn m) ℂ).symm.trans A.toHomeomorph).trans
    (Homeomorph.addLeft w)).measurableEmbedding

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {t : E × ℂ → ℂ}

/-- The local biholomorphism `(x, y) ↦ (x, t (x, y))` at a point where `∂t/∂y ≠ 0`. -/
theorem exists_chart (ht : Differentiable ℂ t) {p₀ : E × ℂ} (h : fderiv ℂ t p₀ (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (E × ℂ) (E × ℂ), p₀ ∈ e.source ∧ (∀ p, e p = (p.1, t p)) ∧
      DifferentiableOn ℂ e.symm e.target := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hC : ContDiff ℂ 1 t := ht.contDiff_of_finiteDimensional
  have key : ∀ p, fderiv ℂ t p (0, 1) ≠ 0 → ∃ D : (E × ℂ) ≃L[ℂ] (E × ℂ),
      HasStrictFDerivAt (fun q ↦ (q.1, t q)) (D : E × ℂ →L[ℂ] E × ℂ) p := by
    intro p hp
    set L := fderiv ℂ t p
    set c := L (0, 1)
    have hsplit (a : E) (b : ℂ) : L (a, b) = L (a, 0) + b * c := by
      have : ((a, b) : E × ℂ) = (a, 0) + b • (0, 1) := by simp
      rw [this, map_add, map_smul, smul_eq_mul]
    let F : E × ℂ →L[ℂ] E × ℂ := (ContinuousLinearMap.fst ℂ E ℂ).prod L
    let G : E × ℂ →L[ℂ] E × ℂ := (ContinuousLinearMap.fst ℂ E ℂ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℂ E ℂ - L.comp ((ContinuousLinearMap.inl ℂ E ℂ).comp
        (ContinuousLinearMap.fst ℂ E ℂ))))
    have h1 : Function.LeftInverse G F := by
      rintro ⟨a, b⟩
      refine Prod.ext rfl ?_
      change c⁻¹ * (L (a, b) - L (a, 0)) = b
      rw [hsplit a b]
      field_simp
      ring
    have h2 : Function.RightInverse G F := by
      rintro ⟨a, b⟩
      refine Prod.ext rfl ?_
      change L (a, c⁻¹ * (b - L (a, 0))) = b
      rw [hsplit]
      field_simp
      ring
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap F G
      (ContinuousLinearMap.ext h2) (ContinuousLinearMap.ext h1), ?_⟩
    exact hasStrictFDerivAt_fst.prodMk (hC.hasStrictFDerivAt one_ne_zero)
  obtain ⟨D, hD⟩ := key p₀ h
  set e := hD.toOpenPartialHomeomorph _
  have hopen : IsOpen {p | fderiv ℂ t p (0, 1) ≠ 0} :=
    isOpen_ne.preimage ((hC.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  refine ⟨e.restrOpen _ hopen, ⟨hD.mem_toOpenPartialHomeomorph_source, h⟩, fun p ↦ rfl,
    fun q hq ↦ ?_⟩
  have hsrc := (e.restrOpen _ hopen).map_target hq
  obtain ⟨D', hD'⟩ := key _ hsrc.2
  exact ((e.restrOpen _ hopen).hasFDerivAt_symm hq hD'.hasFDerivAt).differentiableAt
    |>.differentiableWithinAt

/-- The holomorphic implicit function theorem, solving `t (x, y) = 0` for `y`. -/
theorem exists_implicit (ht : Differentiable ℂ t) {x₀ : E} {y₀ : ℂ} (h0 : t (x₀, y₀) = 0)
    (h : fderiv ℂ t (x₀, y₀) (0, 1) ≠ 0) :
    ∃ g : E → ℂ, g x₀ = y₀ ∧ (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ g x ∧ t (x, g x) = 0) ∧
      ∀ᶠ p in 𝓝 (x₀, y₀), t p = 0 → p.2 = g p.1 := by
  obtain ⟨e, hsrc, he, hsymm⟩ := exists_chart ht h
  have huniq : ∀ p ∈ e.source, t p = 0 → e.symm (p.1, 0) = p := fun p hp h ↦ by
    rw [← h, ← he, e.left_inv hp]
  have he0 : e (x₀, y₀) = (x₀, 0) := by rw [he, h0]
  have htgt : (x₀, (0 : ℂ)) ∈ e.target := he0 ▸ e.map_source hsrc
  refine ⟨fun x ↦ (e.symm (x, 0)).2, congrArg Prod.snd (huniq _ hsrc h0), ?_, ?_⟩
  · have hc : Continuous fun x : E ↦ (x, (0 : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htgt)] with x hx
    refine ⟨?_, ?_⟩
    · exact ((hsymm.differentiableAt (e.open_target.mem_nhds hx)).comp x
        (f := fun x : E ↦ (x, (0 : ℂ))) (by fun_prop)).snd
    · have h1 := e.right_inv hx
      rw [he, Prod.ext_iff] at h1
      have h2 : (x, (e.symm (x, 0)).2) = e.symm (x, 0) := Prod.ext h1.1.symm rfl
      rw [h2]
      exact h1.2
  · filter_upwards [e.open_source.mem_nhds hsrc] with p hp h
    exact (congrArg Prod.snd (huniq p hp h)).symm

end Chart

/-- `T` in the affine coordinates `(x, y) ↦ w + A (x, y)`. -/
theorem hasFDerivAt_comp_coords {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : Differentiable ℂ T)
    (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (w : Cn (m + 1)) (p : Cn m × ℂ) :
    HasFDerivAt (fun q ↦ T (w + A (WithLp.toLp 2 q)))
      ((fderiv ℂ T (w + A (WithLp.toLp 2 p))).comp
        ((A.toContinuousLinearEquiv : WithLp 2 (Cn m × ℂ) →L[ℂ] Cn (m + 1)).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℂ (Cn m) ℂ).symm :
            Cn m × ℂ →L[ℂ] WithLp 2 (Cn m × ℂ)))) p :=
  (hT _).hasFDerivAt.comp p (((coordsCLM A).hasFDerivAt (x := p)).const_add w)

/-- The derivative of `T` in the affine coordinates, applied to a vector. -/
theorem fderiv_comp_coords_apply {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : Differentiable ℂ T)
    (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (w : Cn (m + 1)) (p v : Cn m × ℂ) :
    fderiv ℂ (fun q ↦ T (w + A (WithLp.toLp 2 q))) p v =
      fderiv ℂ T (w + A (WithLp.toLp 2 p)) (A (WithLp.toLp 2 v)) := by
  rw [(hasFDerivAt_comp_coords hT A w p).fderiv]
  rfl

/-! ### Nearest points -/

/-- Every complex tangent vector `v` of `W` at `w` is the velocity of a holomorphic curve in
`W`. -/
private theorem exists_curve_mem_zeroSet {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T)
    {w v : Cn (m + 1)} (hw : w ∈ zeroSet T) (hv : fderiv ℂ T w v = 0) :
    ∃ μ : ℂ → Cn (m + 1), μ 0 = w ∧ HasDerivAt μ v 0 ∧ ∀ᶠ s : ℂ in 𝓝 0, μ s ∈ zeroSet T := by
  obtain ⟨A, -, hA0, hA1⟩ := exists_adapted (hT.fderiv_ne_zero w hw)
  set t : Cn m × ℂ → ℂ := fun q ↦ T (w + A (WithLp.toLp 2 q))
  have hd := hasFDerivAt_comp_coords hT.differentiable A w
  have h00 : w + A (WithLp.toLp 2 ((0 : Cn m), (0 : ℂ))) = w := add_coords_zero A w
  have ht0 : t (0, 0) = 0 := (congrArg T h00).trans hw
  have hdt (a : Cn m) (b : ℂ) :
      fderiv ℂ t (0, 0) (a, b) = fderiv ℂ T w (A (WithLp.toLp 2 (a, b))) := by
    rw [fderiv_comp_coords_apply hT.differentiable, h00]
  obtain ⟨g, hg0, hg, -⟩ := exists_implicit (t := t) (fun p ↦ (hd p).differentiableAt) ht0
    (by rwa [hdt])
  have hgd : DifferentiableAt ℂ g 0 := hg.self_of_nhds.1
  have hdg (a : Cn m) : fderiv ℂ g 0 a = 0 := by
    have h1 : HasFDerivAt (fun x ↦ t (x, g x)) ((fderiv ℂ t (0, 0)).comp
        ((ContinuousLinearMap.id ℂ (Cn m)).prod (fderiv ℂ g 0))) 0 :=
      HasFDerivAt.comp (𝕜 := ℂ) (g := t) (f := fun x ↦ (x, g x)) 0
        (by rw [hg0]; exact (hd (0, 0)).differentiableAt.hasFDerivAt)
        ((hasFDerivAt_id (0 : Cn m)).prodMk hgd.hasFDerivAt)
    have h2 : HasFDerivAt (fun x ↦ t (x, g x)) (0 : Cn m →L[ℂ] ℂ) 0 :=
      (hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq (hg.mono fun x hx ↦ hx.2)
    have h3 := DFunLike.congr_fun (h1.unique h2) a
    change fderiv ℂ t (0, 0) (a, fderiv ℂ g 0 a) = 0 at h3
    have h4 : ((a, fderiv ℂ g 0 a) : Cn m × ℂ) = (a, 0) + fderiv ℂ g 0 a • (0, 1) := by simp
    rw [h4, map_add, map_smul, hdt, hdt, hA0, zero_add, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right hA1
  -- `v` is the image of a vector `(a, 0)` of the tangent space
  set a : Cn m := (A.symm v).fst
  have hva : A (WithLp.toLp 2 (a, 0)) = v := by
    set b : ℂ := (A.symm v).snd
    have h1 : WithLp.toLp 2 (a, b) = A.symm v := rfl
    have h2 : v = A (WithLp.toLp 2 (a, 0)) + b • A (WithLp.toLp 2 (0, 1)) := by
      rw [← map_smul, ← map_add, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      simp [h1]
    have h3 := congrArg (fderiv ℂ T w) h2
    rw [hv, map_add, map_smul, hA0, zero_add, smul_eq_mul] at h3
    have hb : b = 0 := (mul_eq_zero.1 h3.symm).resolve_right hA1
    rw [hb, zero_smul, add_zero] at h2
    exact h2.symm
  have hsa : HasDerivAt (fun s : ℂ ↦ s • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  have hga : HasDerivAt (fun s : ℂ ↦ g (s • a)) 0 0 := by
    have := HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := g) (f := fun s : ℂ ↦ s • a) 0
      (by rw [zero_smul]; exact hgd.hasFDerivAt) hsa
    rwa [hdg] at this
  refine ⟨fun s ↦ w + A (WithLp.toLp 2 (s • a, g (s • a))), by simp only [zero_smul, hg0, h00],
    ?_, ?_⟩
  · rw [← hva]
    exact ((coordsCLM A).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hsa.prodMk hga)).const_add w
  · have : Tendsto (fun s : ℂ ↦ s • a) (𝓝 0) (𝓝 0) := by
      simpa using hsa.continuousAt.tendsto
    exact (this.eventually hg).mono fun s hs ↦ hs.2

/-- If `w` minimises the distance from `z` to `W`, then `z - w` is normal to `W` at `w`. -/
theorem sub_mem_orthogonal_of_forall_dist_le {T : Cn n → ℂ} (hT : IsDefining T) {z w : Cn n}
    (hw : w ∈ zeroSet T) (hmin : ∀ w' ∈ zeroSet T, dist z w ≤ dist z w') :
    z - w ∈ (fderiv ℂ T w).toLinearMap.kerᗮ := by
  obtain _ | m := n
  · exact absurd (Subsingleton.elim _ _) (hT.fderiv_ne_zero w hw)
  have hre : ∀ v : Cn (m + 1), fderiv ℂ T w v = 0 → (inner ℂ (z - w) v).re = 0 := by
    intro v hv
    obtain ⟨μ, hμ0, hμd, hμW⟩ := exists_curve_mem_zeroSet hT hw hv
    have hμ' : HasDerivAt μ v ((0 : ℝ) : ℂ) := by rwa [ofReal_zero]
    have hμr : HasDerivAt (fun r : ℝ ↦ z - μ r) (-v) 0 := by
      have h := HasDerivAt.scomp (0 : ℝ) hμ' (ofRealCLM.hasDerivAt)
      rw [ofRealCLM_apply, ofReal_one, one_smul] at h
      exact h.const_sub z
    have hmin' : IsLocalMin (fun r : ℝ ↦ ‖z - μ r‖ ^ 2) 0 := by
      have : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto 0
      filter_upwards [this.eventually hμW] with r hr
      have := hmin _ hr
      rw [dist_eq_norm, dist_eq_norm] at this
      simp only [ofReal_zero, hμ0]
      gcongr
    have := hmin'.hasDerivAt_eq_zero hμr.norm_sq
    rw [ofReal_zero, hμ0] at this
    have h1 : inner ℝ (z - w) (-v) = (inner ℂ (z - w) (-v)).re := by
      simp only [PiLp.inner_apply, re_sum]
      rfl
    rw [h1, inner_neg_right, neg_re] at this
    linarith
  rw [Submodule.mem_orthogonal']
  intro v hv
  have h1 := hre v hv
  have h2 := hre (I • v) (by rw [map_smul, show fderiv ℂ T w v = 0 from hv, smul_zero])
  rw [inner_smul_right, I_mul_re, neg_eq_zero] at h2
  exact Complex.ext h1 h2

/-- A nearest point of `W` to `w + ν`, with `ν` a short normal vector at `w`, is `w`. -/
theorem eq_of_forall_dist_le_of_normal {T : Cn n → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn n} (hw : w ∈ zeroSet T) {ν : Cn n}
    (hν : ν ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) (hνε : ‖ν‖ < ε) {w' : Cn n}
    (hw' : w' ∈ zeroSet T) (hmin : ∀ u ∈ zeroSet T, dist (w + ν) w' ≤ dist (w + ν) u) :
    w' = w := by
  have hle : ‖w + ν - w'‖ < ε := by
    have := hmin w hw
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    exact this.trans_lt hνε
  exact hε.injective w' hw' w hw _ (sub_mem_orthogonal_of_forall_dist_le hT hw' hmin) ν hν hle hνε
    (add_sub_cancel _ _)

/-- A nearest point of the hypersurface exists. -/
theorem exists_forall_dist_le {T : Cn n → ℂ} (hT : IsDefining T) (hW : (zeroSet T).Nonempty)
    (z : Cn n) : ∃ w ∈ zeroSet T, infDist z (zeroSet T) = dist z w ∧
      ∀ w' ∈ zeroSet T, dist z w ≤ dist z w' := by
  obtain ⟨w, hw, h⟩ := hT.isClosed_zeroSet.exists_infDist_eq_dist hW z
  exact ⟨w, hw, h, fun w' hw' ↦ h ▸ infDist_le_dist_of_mem hw'⟩

/-- The normal discs of a uniformly flat hypersurface: `w` is the only point of `W` at distance
`≤ ‖ν‖` from `w + ν`, for `ν` normal to `W` at `w` with `‖ν‖ < ε`. -/
theorem norm_lt_dist_of_normal {T : Cn n → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn n} (hw : w ∈ zeroSet T) {ν : Cn n}
    (hν : ν ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) (hνε : ‖ν‖ < ε) {w' : Cn n}
    (hw' : w' ∈ zeroSet T) (hne : w' ≠ w) : ‖ν‖ < dist (w + ν) w' := by
  obtain ⟨w₀, hw₀, -, hmin⟩ := exists_forall_dist_le hT ⟨w, hw⟩ (w + ν)
  have h₀ := eq_of_forall_dist_le_of_normal hT hε hw hν hνε hw₀ hmin
  subst h₀
  have hd : dist (w₀ + ν) w₀ = ‖ν‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  by_contra! hcon
  exact hne (eq_of_forall_dist_le_of_normal hT hε hw hν hνε hw'
    fun u hu ↦ (hcon.trans_eq hd.symm).trans (hmin u hu))

/-- **Proposition 3.1.** For `δ ≤ ε` the neighbourhood `N_δ(W)` is, as a set, the disjoint union of
the normal discs of radius `δ`. -/
theorem infDist_lt_iff {T : Cn n → ℂ} (hT : IsDefining T) {ε : ℝ} (hε : IsUniformlyFlat ε T)
    (hW : (zeroSet T).Nonempty) {δ : ℝ} (hδ : δ ≤ ε) (z : Cn n) :
    infDist z (zeroSet T) < δ ↔
      ∃! w, w ∈ zeroSet T ∧ z - w ∈ (fderiv ℂ T w).toLinearMap.kerᗮ ∧ ‖z - w‖ < δ := by
  constructor
  · intro h
    obtain ⟨w, hw, hd, hmin⟩ := exists_forall_dist_le hT hW z
    rw [hd, dist_eq_norm] at h
    have hn := sub_mem_orthogonal_of_forall_dist_le hT hw hmin
    refine ⟨w, ⟨hw, hn, h⟩, fun w' ⟨hw', hn', h'⟩ ↦ ?_⟩
    exact hε.injective w' hw' w hw _ hn' _ hn (h'.trans_le hδ) (h.trans_le hδ)
      (by rw [add_sub_cancel, add_sub_cancel])
  · rintro ⟨w, ⟨hw, -, h⟩, -⟩
    exact (infDist_le_dist_of_mem hw).trans_lt (by rwa [dist_eq_norm])

/-! ### Zeros on the normal lines -/

/-- The hourglass estimate: in adapted coordinates at `w`, the zeros `(x, y)` of `T` with
`‖y‖ < ε` satisfy `‖y‖ ≤ ‖x‖² / ε`. -/
theorem norm_le_of_mem_zeroSet {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T)
    {A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)}
    (hA : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ)
    {x : Cn m} {y : ℂ} (hy : ‖y‖ < ε) (h : w + A (WithLp.toLp 2 (x, y)) ∈ zeroSet T) :
    ‖y‖ ≤ ‖x‖ ^ 2 / ε := by
  have hε0 := hε.pos
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [norm_zero]
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have key : ∀ s ∈ Ioo 0 ε, 2 * s * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro s hs
    set c : ℂ := ((s / ‖y‖ : ℝ) : ℂ) with hc
    set ν := A (WithLp.toLp 2 (0, c * y)) with hν
    have hνs : ‖ν‖ = s := by
      rw [hν, A.norm_map, WithLp.norm_toLp_snd, norm_mul, hc, norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hs.1 hy'), div_mul_cancel₀ _ hy'.ne']
    have hne : w + A (WithLp.toLp 2 (x, y)) ≠ w := by
      intro h0
      rw [add_eq_left, map_eq_zero_iff A A.injective, WithLp.toLp_eq_zero, Prod.mk_eq_zero] at h0
      exact hy0 h0.2
    have h1 := norm_lt_dist_of_normal hT hε hw (hA (c * y)) (hνs.trans_lt hs.2) h hne
    rw [← hν, hνs, dist_add_left, dist_eq_norm, hν, ← map_sub, A.norm_map, ← WithLp.toLp_sub,
      Prod.mk_sub_mk, zero_sub] at h1
    have h2 : ‖c * y - y‖ = |s - ‖y‖| := by
      have h3 : c * y - y = (((s - ‖y‖) / ‖y‖ : ℝ) : ℂ) * y := by
        have hne : (‖y‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hy'.ne'
        rw [hc]
        push_cast
        field_simp
      rw [h3, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_norm,
        div_mul_cancel₀ _ hy'.ne']
    have h4 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (-x, c * y - y))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, h2, sq_abs] at h4
    have h5 : s ^ 2 ≤ ‖x‖ ^ 2 + (s - ‖y‖) ^ 2 := h4 ▸ pow_le_pow_left₀ hs.1.le h1.le 2
    nlinarith
  have hlim : 2 * ε * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hc : Continuous fun s : ℝ ↦ 2 * s * ‖y‖ := by fun_prop
    exact le_of_tendsto (x := 𝓝[<] ε) (hc.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hε0) key)
  rw [le_div_iff₀ hε0]
  nlinarith

/-- Jensen's formula on two circles with no zeros in between: the difference of the averages of
`log ‖f‖` counts the zeros. -/
theorem circleAverage_log_norm_sub_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {h r R : ℝ}
    (hhr : h < r) (h0r : 0 < r) (hrR : r ≤ R) (hz : ∀ y, ‖y‖ ≤ R → f y = 0 → ‖y‖ ≤ h) :
    Real.circleAverage (fun y ↦ Real.log ‖f y‖) 0 R -
        Real.circleAverage (fun y ↦ Real.log ‖f y‖) 0 r =
      (∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u : ℤ) * (Real.log R - Real.log r) := by
  have h0R : 0 < R := h0r.trans_le hrR
  have hmer (s : Set ℂ) : MeromorphicOn f s := fun y _ ↦ (hf.analyticAt y).meromorphicAt
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) r) with hD
  have hDR : ⇑(MeromorphicOn.divisor f (closedBall (0 : ℂ) R)) = D := by
    ext u
    by_cases hu : u ∈ closedBall (0 : ℂ) r
    · rw [hD, MeromorphicOn.divisor_apply (hmer _) hu,
        MeromorphicOn.divisor_apply (hmer _) (closedBall_subset_closedBall hrR hu)]
    rw [hD, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (MeromorphicOn.divisor f _) hu]
    by_cases hu' : u ∈ closedBall (0 : ℂ) R
    · rw [mem_closedBall_zero_iff] at hu hu'
      have : f u ≠ 0 := fun h0 ↦ hu ((hz u hu' h0).trans hhr.le)
      rw [MeromorphicOn.divisor_apply (hmer _) (mem_closedBall_zero_iff.2 hu'),
        (hf.analyticAt u).meromorphicOrderAt_eq,
        (hf.analyticAt u).analyticOrderAt_eq_zero.2 this]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu'
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  set s := hfin.toFinset with hs
  have hsum (g : ℂ → ℝ) : ∑ᶠ u, (D u : ℝ) * g u = ∑ u ∈ s, (D u : ℝ) * g u := by
    refine finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_
    have hu' : D u ≠ 0 := fun h0 ↦ hu (by simp [h0])
    simpa [hs] using hu'
  have hN : ∑ᶠ u, D u = ∑ u ∈ s, D u := finsum_eq_sum_of_support_subset _ (by simp [hs])
  rw [MeromorphicOn.circleAverage_log_norm h0R.ne' (hmer _),
    MeromorphicOn.circleAverage_log_norm h0r.ne' (hmer _), abs_of_pos h0R, abs_of_pos h0r, ← hD,
    hDR, hsum, hsum, hN]
  have hterm : ∑ u ∈ s, (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) + D 0 * Real.log R -
      (∑ u ∈ s, (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) + D 0 * Real.log r) =
      ∑ u ∈ s, (D u : ℝ) * (Real.log R - Real.log r) := by
    have h1 : ∀ u ∈ s, (D u : ℝ) * (Real.log R - Real.log r) =
        (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) - (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) +
        if u = 0 then (D 0 : ℝ) * (Real.log R - Real.log r) else 0 := by
      intro u _
      split_ifs with hu
      · simp [hu]
      · have : ‖0 - u‖⁻¹ ≠ 0 := by simpa using hu
        rw [Real.log_mul h0R.ne' this, Real.log_mul h0r.ne' this]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq']
    split_ifs with h0
    · ring
    · have : D 0 = 0 := by simpa [hs] using h0
      simp [this]
  rw [Int.cast_sum, Finset.sum_mul, ← hterm]
  ring

/-- The number of zeros of `t (x, ·)` in a disc does not depend on `x`, if the zeros stay away
from the boundary. -/
theorem finsum_divisor_eq_of_zeros_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {t : E × ℂ → ℂ} (ht : Differentiable ℂ t) {a h r R : ℝ} (h0 : 0 ≤ h)
    (hhr : h < r) (hrR : r < R)
    (hz : ∀ x ∈ ball (0 : E) a, ∀ y : ℂ, ‖y‖ ≤ R → t (x, y) = 0 → ‖y‖ ≤ h)
    {x x' : E} (hx : x ∈ ball (0 : E) a) (hx' : x' ∈ ball (0 : E) a) :
    ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ t (x, y)) (closedBall 0 r) u =
      ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ t (x', y)) (closedBall 0 r) u := by
  set N : E → ℤ := fun x ↦ ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ t (x, y)) (closedBall 0 r) u
  have h0r : 0 < r := h0.trans_lt hhr
  have hlog : 0 < Real.log R - Real.log r := sub_pos.2 (Real.log_lt_log h0r hrR)
  have hslice (x : E) : Differentiable ℂ fun y ↦ t (x, y) := fun y ↦
    (ht (x, y)).comp y (by fun_prop)
  have hcont (ρ : ℝ) (hρ : h < ρ) (h0ρ : 0 < ρ) (hρR : ρ ≤ R) : ContinuousOn
      (fun x ↦ Real.circleAverage (fun y ↦ Real.log ‖t (x, y)‖) 0 ρ) (ball 0 a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hF : Continuous fun q : ball (0 : E) a × ℝ ↦
        Real.log ‖t (q.1.val, circleMap 0 ρ q.2)‖ := by
      have htc := ht.continuous
      refine Continuous.log (by fun_prop) fun q h0' ↦ ?_
      have hn : ‖circleMap 0 ρ q.2‖ = ρ := by simp [abs_of_pos h0ρ]
      have := hz _ q.1.property _ (hn.trans_le hρR) (norm_eq_zero.1 h0')
      exact absurd (hn ▸ this) (not_le.2 hρ)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ball (0 : E) a) θ ↦ Real.log ‖t (x.val, circleMap 0 ρ θ)‖) hF 0
      (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹
  have hN : ContinuousOn (fun x ↦ (N x : ℝ)) (ball 0 a) := by
    refine (((hcont R (hhr.trans hrR) (h0r.trans hrR) le_rfl).sub
      (hcont r hhr h0r hrR.le)).div_const (Real.log R - Real.log r)).congr fun x hx ↦ ?_
    simp only [Pi.sub_apply]
    rw [circleAverage_log_norm_sub_eq (hslice x) hhr h0r hrR.le (hz x hx),
      mul_div_cancel_right₀ _ hlog.ne']
  have hNc : ContinuousOn N (ball 0 a) :=
    Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 hN
  exact (convex_ball (0 : E) a).isPreconnected.constant hNc hx hx'

/-- A function with exactly one zero, counted with multiplicity, in a disc. -/
theorem exists_simple_zero_of_finsum_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hne : ∃ y ∈ closedBall (0 : ℂ) r, f y ≠ 0)
    (h1 : ∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u = 1) :
    ∃ y ∈ closedBall (0 : ℂ) r, f y = 0 ∧ deriv f y ≠ 0 ∧
      ∀ y' ∈ closedBall (0 : ℂ) r, f y' = 0 → y' = y := by
  have hmer : MeromorphicOn f (closedBall (0 : ℂ) r) := fun y _ ↦ (hf.analyticAt y).meromorphicAt
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) r) with hD
  have han : AnalyticOnNhd ℂ f univ := fun y _ ↦ hf.analyticAt y
  have htop : ∀ u, analyticOrderAt f u ≠ ⊤ := by
    obtain ⟨y, -, hy⟩ := hne
    intro u
    refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ y)
      (mem_univ u) ?_
    rw [(hf.analyticAt y).analyticOrderAt_eq_zero.2 hy]
    exact ENat.zero_ne_top
  have hDu : ∀ u ∈ closedBall (0 : ℂ) r, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.divisor_apply hmer hu, (hf.analyticAt u).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (htop u)]
    rfl
  have hD0 : ∀ u, 0 ≤ D u := fun u ↦
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han.mono (subset_univ _)) u
  have hpos : ∀ u ∈ closedBall (0 : ℂ) r, f u = 0 → 1 ≤ D u := by
    intro u hu h0
    have : analyticOrderNatAt f u ≠ 0 := by
      intro h
      have h2 := Nat.cast_analyticOrderNatAt (htop u)
      rw [h, Nat.cast_zero] at h2
      exact (hf.analyticAt u).analyticOrderAt_ne_zero.2 h0 h2.symm
    rw [hDu u hu]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hle : ∀ u, D u ≤ 1 := fun u ↦ h1 ▸ single_le_finsum u hfin hD0
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra! h
    rw [finsum_eq_zero_of_forall_eq_zero h] at h1
    exact zero_ne_one h1
  have hyr : y ∈ closedBall (0 : ℂ) r := D.supportWithinDomain hy
  have hDy : D y = 1 := by
    have := hD0 y
    have := hle y
    omega
  have hord : analyticOrderNatAt f y = 1 := by exact_mod_cast (hDu y hyr).symm.trans hDy
  have hord' : analyticOrderAt f y = 1 := by
    rw [← Nat.cast_analyticOrderNatAt (htop y), hord, Nat.cast_one]
  have hfy : f y = 0 := (hf.analyticAt y).analyticOrderAt_ne_zero.1 (by simp [hord'])
  refine ⟨y, hyr, hfy, ?_, fun y' hy' h0 ↦ ?_⟩
  · have h2 := (hf.analyticAt y).analyticOrderAt_deriv_add_one
    simp only [hfy, sub_zero] at h2
    rw [hord'] at h2
    have h3 : analyticOrderAt (deriv f) y = 0 := by
      exact (WithTop.add_right_cancel ENat.one_ne_top (h2.trans (zero_add 1).symm))
    exact (hf.analyticAt y).deriv.analyticOrderAt_eq_zero.1 h3
  · by_contra hne'
    have hsum : D y + D y' ≤ ∑ᶠ u, D u := by
      have hs : Function.support D ⊆ (hfin.toFinset ∪ {y, y'} : Finset ℂ) := fun u hu ↦
        Finset.mem_union_left _ (hfin.mem_toFinset.2 hu)
      rw [finsum_eq_sum_of_support_subset D hs, ← Finset.sum_pair (Ne.symm hne')]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ ↦ hD0 u
    have := hpos y' hy' h0
    omega

/-- On the normal line at `w` itself, `T` has exactly one zero, counted with multiplicity, in a
disc of radius `r < ε`. -/
private theorem finsum_divisor_normal_eq_one {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T)
    {ε : ℝ} (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T)
    {A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)}
    (hA : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ)
    (hA1 : fderiv ℂ T w (A (WithLp.toLp 2 (0, 1))) ≠ 0) {r : ℝ} (hr0 : 0 < r) (hrε : r < ε) :
    ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ T (w + A (WithLp.toLp 2 ((0 : Cn m), y))))
      (closedBall 0 r) u = 1 := by
  set t : Cn m × ℂ → ℂ := fun q ↦ T (w + A (WithLp.toLp 2 q))
  change ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ t (0, y)) (closedBall 0 r) u = 1
  have hd := hasFDerivAt_comp_coords hT.differentiable A w
  have hslice : Differentiable ℂ fun y ↦ t (0, y) := fun y ↦
    (hd (0, y)).differentiableAt.comp y (by fun_prop)
  have hmer : MeromorphicOn (fun y ↦ t (0, y)) (closedBall 0 r) := fun y _ ↦
    (hslice.analyticAt y).meromorphicAt
  have h00 : w + A (WithLp.toLp 2 ((0 : Cn m), (0 : ℂ))) = w := add_coords_zero A w
  have ht00 : t (0, 0) = 0 := (congrArg T h00).trans hw
  have hder : HasDerivAt (fun y ↦ t (0, y)) (fderiv ℂ T w (A (WithLp.toLp 2 (0, 1)))) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := t)
      (f := fun y : ℂ ↦ ((0 : Cn m), y)) 0 (hd (0, 0))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    rw [h00] at h
    exact h
  have hu0 : ∀ u, u ≠ 0 → MeromorphicOn.divisor (fun y ↦ t (0, y)) (closedBall 0 r) u = 0 := by
    intro u hu
    by_cases hur : u ∈ closedBall (0 : ℂ) r
    · have hne : t (0, u) ≠ 0 := by
        intro h0
        rw [mem_closedBall_zero_iff] at hur
        have := norm_le_of_mem_zeroSet hT hε hw hA (hur.trans_lt hrε) h0
        rw [norm_zero, zero_pow two_ne_zero, zero_div, norm_le_zero_iff] at this
        exact hu this
      rw [MeromorphicOn.divisor_apply hmer hur, (hslice.analyticAt u).meromorphicOrderAt_eq,
        (hslice.analyticAt u).analyticOrderAt_eq_zero.2 hne]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur
  rw [finsum_eq_single _ 0 hu0, MeromorphicOn.divisor_apply hmer (mem_closedBall_self hr0.le),
    (hslice.analyticAt 0).meromorphicOrderAt_eq,
    (hslice.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ht00 (hder.deriv ▸ hA1)]
  rfl

/-- In adapted coordinates at `w`, each normal line over `‖x‖ < ε` carries exactly one point of `W`
in the disc `‖y‖ < ε`, and it is a simple zero of `T`. -/
theorem exists_unique_zero {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T)
    {A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)}
    (hA : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ)
    (hA1 : fderiv ℂ T w (A (WithLp.toLp 2 (0, 1))) ≠ 0)
    {x : Cn m} (hx : x ∈ ball (0 : Cn m) ε) :
    ∃ y : ℂ, ‖y‖ < ε ∧ T (w + A (WithLp.toLp 2 (x, y))) = 0 ∧
      deriv (fun y ↦ T (w + A (WithLp.toLp 2 (x, y)))) y ≠ 0 ∧
      ∀ y' : ℂ, ‖y'‖ < ε → T (w + A (WithLp.toLp 2 (x, y'))) = 0 → y' = y := by
  set t : Cn m × ℂ → ℂ := fun q ↦ T (w + A (WithLp.toLp 2 q))
  have hd := hasFDerivAt_comp_coords hT.differentiable A w
  have ht : Differentiable ℂ t := fun p ↦ (hd p).differentiableAt
  have hε0 := hε.pos
  rw [mem_ball_zero_iff] at hx
  obtain ⟨a, hxa, haε⟩ := exists_between hx
  have ha0 : 0 < a := (norm_nonneg x).trans_lt hxa
  have hh0 : 0 ≤ a ^ 2 / ε := by positivity
  have hha : a ^ 2 / ε < ε := by
    rw [div_lt_iff₀ hε0]
    nlinarith
  obtain ⟨r, hhr, hrε⟩ := exists_between hha
  obtain ⟨R, hrR, hRε⟩ := exists_between hrε
  have hzero : ∀ x ∈ ball (0 : Cn m) a, ∀ y : ℂ, ‖y‖ < ε → t (x, y) = 0 → ‖y‖ ≤ a ^ 2 / ε := by
    intro x hx y hy h0
    rw [mem_ball_zero_iff] at hx
    refine (norm_le_of_mem_zeroSet hT hε hw hA hy h0).trans ?_
    gcongr
  have hr0 : 0 < r := hh0.trans_lt hhr
  have hmemr : ((r : ℝ) : ℂ) ∈ closedBall (0 : ℂ) r := by simp [abs_of_pos hr0]
  have hner (x : Cn m) (hx : x ∈ ball (0 : Cn m) a) : t (x, (r : ℂ)) ≠ 0 := by
    intro h0
    have := hzero x hx r (by simpa [abs_of_pos hr0]) h0
    rw [norm_real, Real.norm_of_nonneg hr0.le] at this
    exact absurd this (not_le.2 hhr)
  have hslice (x : Cn m) : Differentiable ℂ fun y ↦ t (x, y) := fun y ↦
    (ht (x, y)).comp y (by fun_prop)
  have h0a : (0 : Cn m) ∈ ball (0 : Cn m) a := mem_ball_self ha0
  have hN : ∑ᶠ u, MeromorphicOn.divisor (fun y ↦ t (x, y)) (closedBall 0 r) u = 1 := by
    rw [← finsum_divisor_normal_eq_one hT hε hw hA hA1 hr0 hrε]
    exact finsum_divisor_eq_of_zeros_le ht hh0 hhr hrR
      (fun x hx y hy ↦ hzero x hx y (hy.trans_lt hRε)) (mem_ball_zero_iff.2 hxa) h0a
  obtain ⟨y, hyr, hy0, hdy, huniq⟩ := exists_simple_zero_of_finsum_divisor (hslice x)
    ⟨_, hmemr, hner x (mem_ball_zero_iff.2 hxa)⟩ hN
  refine ⟨y, (mem_closedBall_zero_iff.1 hyr).trans_lt hrε, hy0, hdy, fun y' hy' h0 ↦ ?_⟩
  refine huniq y' (mem_closedBall_zero_iff.2 ?_) h0
  exact (hzero x (mem_ball_zero_iff.2 hxa) y' hy' h0).trans hhr.le

/-- **Proposition 3.2 (A).** In coordinates `(x, y)` centred at `w ∈ W`, with `x` in the tangent
space and `y` normal, `W ∩ {‖x‖ < ε, |y| < ε}` is the graph of a holomorphic function `γ` with
`|γ(x)| ≤ ‖x‖² / ε`. -/
theorem exists_graph {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T) :
    ∃ (A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)) (γ : Cn m → ℂ),
      (∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ) ∧
      DifferentiableOn ℂ γ (ball 0 ε) ∧ (∀ x ∈ ball (0 : Cn m) ε, ‖γ x‖ ≤ ‖x‖ ^ 2 / ε) ∧
      ∀ x ∈ ball (0 : Cn m) ε, ∀ y : ℂ, ‖y‖ < ε →
        (w + A (WithLp.toLp 2 (x, y)) ∈ zeroSet T ↔ y = γ x) := by
  obtain ⟨A, hA, -, hA1⟩ := exists_adapted (hT.fderiv_ne_zero w hw)
  set t : Cn m × ℂ → ℂ := fun q ↦ T (w + A (WithLp.toLp 2 q))
  have ht : Differentiable ℂ t := fun p ↦
    (hasFDerivAt_comp_coords hT.differentiable A w p).differentiableAt
  have key : ∀ x : Cn m, ∃ y : ℂ, x ∈ ball (0 : Cn m) ε → ‖y‖ < ε ∧ t (x, y) = 0 ∧
      deriv (fun y ↦ t (x, y)) y ≠ 0 ∧ ∀ y' : ℂ, ‖y'‖ < ε → t (x, y') = 0 → y' = y := by
    intro x
    by_cases hx : x ∈ ball (0 : Cn m) ε
    · obtain ⟨y, h⟩ := exists_unique_zero hT hε hw hA hA1 hx
      exact ⟨y, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose γ hγ using key
  refine ⟨A, γ, hA, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨hlt, h0, hder, -⟩ := hγ x hx
    have hfd : fderiv ℂ t (x, γ x) (0, 1) ≠ 0 := by
      have h := HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := t) (f := fun y : ℂ ↦ (x, y)) (γ x)
        (ht (x, γ x)).hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
      exact h.deriv ▸ hder
    obtain ⟨g, hg0, hg, -⟩ := exists_implicit ht h0 hfd
    have hgc : ContinuousAt g x := hg.self_of_nhds.1.continuousAt
    have hev : γ =ᶠ[𝓝 x] g := by
      have h1 : ∀ᶠ x' in 𝓝 x, ‖g x'‖ < ε :=
        hgc.norm.eventually_lt_const (u := ε) (show ‖g x‖ < ε by rwa [hg0])
      filter_upwards [hg, h1, isOpen_ball.mem_nhds hx] with x' hx' hlt' hmem
      exact ((hγ x' hmem).2.2.2 _ hlt' hx'.2).symm
    exact (hg.self_of_nhds.1.congr_of_eventuallyEq hev).differentiableWithinAt
  · obtain ⟨hlt, h0, -, -⟩ := hγ x hx
    exact norm_le_of_mem_zeroSet hT hε hw hA hlt h0
  · obtain ⟨-, h0, -, huniq⟩ := hγ x hx
    exact ⟨huniq y hy, fun h ↦ h ▸ h0⟩

/-- A chart of `W = {T = 0}` near `w`, of size `ρ`, in which `W` is the graph of a function with
Lipschitz constant `1`. -/
structure GraphChart {m : ℕ} (T : Cn (m + 1) → ℂ) (w : Cn (m + 1)) (ρ : ℝ) where
  /-- The unitary change of coordinates. -/
  A : WithLp 2 (Cn m × ℂ) ≃ₗᵢ[ℂ] Cn (m + 1)
  /-- The function whose graph is `W`. -/
  γ : Cn m → ℂ
  normal : ∀ y : ℂ, A (WithLp.toLp 2 (0, y)) ∈ (fderiv ℂ T w).toLinearMap.kerᗮ
  differentiableOn : DifferentiableOn ℂ γ (ball 0 ρ)
  norm_le : ∀ x ∈ ball (0 : Cn m) ρ, ‖γ x‖ ≤ ‖x‖ / 4
  lipschitz : ∀ x ∈ ball (0 : Cn m) ρ, ∀ x' ∈ ball (0 : Cn m) ρ, ‖γ x - γ x'‖ ≤ ‖x - x'‖
  mem_iff : ∀ x ∈ ball (0 : Cn m) ρ, ∀ y : ℂ, ‖y‖ < ρ →
    (w + A (WithLp.toLp 2 (x, y)) ∈ zeroSet T ↔ y = γ x)

/-- A uniformly flat hypersurface has a chart of any size `ρ ≤ ε / 16` at each of its points. -/
theorem nonempty_graphChart {m : ℕ} {T : Cn (m + 1) → ℂ} (hT : IsDefining T) {ε : ℝ}
    (hε : IsUniformlyFlat ε T) {w : Cn (m + 1)} (hw : w ∈ zeroSet T) {ρ : ℝ}
    (hρε : ρ ≤ ε / 16) : Nonempty (GraphChart T w ρ) := by
  obtain ⟨A, γ, hA, hγ, hle, hiff⟩ := exists_graph hT hε hw
  have hε0 := hε.pos
  have hρ : ρ ≤ ε := by linarith
  have hsub : ball (0 : Cn m) ρ ⊆ ball 0 ε := ball_subset_ball hρ
  have hsmall : ∀ x ∈ ball (0 : Cn m) (ε / 4), ‖γ x‖ ≤ ε / 16 := by
    intro x hx
    have hx' : x ∈ ball (0 : Cn m) ε := ball_subset_ball (by linarith) hx
    rw [mem_ball_zero_iff] at hx
    refine (hle x hx').trans ?_
    rw [div_le_iff₀ hε0]
    nlinarith [norm_nonneg x]
  have hderiv : ∀ x ∈ ball (0 : Cn m) ρ, ‖fderiv ℂ γ x‖ ≤ 1 := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun v hv ↦ ?_
    have hmem : ∀ s ∈ closedBall (0 : ℂ) (ε * 3 / 16), x + s • v ∈ ball (0 : Cn m) (ε / 4) := by
      intro s hs
      rw [mem_closedBall_zero_iff] at hs
      rw [mem_ball_zero_iff] at hx ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hv, mul_one]
      linarith
    have hγd : ∀ y ∈ ball (0 : Cn m) (ε / 4), DifferentiableAt ℂ γ y := fun y hy ↦
      hγ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))
    have hg : ∀ s ∈ closedBall (0 : ℂ) (ε * 3 / 16),
        DifferentiableAt ℂ (fun s : ℂ ↦ γ (x + s • v)) s := fun s hs ↦
      (hγd _ (hmem s hs)).comp s (f := fun s : ℂ ↦ x + s • v) (by fun_prop)
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0)
      (R := ε * 3 / 16) (C := ε / 16) (f := fun s : ℂ ↦ γ (x + s • v)) (by positivity)
      (DifferentiableOn.diffContOnCl fun s hs ↦
        (hg s (closure_ball_subset_closedBall hs)).differentiableWithinAt)
      (fun s hs ↦ hsmall _ (hmem s (sphere_subset_closedBall hs)))
    have hx4 : x ∈ ball (0 : Cn m) (ε / 4) := ball_subset_ball (by linarith) hx
    have hline : HasDerivAt (fun s : ℂ ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hd : HasDerivAt (fun s : ℂ ↦ γ (x + s • v)) (fderiv ℂ γ x v) 0 :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := γ) (f := fun s : ℂ ↦ x + s • v) 0
        (by rw [zero_smul, add_zero]; exact (hγd x hx4).hasFDerivAt) hline
    rw [hd.deriv] at hest
    refine hest.trans ?_
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨⟨A, γ, hA, hγ.mono hsub, fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_,
    fun x hx y hy ↦ hiff x (hsub hx) y (hy.trans_le hρ)⟩⟩
  · refine (hle x (hsub hx)).trans ?_
    rw [mem_ball_zero_iff] at hx
    rw [div_le_iff₀ hε0]
    nlinarith [norm_nonneg x]
  · have := (convex_ball (0 : Cn m) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hγ.differentiableAt (isOpen_ball.mem_nhds (hsub hy))) hderiv hx' hx
    rwa [one_mul] at this

end FH

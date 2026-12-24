/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.LocalExtension
public import FockHypersurfaces.RegularPair
public import FockHypersurfaces.WeaklyHolomorphic
public import FockHypersurfaces.Division
public import FockHypersurfaces.Patching.Cover

/-!
# Smooth extension with `∂̄F` divisible by `T`

See `blueprint/M15_Patching.md` (Section 5.3 and Lemma 5.3 of the paper).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace FH

variable {n : ℕ}

open TauCeti

/-- The data of the patching construction: a net `s` on `W`, a partition of unity `χ` and local
extensions `E a` of `f` around the points `a` of the net. -/
structure PatchData (T : Cn n → ℂ) (φ : Cn n → ℝ) (f : Cn n → ℂ) (B : Cn n → ℝ)
    (ρ : ℝ) (N : ℕ) (Cχ Ce : ℝ) where
  /-- The centres. -/
  s : Set (Cn n)
  /-- The partition of unity. -/
  χ : Cn n → Cn n → ℝ
  /-- The local extensions. -/
  E : Cn n → Cn n → ℂ
  subset : s ⊆ zeroSet T
  finite : ∀ z R, (s ∩ closedBall z R).Finite
  cover : ∀ w ∈ zeroSet T, ∃ a ∈ s, dist a w < ρ / 8
  card_le : ∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ ρ) → t.card ≤ N
  contDiff_χ : ∀ a, ContDiff ℝ ∞ (χ a)
  χ_eq_zero : ∀ a z, ρ / 2 < dist a z → χ a z = 0
  χ_mem : ∀ a z, χ a z ∈ Icc 0 2
  norm_fderiv_χ : ∀ a ∈ s, ∀ z, ‖fderiv ℝ (χ a) z‖ ≤ Cχ
  sum_χ : ∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ ρ / 2 → a ∈ t) →
    (∃ a ∈ s, dist a z ≤ ρ / 4) → ∑ a ∈ t, χ a z = 1
  differentiableOn_E : ∀ a ∈ s, DifferentiableOn ℂ (E a) (ball a ρ)
  E_eq : ∀ a ∈ s, ∀ z ∈ zeroSet T ∩ ball a ρ, E a z = f z
  norm_E_le : ∀ a ∈ s, ∀ x ∈ ball a ρ, ∀ z, dist a z < 1 → ‖E a x‖ * Real.exp (-φ x) ≤ Ce * B z

namespace PatchData

variable {T : Cn n → ℂ} {φ : Cn n → ℝ} {f : Cn n → ℂ} {B : Cn n → ℝ} {ρ : ℝ} {N : ℕ} {Cχ Ce : ℝ}
  (P : PatchData T φ f B ρ N Cχ Ce)

/-- The centres at distance `≤ R` from `z`. -/
def near (z : Cn n) (R : ℝ) : Finset (Cn n) :=
  (P.finite z R).toFinset

/-- The patched extension. -/
def F (z : Cn n) : ℂ :=
  ∑ a ∈ P.near z (ρ / 2), (P.χ a z : ℂ) * P.E a z

/-- The centres near `z` are those at distance at most `R`. -/
theorem mem_near {z a : Cn n} {R : ℝ} : a ∈ P.near z R ↔ a ∈ P.s ∧ dist a z ≤ R :=
  (P.finite z R).mem_toFinset

/-- The centres near a point are centres. -/
theorem near_subset (z : Cn n) (R : ℝ) : ↑(P.near z R) ⊆ P.s :=
  fun _ ha ↦ (P.mem_near.1 ha).1

private lemma card_near_le (hρ : 0 < ρ) (z : Cn n) : (P.near z (ρ / 2)).card ≤ N :=
  P.card_le z _ (P.near_subset _ _) fun _ ha ↦ (P.mem_near.1 ha).2.trans (by linarith)

private lemma differentiable_ofReal_χ (a : Cn n) : Differentiable ℝ fun y ↦ (P.χ a y : ℂ) :=
  (ofRealCLM.contDiff.comp (P.contDiff_χ a)).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)

/-- `χ_a` vanishes near every point at distance `> ρ / 2` from `a`. -/
private lemma eventually_χ_eq_zero {a x : Cn n} (h : ρ / 2 < dist a x) :
    ∀ᶠ u in 𝓝 x, P.χ a u = 0 :=
  ((continuous_const.dist continuous_id).continuousAt.eventually_const_lt h).mono
    fun u hu ↦ P.χ_eq_zero a u hu

/-- The derivative `∂̄χ_a` is bounded by the bound of the derivative of `χ_a`. -/
theorem norm_dbar_χ_le {a : Cn n} (ha : a ∈ P.s) (hCχ : 0 ≤ Cχ) (x : Cn n) :
    ‖conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x‖ ≤ Cχ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hCχ fun v ↦
    (norm_conjWirtingerDeriv_apply_le _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have h : HasFDerivAt (fun y ↦ (P.χ a y : ℂ)) (ofRealCLM.comp (fderiv ℝ (P.χ a) x)) x :=
    ofRealCLM.hasFDerivAt.comp x ((P.contDiff_χ a).differentiable (by simp) x).hasFDerivAt
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hCχ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real]
  exact (fderiv ℝ (P.χ a) x).le_of_opNorm_le (P.norm_fderiv_χ a ha x) u

/-- `∂̄χ_a` vanishes at distance `> ρ / 2` from `a`. -/
theorem dbar_χ_eq_zero {a x : Cn n} (h : ρ / 2 < dist a x) :
    conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x = 0 := by
  have h0 : (fun y ↦ (P.χ a y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    (P.eventually_χ_eq_zero h).mono fun u hu ↦ by simp [hu]
  rw [h0.conjWirtingerDeriv_eq]
  exact (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero

/-- The sum defining `F` may be taken over any set of centres containing the near ones. -/
theorem F_eq_sum {x : Cn n} {t : Finset (Cn n)} (ht : ↑t ⊆ P.s)
    (h : ∀ a ∈ P.s, dist a x ≤ ρ / 2 → a ∈ t) : P.F x = ∑ a ∈ t, (P.χ a x : ℂ) * P.E a x := by
  refine sum_eq_sum_of_forall_ne_zero (P.near_subset _ _) ht fun a ha hne ↦ ?_
  have hax : dist a x ≤ ρ / 2 := not_lt.1 fun hlt ↦ hne (by simp [P.χ_eq_zero a x hlt])
  exact ⟨P.mem_near.2 ⟨ha, hax⟩, h a ha hax⟩

/-- Near a point, `F` is a sum over a fixed finite set of centres. -/
private lemma eventuallyEq_F (hρ : 0 < ρ) (x : Cn n) :
    P.F =ᶠ[𝓝 x] fun y ↦ ∑ a ∈ P.near x ρ, (P.χ a y : ℂ) * P.E a y := by
  filter_upwards [ball_mem_nhds x (half_pos hρ)] with y hy
  refine P.F_eq_sum (P.near_subset _ _) fun a ha hay ↦ P.mem_near.2 ⟨ha, ?_⟩
  linarith [dist_triangle a y x, mem_ball.1 hy]

/-- The patched extension is smooth. -/
theorem contDiff_F (hρ : 0 < ρ) : ContDiff ℝ ∞ P.F := by
  have hterm (a : Cn n) (ha : a ∈ P.s) : ContDiff ℝ ∞ fun x ↦ (P.χ a x : ℂ) * P.E a x := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : dist x a < ρ
    · have hE : ContDiffOn ℝ ∞ (P.E a) (ball a ρ) :=
        ((P.differentiableOn_E a ha).contDiffOn_of_finiteDimensional isOpen_ball).restrict_scalars ℝ
      exact (ofRealCLM.contDiff.comp (P.contDiff_χ a)).contDiffAt.mul
        (hE.contDiffAt (isOpen_ball.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      have hx' : ρ / 2 < dist a x := by rw [dist_comm]; linarith [not_lt.1 hx]
      exact (P.eventually_χ_eq_zero hx').mono fun y hy ↦ by simp [hy]
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  exact (ContDiff.sum fun a ha ↦ hterm a (P.near_subset _ _ ha)).contDiffAt.congr_of_eventuallyEq
    (P.eventuallyEq_F hρ x)

/-- `∂̄F = ∑ E_a ∂̄χ_a`, since the local extensions are holomorphic. -/
theorem dbar_F (hρ : 0 < ρ) {x : Cn n} {t : Finset (Cn n)} (ht : ↑t ⊆ P.s)
    (h : ∀ a ∈ P.s, dist a x < ρ → a ∈ t) :
    conjWirtingerDeriv P.F x = ∑ a ∈ t, P.E a x • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x := by
  have hfar (a : Cn n) (y : Cn n) (hy : ρ / 2 < dist a y) :
      (fun u ↦ (P.χ a u : ℂ) * P.E a u) =ᶠ[𝓝 y] fun _ ↦ 0 :=
    (P.eventually_χ_eq_zero hy).mono fun u hu ↦ by simp [hu]
  have hterm (a : Cn n) (ha : a ∈ P.s) :
      DifferentiableAt ℝ (fun y ↦ (P.χ a y : ℂ) * P.E a y) x ∧
      conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ) * P.E a y) x =
        P.E a x • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x := by
    by_cases hx : dist x a < ρ
    · have hE : DifferentiableAt ℂ (P.E a) x :=
        (P.differentiableOn_E a ha).differentiableAt (isOpen_ball.mem_nhds hx)
      have hER := hE.restrictScalars ℝ
      refine ⟨(P.differentiable_ofReal_χ a x).mul hER, ContinuousLinearMap.ext fun v ↦ ?_⟩
      have := conjWirtingerDeriv_smul_apply (P.differentiable_ofReal_χ a x) hER v
      simp only [smul_eq_mul] at this
      rw [this, hE.conjWirtingerDeriv_eq_zero]
      simp [mul_comm]
    · have hx' : ρ / 2 < dist a x := by rw [dist_comm]; linarith [not_lt.1 hx]
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (hfar a x hx'), ?_⟩
      rw [(hfar a x hx').conjWirtingerDeriv_eq, P.dbar_χ_eq_zero hx', smul_zero]
      exact (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero
  have hsub := P.near_subset x ρ
  rw [(P.eventuallyEq_F hρ x).conjWirtingerDeriv_eq,
    conjWirtingerDeriv_fun_sum fun a ha ↦ (hterm a (hsub ha)).1,
    Finset.sum_congr rfl fun a ha ↦ (hterm a (hsub ha)).2]
  refine sum_eq_sum_of_forall_ne_zero hsub ht fun a ha hne ↦ ?_
  have hax : dist a x ≤ ρ / 2 :=
    not_lt.1 fun hlt ↦ hne (by rw [P.dbar_χ_eq_zero hlt, smul_zero])
  exact ⟨P.mem_near.2 ⟨ha, hax.trans (by linarith)⟩, h a ha (hax.trans_lt (by linarith))⟩

/-- Only the centres at distance `≤ ρ / 2` from `x` contribute to `∂̄F x`. -/
private lemma dbar_F_eq_sum (hρ : 0 < ρ) {x : Cn n} {t : Finset (Cn n)} (ht : ↑t ⊆ P.s)
    (h : ∀ a ∈ P.s, dist a x ≤ ρ / 2 → a ∈ t) :
    conjWirtingerDeriv P.F x = ∑ a ∈ t, P.E a x • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x := by
  rw [P.dbar_F hρ (P.near_subset x ρ) fun a ha h ↦ P.mem_near.2 ⟨ha, h.le⟩]
  refine sum_eq_sum_of_forall_ne_zero (P.near_subset x ρ) ht fun a ha hne ↦ ?_
  have hax : dist a x ≤ ρ / 2 :=
    not_lt.1 fun hlt ↦ hne (by rw [P.dbar_χ_eq_zero hlt, smul_zero])
  exact ⟨P.mem_near.2 ⟨ha, hax.trans (by linarith)⟩, h a ha hax⟩

/-- `F = f` on `W`. -/
theorem F_eq (hρ : 0 < ρ) {z : Cn n} (hz : z ∈ zeroSet T) : P.F z = f z := by
  obtain ⟨a, ha, haz⟩ := P.cover z hz
  have hsub := P.near_subset z (ρ / 2)
  have h1 : ∑ b ∈ P.near z (ρ / 2), P.χ b z = 1 :=
    P.sum_χ z _ hsub (fun b hb h ↦ P.mem_near.2 ⟨hb, h⟩) ⟨a, ha, haz.le.trans (by linarith)⟩
  have h2 : P.F z = ∑ b ∈ P.near z (ρ / 2), (P.χ b z : ℂ) * f z := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbz := (P.mem_near.1 hb).2
    rw [P.E_eq b (hsub hb) z ⟨hz, by rw [mem_ball, dist_comm]; linarith⟩]
  rw [h2, ← Finset.sum_mul, ← ofReal_sum, h1, ofReal_one, one_mul]

/-- A sum of at most `N` terms bounded by `K` after multiplication by `w ≥ 0`. -/
private lemma norm_sum_mul_le {ι E : Type*} [SeminormedAddCommGroup E] {t : Finset ι} {u : ι → E}
    {w K : ℝ} {N : ℕ} (hw : 0 ≤ w) (hK : 0 ≤ K) (ht : t.card ≤ N) (h : ∀ a ∈ t, ‖u a‖ * w ≤ K) :
    ‖∑ a ∈ t, u a‖ * w ≤ N * K := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) hK

/-- The weighted bound of the patched extension. -/
theorem norm_F_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hCe : 0 ≤ Ce) (hB : ∀ z, 0 ≤ B z) (z : Cn n) :
    ‖P.F z‖ * Real.exp (-φ z) ≤ 2 * N * Ce * B z := by
  have h1 (a : Cn n) (ha : a ∈ P.near z (ρ / 2)) :
      ‖(P.χ a z : ℂ) * P.E a z‖ * Real.exp (-φ z) ≤ 2 * (Ce * B z) := by
    have haz := (P.mem_near.1 ha).2
    rw [norm_mul, norm_real, Real.norm_of_nonneg (P.χ_mem a z).1, mul_assoc]
    refine mul_le_mul (P.χ_mem a z).2 (P.norm_E_le a (P.near_subset _ _ ha) z ?_ z ?_)
      (by positivity) zero_le_two
    · rw [mem_ball, dist_comm]; linarith
    · linarith
  refine (norm_sum_mul_le (Real.exp_pos _).le (mul_nonneg zero_le_two (mul_nonneg hCe (hB z)))
    (P.card_near_le hρ z) h1).trans_eq (by ring)

/-- The weighted bound of `∂̄F`. -/
theorem norm_dbar_F_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hCe : 0 ≤ Ce) (hCχ : 0 ≤ Cχ)
    (hB : ∀ z, 0 ≤ B z) (z : Cn n) :
    ‖conjWirtingerDeriv P.F z‖ * Real.exp (-φ z) ≤ N * Cχ * Ce * B z := by
  have h1 (a : Cn n) (ha : a ∈ P.near z (ρ / 2)) :
      ‖P.E a z • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) z‖ * Real.exp (-φ z)
        ≤ Cχ * (Ce * B z) := by
    have haz := (P.mem_near.1 ha).2
    have has := P.near_subset _ _ ha
    have hE := P.norm_E_le a has z (by rw [mem_ball, dist_comm]; linarith) z (by linarith)
    rw [norm_smul, mul_right_comm, mul_comm Cχ]
    exact mul_le_mul hE (P.norm_dbar_χ_le has hCχ z) (norm_nonneg _) (mul_nonneg hCe (hB z))
  rw [P.dbar_F_eq_sum hρ (P.near_subset z (ρ / 2)) fun a ha h ↦ P.mem_near.2 ⟨ha, h⟩]
  refine (norm_sum_mul_le (Real.exp_pos _).le (mul_nonneg hCχ (mul_nonneg hCe (hB z)))
    (P.card_near_le hρ z) h1).trans_eq (by ring)

/-- On `B(w, ρ/8)`, `w ∈ W`, the form `∂̄F` is `T` times `∑ q_a ∂̄χ_a`, where the holomorphic
`q_a` are the quotients by `T` of differences of local extensions. -/
theorem exists_local_division (hρ : 0 < ρ) (hT : IsDefining T) {w : Cn n} (hw : w ∈ zeroSet T) :
    ∃ (t : Finset (Cn n)) (j : Cn n) (q : Cn n → Cn n → ℂ), ↑t ⊆ P.s ∧ j ∈ P.s ∧
      dist j w < ρ / 8 ∧ (∀ a ∈ t, dist a w < 5 * ρ / 8) ∧
      (∀ a ∈ t, DifferentiableOn ℂ (q a) (ball w (ρ / 4))) ∧
      (∀ a ∈ t, ∀ x ∈ ball w (ρ / 4), P.E a x - P.E j x = T x * q a x) ∧
      ∀ x ∈ ball w (ρ / 8), conjWirtingerDeriv P.F x =
        T x • ∑ a ∈ t, q a x • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x := by
  obtain ⟨j, hj, hjw⟩ := P.cover w hw
  set t : Finset (Cn n) := (P.near w ρ).filter fun a ↦ dist a w < 5 * ρ / 8 with htdef
  have ht (a : Cn n) (ha : a ∈ t) : a ∈ P.s ∧ dist a w < 5 * ρ / 8 := by
    rw [htdef, Finset.mem_filter] at ha
    exact ⟨P.near_subset _ _ ha.1, ha.2⟩
  have hball (a : Cn n) (ha : dist a w < 5 * ρ / 8) : ball w (ρ / 4) ⊆ ball a ρ := by
    refine ball_subset_ball' ?_
    rw [dist_comm]
    linarith
  have hjw' : dist j w < 5 * ρ / 8 := hjw.trans (by linarith)
  have key : ∀ a : Cn n, ∃ q : Cn n → ℂ, a ∈ t → DifferentiableOn ℂ q (ball w (ρ / 4)) ∧
      ∀ x ∈ ball w (ρ / 4), P.E a x - P.E j x = T x * q x := by
    intro a
    by_cases ha : a ∈ t
    · have h1 := hball a (ht a ha).2
      have h2 := hball j hjw'
      obtain ⟨q, hq, h⟩ := exists_eq_mul hT (isOpen_ball (x := w) (ε := ρ / 4))
        (Q := fun x ↦ P.E a x - P.E j x)
        (((P.differentiableOn_E a (ht a ha).1).mono h1).sub
          ((P.differentiableOn_E j hj).mono h2)) fun x hx hxW ↦ by
          rw [P.E_eq a (ht a ha).1 x ⟨hxW, h1 hx⟩, P.E_eq j hj x ⟨hxW, h2 hx⟩, sub_self]
      exact ⟨q, fun _ ↦ ⟨hq, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose q hq using key
  refine ⟨t, j, q, fun a ha ↦ (ht a ha).1, hj, hjw, fun a ha ↦ (ht a ha).2,
    fun a ha ↦ (hq a ha).1, fun a ha ↦ (hq a ha).2, fun x hx ↦ ?_⟩
  rw [mem_ball] at hx
  have hmem (y : Cn n) (hy : dist y w < ρ / 8) (a : Cn n) (ha : a ∈ P.s)
      (hay : dist a y ≤ ρ / 2) : a ∈ t := by
    have h := dist_triangle a y w
    rw [htdef, Finset.mem_filter]
    exact ⟨P.mem_near.2 ⟨ha, by linarith⟩, by linarith⟩
  have htsub : ↑t ⊆ P.s := fun a ha ↦ (ht a ha).1
  -- `∑ ∂̄χ_a = 0` near `x`, because `∑ χ_a = 1` there
  have hsum : ∑ a ∈ t, conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x = 0 := by
    have h1 : (fun y ↦ ∑ a ∈ t, (P.χ a y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hx : x ∈ ball w (ρ / 8))] with y hy
      rw [mem_ball] at hy
      rw [← ofReal_sum, P.sum_χ y t htsub (hmem y hy), ofReal_one]
      have h := dist_triangle j w y
      rw [dist_comm w y] at h
      exact ⟨j, hj, by linarith⟩
    rw [← conjWirtingerDeriv_fun_sum (s := t) (g := fun a y ↦ (P.χ a y : ℂ)) (x := x),
      h1.conjWirtingerDeriv_eq]
    · exact (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero
    · exact fun a _ ↦ P.differentiable_ofReal_χ a x
  have hF := P.dbar_F_eq_sum hρ htsub (hmem x hx)
  have hxw : x ∈ ball w (ρ / 4) := mem_ball.2 (hx.trans (by linarith))
  calc conjWirtingerDeriv P.F x
      = ∑ a ∈ t, (P.E a x - P.E j x) • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) x := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, smul_zero,
          sub_zero, hF]
    _ = _ := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(hq a ha).2 x hxw, mul_smul]

end PatchData

/-- The data of the patching construction exists. -/
theorem nonempty_patchData {T : Cn n → ℂ} {φ : Cn n → ℝ} {f : Cn n → ℂ} {B : Cn n → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {Cχ Ce : ℝ}
    (hpart : ∀ s : Set (Cn n), s.Pairwise (fun a b ↦ ρ / 8 ≤ dist a b) →
      (∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ t, dist a z ≤ ρ) → t.card ≤ N) ∧
      ∃ χ : Cn n → Cn n → ℝ, (∀ a, ContDiff ℝ ∞ (χ a)) ∧
        (∀ a z, ρ / 2 < dist a z → χ a z = 0) ∧ (∀ a z, χ a z ∈ Icc 0 2) ∧
        (∀ a ∈ s, ∀ z, ‖fderiv ℝ (χ a) z‖ ≤ Cχ) ∧
        ∀ z (t : Finset (Cn n)), ↑t ⊆ s → (∀ a ∈ s, dist a z ≤ ρ / 2 → a ∈ t) →
          (∃ a ∈ s, dist a z ≤ ρ / 4) → ∑ a ∈ t, χ a z = 1)
    (hext : ∀ a ∈ zeroSet T, ∀ B' : ℝ,
      (∀ w' ∈ zeroSet T ∩ ball a 1, ‖f w'‖ * Real.exp (-φ w') ≤ B') →
      ∃ E : Cn n → ℂ, DifferentiableOn ℂ E (ball a ρ) ∧
        (∀ z ∈ zeroSet T ∩ ball a ρ, E z = f z) ∧
        ∀ z ∈ ball a ρ, ‖E z‖ * Real.exp (-φ z) ≤ Ce * B')
    (hCe : 0 ≤ Ce) (hfB : ∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) :
    Nonempty (PatchData T φ f B ρ N Cχ Ce) := by
  have hρ8 : 0 < ρ / 8 := by positivity
  obtain ⟨s, hsW, hs, hcov⟩ := exists_separated_net (zeroSet T) hρ8
  obtain ⟨hcard, χ, h1, h2, h3, h4, h5⟩ := hpart s hs
  -- the extension around `a` is chosen with the best bound of `f` on `W ∩ B(a, 1)`
  have key : ∀ a : Cn n, ∃ E : Cn n → ℂ, a ∈ s → DifferentiableOn ℂ E (ball a ρ) ∧
      (∀ z ∈ zeroSet T ∩ ball a ρ, E z = f z) ∧
      ∀ x ∈ ball a ρ, ∀ z, dist a z < 1 → ‖E x‖ * Real.exp (-φ x) ≤ Ce * B z := by
    intro a
    by_cases ha : a ∈ s
    swap
    · exact ⟨0, fun h ↦ absurd h ha⟩
    set V : Set ℝ := (fun w ↦ ‖f w‖ * Real.exp (-φ w)) '' (zeroSet T ∩ ball a 1)
    have hne : V.Nonempty := ⟨_, a, ⟨hsW ha, mem_ball_self one_pos⟩, rfl⟩
    have hle (z : Cn n) (hz : dist a z < 1) : ∀ y ∈ V, y ≤ B z := by
      rintro y ⟨w, hw, rfl⟩
      refine hfB z w ⟨hw.1, ?_⟩
      rw [mem_ball]
      linarith [dist_triangle w a z, mem_ball.1 hw.2]
    have hbdd : BddAbove V := ⟨B a, hle a (by simp)⟩
    obtain ⟨E, hE, hEf, hEb⟩ := hext a (hsW ha) (sSup V) fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩
    exact ⟨E, fun _ ↦ ⟨hE, hEf, fun x hx z hz ↦
      (hEb x hx).trans (mul_le_mul_of_nonneg_left (csSup_le hne (hle z hz)) hCe)⟩⟩
  choose E hE using key
  refine ⟨⟨s, χ, E, hsW, finite_inter_closedBall hρ8 hs, fun w hw ↦ ?_, hcard, h1, h2, h3, h4, h5,
    fun a ha ↦ (hE a ha).1, fun a ha ↦ (hE a ha).2.1, fun a ha ↦ (hE a ha).2.2⟩⟩
  obtain ⟨a, ha, h⟩ := hcov w hw
  exact ⟨a, ha, by rwa [dist_comm]⟩

/-- A smooth function which is locally `T` times a smooth function is globally so. -/
theorem exists_eq_smul_of_local {T : Cn n → ℂ} (hT : IsDefining T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Cn n → E} (hD : ContDiff ℝ ∞ D)
    (h : ∀ w ∈ zeroSet T, ∃ U, IsOpen U ∧ w ∈ U ∧ ∃ g' : Cn n → E, ContDiffOn ℝ ∞ g' U ∧
      ∀ z ∈ U, D z = T z • g' z) :
    ∃ g : Cn n → E, ContDiff ℝ ∞ g ∧ (∀ z, D z = T z • g z) ∧
      ∀ (U : Set (Cn n)) (g' : Cn n → E), IsOpen U → ContinuousOn g' U →
        (∀ z ∈ U, D z = T z • g' z) → EqOn g g' U := by
  classical
  set g : Cn n → E := fun z ↦
    if T z = 0 then limUnder (𝓝[(zeroSet T)ᶜ] z) (fun x ↦ (T x)⁻¹ • D x)
    else (T z)⁻¹ • D z with hgdef
  have hoff (z : Cn n) (hz : T z ≠ 0) : g z = (T z)⁻¹ • D z := ite_eq_right hz
  have huniq (U : Set (Cn n)) (g' : Cn n → E) (hU : IsOpen U) (hg' : ContinuousOn g' U)
      (hD' : ∀ z ∈ U, D z = T z • g' z) : EqOn g g' U := by
    intro z hz
    by_cases h0 : T z = 0
    · have := neBot_nhdsWithin_compl_zeroSet hT h0
      rw [hgdef]
      simp only [ite_eq_left h0]
      refine Tendsto.limUnder_eq ?_
      have htend : Tendsto g' (𝓝[(zeroSet T)ᶜ] z) (𝓝 (g' z)) :=
        (hg'.continuousAt (hU.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)]
        with x hx hxU
      rw [hD' x hxU, inv_smul_smul₀ (show T x ≠ 0 from hx)]
    · rw [hoff z h0, hD' z hz, inv_smul_smul₀ h0]
  have hTs : ContDiff ℝ ∞ T :=
    hT.differentiable.contDiff_of_finiteDimensional.restrict_scalars ℝ
  have hloc (z : Cn n) : ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ g' : Cn n → E, ContDiffOn ℝ ∞ g' U ∧
      ∀ x ∈ U, D x = T x • g' x := by
    by_cases h0 : T z = 0
    · exact h z h0
    refine ⟨{x | T x ≠ 0}, isOpen_ne_fun hT.differentiable.continuous continuous_const, h0,
      fun x ↦ (T x)⁻¹ • D x, ?_, fun x hx ↦ (smul_inv_smul₀ hx _).symm⟩
    exact (hTs.contDiffOn.inv fun x hx ↦ hx).smul hD.contDiffOn
  refine ⟨g, contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_, huniq⟩
  · obtain ⟨U, hU, hz, g', hg', hD'⟩ := hloc z
    exact (hg'.contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
      ((huniq U g' hU hg'.continuousOn hD').eventuallyEq_of_mem (hU.mem_nhds hz))
  · obtain ⟨U, hU, hz, g', hg', hD'⟩ := hloc z
    rw [huniq U g' hU hg'.continuousOn hD' hz]
    exact hD' z hz

/-- If `∂̄F = T g` with `g` smooth, then `g` is `∂̄`-closed. -/
theorem isClosedForm_of_dbar_eq {T : Cn n → ℂ} (hT : IsDefining T) {F : Cn n → ℂ}
    (hF : ContDiff ℝ ∞ F) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)} (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, conjWirtingerDeriv F z = T z • g z) : IsClosedForm g := by
  refine ⟨hg, fun z v w ↦ ?_⟩
  have hgs (u : Cn n) : ContDiff ℝ ∞ fun y ↦ g y u :=
    ((ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) u).restrictScalars ℝ).contDiff.comp hg
  have hcont (u u' : Cn n) : Continuous fun z ↦ conjWirtingerDeriv (fun y ↦ g y u) z u' :=
    ((hgs u).of_le (by exact_mod_cast le_top)).continuous_conjWirtingerDeriv_apply _
  have hdense : Dense (zeroSet T)ᶜ := fun x ↦ by
    by_cases hx : x ∈ zeroSet T
    · exact mem_closure_iff_nhdsWithin_neBot.2 (neBot_nhdsWithin_compl_zeroSet hT hx)
    · exact subset_closure hx
  refine congrFun (Continuous.ext_on hdense (hcont w v) (hcont v w) fun x hx ↦ ?_) z
  have hTx : T x ≠ 0 := hx
  have hinv : DifferentiableAt ℂ (fun y ↦ (T y)⁻¹) x := (hT.differentiable x).inv hTx
  have hFd (u : Cn n) : DifferentiableAt ℝ (fun y ↦ conjWirtingerDeriv F y u) x :=
    ((hF.contDiffAt (x := x)).conjWirtingerDeriv_apply (m := 1)
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) u).differentiableAt one_ne_zero
  have key (u u' : Cn n) : conjWirtingerDeriv (fun y ↦ g y u) x u' =
      (T x)⁻¹ * conjWirtingerDeriv (fun y ↦ conjWirtingerDeriv F y u) x u' := by
    have he : (fun y ↦ g y u) =ᶠ[𝓝 x] fun y ↦ (T y)⁻¹ • conjWirtingerDeriv F y u := by
      filter_upwards [(hT.differentiable.continuous.continuousAt).eventually_ne hTx] with y hy
      rw [h y, FunLike.coe_smul, Pi.smul_apply, inv_smul_smul₀ hy]
    rw [he.conjWirtingerDeriv_eq,
      conjWirtingerDeriv_smul_apply (hinv.restrictScalars ℝ) (hFd u),
      hinv.conjWirtingerDeriv_eq_zero]
    simp
  have hsymm := conjWirtingerDeriv_conjWirtingerDeriv_comm (g := F) (x := x)
    (hF.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) v w
  rw [key, key, ← hsymm]

/-- The bound of `g` away from `W`. -/
theorem norm_le_of_far {T : Cn n → ℂ} {φ L : Cn n → ℝ} {z : Cn n} {g D : Cn n →L⋆[ℂ] ℂ}
    {C₀ A : ℝ} (hD : D = T z • g) (hL : Real.exp (L z) ≤ C₀ * ‖T z‖)
    (hA : ‖D‖ * Real.exp (-φ z) ≤ A) : ‖g‖ * Real.exp (L z - φ z) ≤ max C₀ 0 * A := by
  have h1 : Real.exp (L z) ≤ max C₀ 0 * ‖T z‖ :=
    hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖g‖ * Real.exp (L z) ≤ max C₀ 0 * ‖D‖ := by
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg g)).trans_eq ?_
    rw [hD, norm_smul]
    ring
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hA (le_max_right _ _)

/-- The circle argument: a quotient `q = (E a - E j) / T` is bounded at `z` by its values on the
circle `z + e^{iθ} v`, which stays away from `W`. -/
theorem PatchData.norm_quotient_le {T : Cn n → ℂ} {φ L : Cn n → ℝ} {f : Cn n → ℂ}
    {B : Cn n → ℝ} {ρ c M C₀ : ℝ} {N : ℕ} {Cχ Ce : ℝ} (P : PatchData T φ f B ρ N Cχ Ce)
    (hρ : 0 < ρ) (hreg : IsRegularPair c M C₀ (ρ / 64) T φ L)
    {w z v : Cn n} (hvn : ‖v‖ = ρ / 16)
    (hcircle : ∀ s : ℂ, ‖s‖ ≤ 1 → dist (z + s • v) w < ρ / 8)
    (hfar : ∀ s : ℂ, ‖s‖ = 1 → ∀ w' ∈ zeroSet T, ρ / 64 ≤ dist (z + s • v) w')
    {a j : Cn n} (ha : a ∈ P.s) (hj : j ∈ P.s) {q : Cn n → ℂ}
    (hq : DifferentiableOn ℂ q (ball w (ρ / 4)))
    (hqE : ∀ x ∈ ball w (ρ / 4), P.E a x - P.E j x = T x * q x)
    (haw : dist a w < 5 * ρ / 8) (hjw : dist j w < ρ / 8) (haz : dist a z < 1)
    (hjz : dist j z < 1) :
    ‖q z‖ * Real.exp (-(φ z - L z)) ≤
      Real.exp (M * (ρ / 16) ^ 2) * (2 * max C₀ 0 * Ce * B z) := by
  have hU : ball w (ρ / 8) ⊆ ball w (ρ / 4) := ball_subset_ball (by linarith)
  have hlevi (x u : Cn n) : levi (fun y ↦ φ y - L y) x u ≤ M * ‖u‖ ^ 2 := by
    rw [levi_sub hreg.contDiff_weight hreg.contDiff_log]
    linarith [(hreg.weight_mem x u).2, (hreg.log_mem x u).1]
  rw [← hvn]
  refine weighted_le_of_circle (U := ball w (ρ / 8)) isOpen_ball (M := M) (F := q)
    (φ := fun y ↦ φ y - L y) (z := z) (v := v) (fun s hs ↦ mem_ball.2 (hcircle s hs))
    (hq.mono hU)
    (contDiff_infty.1 (hreg.contDiff_weight.sub hreg.contDiff_log) 2).contDiffOn
    (fun x _ u ↦ hlevi x u) fun s hs ↦ ?_
  set x := z + s • v
  have hxw : x ∈ ball w (ρ / 8) := mem_ball.2 (hcircle s hs.le)
  have hxa (b : Cn n) (hb : dist b w < 5 * ρ / 8) : x ∈ ball b ρ := by
    have := dist_triangle x w b
    rw [dist_comm w b] at this
    exact mem_ball.2 (by linarith [mem_ball.1 hxw])
  have h1 := P.norm_E_le a ha x (hxa a haw) z haz
  have h2 := P.norm_E_le j hj x (hxa j (hjw.trans (by linarith))) z hjz
  have h3 : ‖q x‖ * Real.exp (L x) ≤ max C₀ 0 * ‖P.E a x - P.E j x‖ := by
    have h4 : Real.exp (L x) ≤ max C₀ 0 * ‖T x‖ :=
      (hreg.le_norm x (hfar s hs)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans_eq ?_
    rw [hqE x (hU hxw), norm_mul]
    ring
  have h5 : ‖P.E a x - P.E j x‖ * Real.exp (-φ x) ≤ 2 * Ce * B z := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
    rw [add_mul]
    linarith
  have h6 : Real.exp (-(φ x - L x)) = Real.exp (L x) * Real.exp (-φ x) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h6, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h5 (le_max_right _ _)).trans_eq (by ring)

/-- Let `w` be a point of `W` nearest to `z`, at distance `< ρ / 64`. There is a circle
`z + e^{iθ} v` of radius `ρ / 16` in a direction normal to `W` at `w`, which stays close to `w` and
away from `W`. -/
private lemma exists_normal_circle {T : Cn n → ℂ} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hρε : ρ ≤ ε / 16) (hT : IsDefining T) (hε : IsUniformlyFlat ε T) {z w : Cn n}
    (hw : w ∈ zeroSet T) (hzw : dist z w < ρ / 64) (hmin : ∀ w' ∈ zeroSet T, dist z w ≤ dist z w') :
    ∃ v : Cn n, ‖v‖ = ρ / 16 ∧ (∀ s : ℂ, ‖s‖ ≤ 1 → dist (z + s • v) w < ρ / 8) ∧
      ∀ s : ℂ, ‖s‖ = 1 → ∀ w' ∈ zeroSet T, ρ / 64 ≤ dist (z + s • v) w' := by
  set ν : Cn n := z - w with hν
  set K := (fderiv ℂ T w).toLinearMap.ker with hK
  have hνK : ν ∈ Kᗮ := sub_mem_orthogonal_of_forall_dist_le hT hw hmin
  have hνn : ‖ν‖ < ρ / 64 := by rwa [hν, ← dist_eq_norm]
  obtain ⟨e, he, he1⟩ : ∃ e ∈ Kᗮ, ‖e‖ = 1 := by
    have hne : Kᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff, hK, LinearMap.ker_eq_top]
      intro h
      exact hT.fderiv_ne_zero w hw (ContinuousLinearMap.coe_injective h)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨(‖u‖⁻¹ : ℂ) • u, Submodule.smul_mem _ _ hu, norm_smul_inv_norm hu0⟩
  set v : Cn n := ((ρ / 16 : ℝ) : ℂ) • e with hv
  have hvn : ‖v‖ = ρ / 16 := by
    rw [hv, norm_smul, he1, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨v, hvn, fun s hs ↦ ?_, fun s hs w' hw' ↦ ?_⟩
  · have h1 : ‖s • v‖ ≤ ρ / 16 := by
      rw [norm_smul, hvn]
      exact mul_le_of_le_one_left (by positivity) hs
    have h2 := dist_triangle (z + s • v) z w
    rw [dist_self_add_left] at h2
    linarith
  have hsv : ‖s • v‖ = ρ / 16 := by rw [norm_smul, hs, one_mul, hvn]
  have hzs : z + s • v = w + (ν + s • v) := by rw [hν]; abel
  have hmem : ν + s • v ∈ Kᗮ :=
    Submodule.add_mem _ hνK (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he))
  have hlow : ρ / 64 ≤ ‖ν + s • v‖ := by
    have := norm_sub_le (ν + s • v) ν
    rw [add_sub_cancel_left] at this
    linarith
  have hup : ‖ν + s • v‖ < ε := by
    have := norm_add_le ν (s • v)
    linarith
  rw [hzs]
  by_cases h : w' = w
  · rw [h, dist_self_add_left]
    exact hlow
  · exact hlow.trans (norm_lt_dist_of_normal hT hε hw hmem hup hw' h).le

/-- The bound of `g` near `W`, by the maximum principle on a circle in the normal line. -/
theorem PatchData.norm_le_of_near {T : Cn n → ℂ} {φ L : Cn n → ℝ} {f : Cn n → ℂ}
    {B : Cn n → ℝ} {ρ ε c M C₀ : ℝ} {N : ℕ} {Cχ Ce : ℝ} (P : PatchData T φ f B ρ N Cχ Ce)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρε : ρ ≤ ε / 16) (hCe : 0 ≤ Ce) (hCχ : 0 ≤ Cχ)
    (hB : ∀ z, 0 ≤ B z) (hT : IsDefining T) (hε : IsUniformlyFlat ε T)
    (hreg : IsRegularPair c M C₀ (ρ / 64) T φ L) {g : Cn n → (Cn n →L⋆[ℂ] ℂ)}
    (hg : ∀ (U : Set (Cn n)) (g' : Cn n → (Cn n →L⋆[ℂ] ℂ)), IsOpen U → ContinuousOn g' U →
      (∀ z ∈ U, conjWirtingerDeriv P.F z = T z • g' z) → EqOn g g' U)
    {z w₁ : Cn n} (hw₁ : w₁ ∈ zeroSet T) (hz : dist z w₁ < ρ / 64) :
    ‖g z‖ * Real.exp (L z - φ z) ≤
      N * Cχ * Real.exp (M * (ρ / 16) ^ 2) * (2 * max C₀ 0 * Ce) * B z := by
  obtain ⟨w, hw, -, hmin⟩ := exists_forall_dist_le hT ⟨w₁, hw₁⟩ z
  have hzw : dist z w < ρ / 64 := (hmin w₁ hw₁).trans_lt hz
  obtain ⟨v, hvn, hcircle, hfar⟩ := exists_normal_circle hρ hρε hT hε hw hzw hmin
  obtain ⟨t, j, q, htsub, hj, hjw, ht, hq, hqE, heq⟩ := P.exists_local_division hρ hT hw
  have hgz : g z = ∑ a ∈ t, q a z • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) z := by
    refine hg (ball w (ρ / 8)) _ isOpen_ball ?_ heq (mem_ball.2 (by linarith))
    refine continuousOn_finsetSum _ fun a ha ↦ ContinuousOn.fun_smul ?_ ?_
    · exact ((hq a ha).mono (ball_subset_ball (by linarith))).continuousOn
    · exact ((ofRealCLM.contDiff.comp (P.contDiff_χ a)).of_le
        (by exact_mod_cast le_top)).continuous_conjWirtingerDeriv
          |>.continuousOn
  have hbound (a : Cn n) (ha : a ∈ t) (haz : dist a z < 1) :
      ‖q a z‖ * Real.exp (-(φ z - L z)) ≤
        Real.exp (M * (ρ / 16) ^ 2) * (2 * max C₀ 0 * Ce * B z) := by
    have hjz : dist j z < 1 := by
      have := dist_triangle j w z
      rw [dist_comm w z] at this
      linarith
    exact P.norm_quotient_le hρ hreg hvn hcircle hfar (htsub ha) hj (hq a ha) (hqE a ha)
      (ht a ha) hjw haz hjz
  set R : ℝ := Real.exp (M * (ρ / 16) ^ 2) * (2 * max C₀ 0 * Ce * B z) with hR
  have hR0 : 0 ≤ R := by
    have := hB z
    positivity
  -- only the centres at distance `≤ ρ / 2` from `z` contribute
  set t' := t.filter fun a ↦ dist a z ≤ ρ / 2 with ht'
  have hgz' : g z = ∑ a ∈ t', q a z • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) z := by
    rw [hgz, ht', Finset.sum_filter_of_ne]
    intro a _ hne
    exact not_lt.1 fun hlt ↦ hne (by rw [P.dbar_χ_eq_zero hlt, smul_zero])
  have hcard : t'.card ≤ N := by
    refine P.card_le z t' (fun a ha ↦ htsub (Finset.mem_filter.1 ha).1) fun a ha ↦ ?_
    exact (Finset.mem_filter.1 ha).2.trans (by linarith)
  have h1 (a : Cn n) (ha : a ∈ t') :
      ‖q a z • conjWirtingerDeriv (fun y ↦ (P.χ a y : ℂ)) z‖ * Real.exp (L z - φ z) ≤ Cχ * R := by
    obtain ⟨hat, haz⟩ := Finset.mem_filter.1 ha
    have h := hbound a hat (haz.trans_lt (by linarith))
    rw [neg_sub] at h
    rw [norm_smul, mul_right_comm, mul_comm Cχ]
    exact mul_le_mul h (P.norm_dbar_χ_le (htsub hat) hCχ z) (norm_nonneg _) hR0
  rw [hgz']
  refine (PatchData.norm_sum_mul_le (Real.exp_pos _).le (mul_nonneg hCχ hR0) hcard h1).trans_eq ?_
  rw [hR]
  ring

/-- The local extensions are patched to a smooth extension `F` of `f` with `∂̄F = T g`, where the
`∂̄`-closed form `g` is bounded with respect to the weight `φ - L`. -/
theorem exists_patching (n : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ η > 0, ∀ c C₀ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Cn n → ℂ) (φ L : Cn n → ℝ), IsDefining T →
      IsUniformlyFlat ε T → IsRegularPair c M C₀ η T φ L →
      ∀ f : Cn n → ℂ, IsHolomorphicOn T f → ∀ B : Cn n → ℝ, (∀ z, 0 ≤ B z) →
        (∀ z, ∀ w ∈ zeroSet T ∩ ball z 2, ‖f w‖ * Real.exp (-φ w) ≤ B z) →
        ∃ (F : Cn n → ℂ) (g : Cn n → (Cn n →L⋆[ℂ] ℂ)), ContDiff ℝ ∞ F ∧ IsClosedForm g ∧
          (∀ z ∈ zeroSet T, F z = f z) ∧ (∀ z, conjWirtingerDeriv F z = T z • g z) ∧
          (∀ z, ‖F z‖ * Real.exp (-φ z) ≤ C * B z) ∧
          ∀ z, ‖g z‖ * Real.exp (L z - φ z) ≤ C * B z := by
  obtain ⟨ρ, Ce, hρ, hρ1, hρε, hCe, hext⟩ := exists_local_extension n hε M
  obtain ⟨N, Cχ, hCχ, hpart⟩ := exists_partition n hρ
  refine ⟨ρ / 64, by positivity, fun c C₀ ↦ ?_⟩
  set C₁ : ℝ := 2 * N * Ce
  set C₂ : ℝ := max C₀ 0 * (N * Cχ * Ce) with hC₂
  set C₃ : ℝ := N * Cχ * Real.exp (M * (ρ / 16) ^ 2) * (2 * max C₀ 0 * Ce)
  have h1 : 0 ≤ C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  have h3 : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun T φ L hT hflat hreg f hf B hB hfB ↦ ?_⟩
  obtain ⟨P⟩ : Nonempty (PatchData T φ f B ρ N Cχ Ce) := by
    have hφM (z v : Cn n) : |levi φ z v| ≤ M * ‖v‖ ^ 2 := by
      rw [abs_of_nonneg (hreg.weight_mem z v).1]
      exact (hreg.weight_mem z v).2
    exact nonempty_patchData hρ hpart
      (fun a ha B' hB' ↦ hext T φ hT hflat hreg.contDiff_weight hφM f hf a ha B' hB') hCe hfB
  have hF := P.contDiff_F hρ
  have hD : ContDiff ℝ ∞ (conjWirtingerDeriv P.F) := by
    refine contDiff_antilinear fun v ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_
    exact hF.contDiffAt.conjWirtingerDeriv_apply (by simp) v
  have hlocal : ∀ w ∈ zeroSet T, ∃ U, IsOpen U ∧ w ∈ U ∧
      ∃ g' : Cn n → (Cn n →L⋆[ℂ] ℂ), ContDiffOn ℝ ∞ g' U ∧
        ∀ z ∈ U, conjWirtingerDeriv P.F z = T z • g' z := by
    intro w hw
    obtain ⟨t, j, q, -, -, -, -, hq, -, heq⟩ := P.exists_local_division hρ hT hw
    refine ⟨ball w (ρ / 8), isOpen_ball, mem_ball_self (by positivity), _, ?_, heq⟩
    refine ContDiffOn.sum fun a ha ↦ ContDiffOn.fun_smul ?_ ?_
    · exact (((hq a ha).mono (ball_subset_ball (by linarith))).contDiffOn_of_finiteDimensional
        isOpen_ball).restrict_scalars ℝ
    · refine (contDiff_antilinear fun v ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_).contDiffOn
      exact (ofRealCLM.contDiff.comp (P.contDiff_χ a)).contDiffAt.conjWirtingerDeriv_apply
        (by simp) v
  obtain ⟨g, hg, hDg, huniq⟩ := exists_eq_smul_of_local hT hD hlocal
  refine ⟨P.F, g, hF, isClosedForm_of_dbar_eq hT hF hg hDg, fun z hz ↦ P.F_eq hρ hz, hDg,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · refine (P.norm_F_le hρ hρ1 hCe hB z).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (hB z)
  · by_cases hz : ∀ w ∈ zeroSet T, ρ / 64 ≤ dist z w
    · refine (norm_le_of_far (hDg z) (hreg.le_norm z hz)
        (P.norm_dbar_F_le hρ hρ1 hCe hCχ hB z)).trans ?_
      rw [← mul_assoc, ← hC₂]
      exact mul_le_mul_of_nonneg_right (by linarith) (hB z)
    · push Not at hz
      obtain ⟨w, hw, hzw⟩ := hz
      refine (P.norm_le_of_near hρ hρ1 hρε hCe hCχ hB hT hflat hreg huniq hw hzw).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (hB z)

end FH

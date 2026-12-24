/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Defs

/-!
# Weak limits of sequences of sets (Section 5)

The convergence of the sampling sums under weak convergence, (15) of Gröchenig and Ortega-Cerdà,
*Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*, and the existence of weak
limits.
The convergence (15) is not true as it is printed (`eq15_boundary_false`,
`eq15_multiplicity_false`); it is replaced by an inequality for the lower limit in open sets
(`WeaklyConverges.le_liminf`) and one for the upper limit in compact sets
(`WeaklyConverges.limsup_le`), which give the convergence for uniformly separated sets
(`WeaklyConverges.tendsto_sampleSum`). Weakly convergent subsequences exist
(`exists_subseq_weaklyConverges`): take a subsequence for which every set of a countable basis is
met by almost all or by almost none of the sets.

## Implementation notes

The proofs of the results on weak limits, except `exists_subseq_weaklyConverges`, are copied from
`MR4289270/MZPolynomials/WeakLimits.lean` and adapted from the unit disc to `ℂ`.

For the two ways in which (15) fails, see E-08 in `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/- The lemmas and proofs up to `WeaklyConverges.tendsto_sampleSum`, except for
`exists_subseq_weaklyConverges`, are adapted from `MR4289270/MZPolynomials/WeakLimits.lean`. -/

/-- A point of the segment `[x, b]` is on the circle if `x` is in the closed disc and `b` is
outside. -/
private lemma exists_mem_sphere_dist_le {c x b : ℂ} {r : ℝ} (hx : x ∈ closedBall c r)
    (hb : b ∉ closedBall c r) : ∃ y ∈ sphere c r, dist x y ≤ dist x b := by
  rw [mem_closedBall] at hx hb
  have hg : Continuous fun t : ℝ ↦ dist (AffineMap.lineMap x b t) c :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
    (show r ∈ Icc _ _ by simpa using ⟨hx, (not_le.1 hb).le⟩)
  refine ⟨_, htr, ?_⟩
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left dist_nonneg ht.2

/-- The points of `(M ∩ B) ∪ ∂B` are close to `(N ∩ B) ∪ ∂B` if the points of `M` are close to
points of `N`. -/
private lemma exists_dist_lt_of_forall_near {M N : Set ℂ} {c : ℂ} {s ρ ε : ℝ} (hε : 0 < ε)
    (hsρ : closedBall c s ⊆ closedBall 0 ρ)
    (h : ∀ a ∈ M ∩ closedBall 0 ρ, ∃ b ∈ N, dist a b < ε) :
    ∀ x ∈ M ∩ closedBall c s ∪ sphere c s,
      ∃ y ∈ N ∩ closedBall c s ∪ sphere c s, dist x y < ε := by
  rintro x (hx | hx)
  · obtain ⟨b, hb, hxb⟩ := h x ⟨hx.1, hsρ hx.2⟩
    by_cases hbs : b ∈ closedBall c s
    · exact ⟨b, Or.inl ⟨hb, hbs⟩, hxb⟩
    · obtain ⟨y, hy, hxy⟩ := exists_mem_sphere_dist_le hx.2 hbs
      exact ⟨y, Or.inr hy, hxy.trans_lt hxb⟩
  · exact ⟨x, Or.inr hx, by rwa [dist_self]⟩

/-- The Hausdorff distance in the definition of weak convergence is finite. -/
private lemma hausdorffEDist_union_sphere_ne_top (M N : Set ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffEDist (M ∩ closedBall c r ∪ sphere c r) (N ∩ closedBall c r ∪ sphere c r) ≠ ∞ := by
  have hbdd (P : Set ℂ) : Bornology.IsBounded (P ∩ closedBall c r ∪ sphere c r) :=
    (isBounded_closedBall.subset inter_subset_right).union isBounded_sphere
  have hne (P : Set ℂ) : (P ∩ closedBall c r ∪ sphere c r).Nonempty :=
    (NormedSpace.sphere_nonempty.2 hr).mono subset_union_right
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded (hne M) (hne N) (hbdd M) (hbdd N)

/-- The Hausdorff distance of two sequences of sets tends to `0` if the points of each set are
close to points of the other one. -/
private lemma tendsto_hausdorffDist_zero {A B : ℕ → Set ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ x ∈ A n, ∃ y ∈ B n, dist x y < ε) ∧ ∀ y ∈ B n, ∃ x ∈ A n, dist x y < ε) :
    Tendsto (fun n ↦ hausdorffDist (A n) (B n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg hausdorffDist_nonneg]
  refine (hausdorffDist_le_of_mem_dist (half_pos hε).le (fun x hx ↦ ?_)
    fun y hy ↦ ?_).trans_lt (half_lt_self hε)
  · obtain ⟨y, hy, hxy⟩ := hn.1 x hx
    exact ⟨y, hy, hxy.le⟩
  · obtain ⟨x, hx, hxy⟩ := hn.2 y hy
    exact ⟨x, hx, by rw [dist_comm]; exact hxy.le⟩

/-- Weak convergence in terms of the discs centred at `0`. -/
theorem weaklyConverges_iff {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n ∩ closedBall 0 r, ∃ b ∈ L, dist a b < ε) ∧
        ∀ b ∈ L ∩ closedBall 0 r, ∃ a ∈ Λ n, dist a b < ε := by
  constructor
  · intro h r ε hε
    have : 0 ≤ max r 0 := le_max_right _ _
    have hr' : 0 < max r 0 + 1 := by positivity
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    have key : ∀ M N : Set ℂ,
        hausdorffDist (M ∩ closedBall 0 (max r 0 + 1) ∪ sphere 0 (max r 0 + 1))
          (N ∩ closedBall 0 (max r 0 + 1) ∪ sphere 0 (max r 0 + 1)) < min ε 1 →
        ∀ a ∈ M ∩ closedBall 0 r, ∃ b ∈ N, dist a b < ε := by
      intro M N hd a ha
      have har : dist a 0 ≤ max r 0 := le_trans ha.2 (le_max_left _ _)
      have har' : a ∈ closedBall (0 : ℂ) (max r 0 + 1) := mem_closedBall.2 (by linarith)
      obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_hausdorffDist_lt (x := a) (Or.inl ⟨ha.1, har'⟩) hd
        (hausdorffEDist_union_sphere_ne_top M N 0 hr'.le)
      rcases hb with hb | hb
      · exact ⟨b, hb.1, hab.trans_le (min_le_left _ _)⟩
      · rw [mem_sphere] at hb
        have h1 := dist_triangle b a 0
        rw [dist_comm b a] at h1
        linarith [min_le_right ε 1]
    filter_upwards [(h 0 _ hr').eventually_lt_const hε'] with n hn
    refine ⟨key _ _ hn, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, hab⟩ := key _ _ (hausdorffDist_comm.trans_lt hn) b hb
    exact ⟨a, ha, by rwa [dist_comm]⟩
  · intro h c s _
    have hsρ : closedBall c s ⊆ closedBall (0 : ℂ) (s + dist c 0) :=
      closedBall_subset_closedBall' le_rfl
    refine tendsto_hausdorffDist_zero fun ε hε ↦ (h _ ε hε).mono fun n hn ↦
      ⟨exists_dist_lt_of_forall_near hε hsρ hn.1, fun y hy ↦ ?_⟩
    have hn2 : ∀ b ∈ L ∩ closedBall 0 (s + dist c 0), ∃ a ∈ Λ n, dist b a < ε := by
      simpa only [dist_comm] using hn.2
    obtain ⟨x, hx, hyx⟩ := exists_dist_lt_of_forall_near hε hsρ hn2 y hy
    exact ⟨x, hx, by rwa [dist_comm]⟩

/-- A weak limit of a sequence is the weak limit of its subsequences. -/
theorem WeaklyConverges.comp {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeaklyConverges (Λ ∘ φ) L :=
  fun c r hr ↦ (h c r hr).comp hφ.tendsto_atTop

/-- A subsequence such that every open set of a countable basis is either met by all the sets for
large indices or by none of them for large indices. -/
private lemma exists_subseq_dichotomy (Λ : ℕ → Set ℂ) {b : Set (Set ℂ)} (hb : b.Countable) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ U ∈ b,
      (∃ᶠ j in atTop, (Λ (φ j) ∩ U).Nonempty) → ∀ᶠ j in atTop, (Λ (φ j) ∩ U).Nonempty := by
  classical
  have := hb.to_subtype
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq
    fun (n : ℕ) (U : b) ↦ decide (Λ n ∩ U).Nonempty
  refine ⟨φ, hφ, fun U hU hfr ↦ ?_⟩
  have hev : ∀ᶠ j in atTop, decide (Λ (φ j) ∩ U).Nonempty = y ⟨U, hU⟩ := by
    have h1 := tendsto_pi_nhds.1 hy ⟨U, hU⟩
    rw [nhds_discrete, tendsto_pure] at h1
    exact h1
  obtain ⟨j, hj, hj'⟩ := (hfr.and_eventually hev).exists
  rw [decide_eq_true hj] at hj'
  exact hev.mono fun k hk ↦ of_decide_eq_true (hk.trans hj'.symm)

/-- Every sequence of sets has a weakly convergent subsequence. -/
theorem exists_subseq_weaklyConverges (Λ : ℕ → Set ℂ) :
    ∃ (φ : ℕ → ℕ) (L : Set ℂ), StrictMono φ ∧ WeaklyConverges (Λ ∘ φ) L := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  obtain ⟨φ, hφ, hdich⟩ := exists_subseq_dichotomy Λ hbc
  set L : Set ℂ := {z | ∀ U ∈ b, z ∈ U → ∀ᶠ j in atTop, (Λ (φ j) ∩ U).Nonempty}
  refine ⟨φ, L, hφ, weaklyConverges_iff.2 fun r ε hε ↦ Eventually.and ?_ ?_⟩
  · by_contra hcon
    rw [not_eventually] at hcon
    have hbad : ∃ᶠ j in atTop, ∃ a, a ∈ (Λ ∘ φ) j ∩ closedBall 0 r ∧ ∀ z ∈ L, ε ≤ dist a z := by
      refine hcon.mono fun j hj ↦ ?_
      push Not at hj
      exact hj
    obtain ⟨ψ, hψ, ha⟩ := extraction_of_frequently_atTop hbad
    choose a haΛ hafar using ha
    obtain ⟨z, -, θ, hθ, hlim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun k ↦ (haΛ k).2
    have hzL : z ∈ L := by
      intro U hU hzU
      refine hdich U hU ((hψ.comp hθ).tendsto_atTop.frequently (Eventually.frequently ?_))
      filter_upwards [hlim.eventually_mem ((hb.isOpen hU).mem_nhds hzU)] with k hk
      exact ⟨_, (haΛ (θ k)).1, hk⟩
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
    exact (hafar (θ k) z hzL).not_gt hk
  · have hcover : ∀ z : ℂ, ∃ U ∈ b, z ∈ U ∧ U ⊆ ball z (ε / 2) := fun z ↦
      hb.exists_subset_of_mem_open (mem_ball_self (half_pos hε)) isOpen_ball
    choose U hUb hzU hUball using hcover
    obtain ⟨t, -, hcov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover U
      fun z _ ↦ (hb.isOpen (hUb z)).mem_nhds (hzU z)
    have hev : ∀ᶠ j in atTop, ∀ z ∈ t, (L ∩ U z).Nonempty → (Λ (φ j) ∩ U z).Nonempty := by
      refine (Finset.eventually_all t).2 fun z _ ↦ ?_
      by_cases h : (L ∩ U z).Nonempty
      · obtain ⟨x, hxL, hxU⟩ := h
        exact (hxL (U z) (hUb z) hxU).mono fun j hj _ ↦ hj
      · exact Eventually.of_forall fun _ h' ↦ absurd h' h
    filter_upwards [hev] with j hj x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx.2)
    obtain ⟨a, ha, haz⟩ := hj z hz ⟨x, hx.1, hxz⟩
    refine ⟨a, ha, ?_⟩
    have h1 := mem_ball.1 (hUball z haz)
    have h2 := mem_ball.1 (hUball z hxz)
    linarith [dist_triangle_right a x z]

/-- Every point of the weak limit is close to points of `Λₙ`. -/
private lemma WeaklyConverges.eventually_exists_dist_lt {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {b : ℂ} (hb : b ∈ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ a ∈ Λ n, dist a b < ε := by
  filter_upwards [weaklyConverges_iff.1 h ‖b‖ ε hε] with n hn
  exact hn.2 b ⟨hb, mem_closedBall_zero_iff.2 le_rfl⟩

/-- A finite set in an open set has disjoint discs of one radius inside the open set. -/
private lemma exists_pos_pairwiseDisjoint_ball {U : Set ℂ} (hU : IsOpen U) (t : Finset ℂ)
    (ht : (t : Set ℂ) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ t, ball x δ ⊆ U) ∧ (t : Set ℂ).PairwiseDisjoint (ball · δ) := by
  have h1 : ∀ x ∈ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ball x δ ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x (ht hx)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans hsub
  have h2 : ∀ x ∈ t, ∀ y ∈ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ≠ y → Disjoint (ball x δ) (ball y δ) := by
    intro x _ y _
    by_cases hxy : x = y
    · simp [hxy]
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hxy))] with δ hδ _
    exact ball_disjoint_ball (by linarith [hδ.2])
  obtain ⟨δ, hδ, h3, h4⟩ := (eventually_mem_nhdsWithin.and (((Finset.eventually_all t).2 h1).and
    ((Finset.eventually_all t).2 fun x hx ↦ (Finset.eventually_all t).2 (h2 x hx)))).exists
  exact ⟨δ, hδ, h3, fun x hx y hy hxy ↦ h4 x hx y hy hxy⟩

/-- A bound for the number of points of `Λₙ` in an open disc passes to the weak limit. -/
theorem WeaklyConverges.encard_inter_ball_le {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {w : ℂ} {r : ℝ} {C : ℕ}
    (hC : ∃ᶠ n in atTop, (Λ n ∩ ball w r).encard ≤ C) : (L ∩ ball w r).encard ≤ C := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, hT, hTc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have hTfin : T.Finite := finite_of_encard_eq_coe (k := C + 1) (by simpa using hTc)
  set t := hTfin.toFinset
  have htT : (t : Set ℂ) = T := hTfin.coe_toFinset
  obtain ⟨δ, hδ, hsub, hdisj⟩ := exists_pos_pairwiseDisjoint_ball isOpen_ball t
    (htT ▸ hT.trans inter_subset_right : (t : Set ℂ) ⊆ ball w r)
  have hev : ∀ᶠ n in atTop, ∀ x ∈ t, ∃ a ∈ Λ n, dist a x < δ := by
    refine (Finset.eventually_all t).2 fun x hx ↦ ?_
    exact h.eventually_exists_dist_lt (hT (htT ▸ hx)).1 hδ
  obtain ⟨n, hn, hn'⟩ := (hC.and_eventually hev).exists
  choose! a ha haδ using hn'
  have hinj : InjOn a T := by
    intro x hx y hy hxy
    rw [← htT] at hx hy
    by_contra hne
    exact (hdisj hx hy hne).ne_of_mem (mem_ball.2 (haδ x hx)) (mem_ball.2 (haδ y hy)) hxy
  have hmaps : a '' T ⊆ Λ n ∩ ball w r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← htT] at hx
    exact ⟨ha x hx, hsub x hx (mem_ball.2 (haδ x hx))⟩
  have := (encard_le_encard hmaps).trans hn
  rw [hinj.encard_image, hTc] at this
  exact absurd this (not_le.2 (by exact_mod_cast Nat.lt_succ_self C))

/-- (15), lower inequality: the sum over a part of the limit in an open set is at most the lower
limit of the sums over `Λₙ`. -/
theorem WeaklyConverges.le_liminf {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F U) :
    ∑' a : (L ∩ U : Set ℂ), F a ≤ liminf (fun n ↦ ∑' a : (Λ n ∩ U : Set ℂ), F a) atTop := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set t : Finset ℂ := s.map (Function.Embedding.subtype _) with ht
  have htLU : ∀ x ∈ t, x ∈ L ∩ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    exact y.property
  have hst : ∑ a ∈ s, F a = ∑ x : t, F x := by
    rw [Finset.sum_coe_sort t F, ht, Finset.sum_map]
    rfl
  rw [hst]
  refine le_of_forall_lt_imp_le_of_dense fun m hm ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have htend : Tendsto (fun y : t → ℂ ↦ ∑ x, F (y x)) (𝓝 fun x ↦ (x : ℂ)) (𝓝 (∑ x : t, F x)) :=
    tendsto_finsetSum _ fun x _ ↦
      (hF.continuousAt (hU.mem_nhds (htLU x x.property).2)).tendsto.comp
        ((continuous_apply x).tendsto _)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (htend.eventually_const_lt hm)
  obtain ⟨δ₂, hδ₂, hsub, hdisj⟩ := exists_pos_pairwiseDisjoint_ball hU t fun x hx ↦ (htLU x hx).2
  have hev : ∀ᶠ n in atTop, ∀ x ∈ t, ∃ a ∈ Λ n, dist a x < min δ₁ δ₂ :=
    (Finset.eventually_all t).2 fun x hx ↦
      h.eventually_exists_dist_lt (htLU x hx).1 (lt_min hδ₁ hδ₂)
  filter_upwards [hev] with n hn
  choose! a ha haδ using hn
  have haδ₂ : ∀ x : t, a x ∈ ball (x : ℂ) δ₂ := fun x ↦
    mem_ball.2 ((haδ x x.property).trans_le (min_le_right _ _))
  let g : t → (Λ n ∩ U : Set ℂ) := fun x ↦ ⟨a x, ha x x.property, hsub x x.property (haδ₂ x)⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : a x = a y := congrArg Subtype.val hxy
    by_contra hne
    exact (hdisj x.property y.property (Subtype.coe_injective.ne hne)).ne_of_mem
      (haδ₂ x) (haδ₂ y) hxy'
  have hlt : m < ∑ x : t, F (a x) := h1 <| (dist_pi_lt_iff hδ₁).2 fun x ↦
    (haδ x x.property).trans_le (min_le_left _ _)
  refine hlt.le.trans ?_
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_comp_le_tsum_of_injective hg fun y ↦ F y

/-- In the proof of the upper inequality: around every point `b` of a finite set there is a small
disc with `F ≤ F b + η` in `S` and at most `K` points of `Λₙ`, for `n` large. -/
private lemma exists_radius_le_add {Λ : ℕ → Set ℂ} {S : Set ℂ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F S) {s : Finset ℂ} (hsS : ∀ b ∈ s, b ∈ S) {K : ℕ}
    (hK : ∀ b ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K) {η : ℝ≥0∞}
    (hη : η ≠ 0) :
    ∃ ρ : ℂ → ℝ, ∀ b ∈ s, 0 < ρ b ∧ (∀ a ∈ S ∩ ball b (ρ b), F a ≤ F b + η) ∧
      ∀ᶠ n in atTop, (Λ n ∩ ball b (ρ b)).encard ≤ K := by
  have hnear : ∀ b ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ (∀ a ∈ S ∩ ball b ρ, F a ≤ F b + η) ∧
      ∀ᶠ n in atTop, (Λ n ∩ ball b ρ).encard ≤ K := by
    intro b hb
    obtain ⟨ρ₁, h1, hK1⟩ := hK b hb
    have : ∀ᶠ a in 𝓝[S] b, F a ≤ F b + η := by
      by_cases ht : F b = ∞
      · simp [ht]
      · exact ((hF b (hsS b hb)).eventually_lt_const (ENNReal.lt_add_right ht hη)).mono
          fun _ ↦ le_of_lt
    obtain ⟨ρ₂, h2, hball⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨min ρ₁ ρ₂, lt_min h1 h2, fun a ha ↦ hball ⟨?_, ha.1⟩, hK1.mono fun n hn ↦ ?_⟩
    · exact ball_subset_ball (min_le_right _ _) ha.2
    · exact (encard_le_encard (inter_subset_inter_right _
        (ball_subset_ball (min_le_left _ _)))).trans hn
  choose! ρ hρ using hnear
  exact ⟨ρ, hρ⟩

/-- In the proof of the upper inequality: for `n` large, the points of `Λₙ ∩ S` are in any
neighbourhood `⋃ B(b, ρ b)` of the points of `L ∩ S`. -/
private lemma WeaklyConverges.eventually_subset_biUnion_ball {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) (hL : ∀ r, (L ∩ closedBall 0 r).Finite) {S : Set ℂ}
    (hS : IsCompact S) {s : Finset ℂ} (hs : (s : Set ℂ) = L ∩ S)
    {ρ : ℂ → ℝ} (hρ : ∀ b ∈ s, 0 < ρ b) :
    ∀ᶠ n in atTop, Λ n ∩ S ⊆ ⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) := by
  obtain ⟨r, hSr⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  have hmem : ∀ b, b ∈ s ↔ b ∈ L ∩ S := fun b ↦ by rw [← hs, Finset.mem_coe]
  have hS'c : IsCompact (S \ ⋃ b ∈ s, ball b (ρ b)) :=
    hS.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  set T := L ∩ closedBall (0 : ℂ) (r + 1)
  have hT : T.Finite := hL _
  obtain ⟨δ, hδ, hthick⟩ := hS'c.exists_thickening_subset_open (t := Tᶜ) hT.isClosed.isOpen_compl
    fun x hx hxT ↦ hx.2 (mem_biUnion (x := x) ((hmem x).2 ⟨hxT.1, hx.1⟩)
      (mem_ball_self (hρ x ((hmem x).2 ⟨hxT.1, hx.1⟩))))
  filter_upwards [weaklyConverges_iff.1 h r (min δ 1) (lt_min hδ one_pos)] with n hn a ha
  by_contra hna
  have haS' : a ∈ S \ ⋃ b ∈ s, ball b (ρ b) := by
    refine ⟨ha.2, fun hab ↦ hna ?_⟩
    simp only [mem_iUnion] at hab ⊢
    obtain ⟨b, hb, hab⟩ := hab
    exact ⟨b, hb, ha, hab⟩
  obtain ⟨b, hb, hab⟩ := hn.1 a ⟨ha.1, hSr ha.2⟩
  refine hthick (mem_thickening_iff.2 ⟨a, haS', ?_⟩) ⟨hb, ?_⟩
  · rw [dist_comm]; exact hab.trans_le (min_le_left _ _)
  · rw [mem_closedBall, dist_comm]
    have h1 := dist_triangle (0 : ℂ) a b
    have h2 : dist (0 : ℂ) a ≤ r := by rw [dist_comm]; exact hSr ha.2
    have h3 := hab.trans_le (min_le_right _ _)
    linarith

/-- (15), upper inequality: if every point of the limit in the compact set `S` attracts at most `K`
points of `Λₙ`, the upper limit of the sums over `Λₙ ∩ S` is at most `K` times the sum over
`L ∩ S`. The limit has to be locally finite. -/
theorem WeaklyConverges.limsup_le {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hL : ∀ r, (L ∩ closedBall 0 r).Finite) {S : Set ℂ} (hS : IsCompact S) {K : ℕ}
    (hK : ∀ b ∈ L ∩ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K)
    {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F S) :
    limsup (fun n ↦ ∑' a : (Λ n ∩ S : Set ℂ), F a) atTop ≤ K * ∑' a : (L ∩ S : Set ℂ), F a := by
  obtain ⟨r, hSr⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  have hfin : (L ∩ S).Finite := (hL r).subset (inter_subset_inter_right _ hSr)
  set s := hfin.toFinset
  have hs : (s : Set ℂ) = L ∩ S := hfin.coe_toFinset
  have hsum : ∑' a : (L ∩ S : Set ℂ), F a = ∑ b ∈ s, F b := by
    rw [← hs]; exact Finset.tsum_subtype s F
  rw [hsum]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ≥0∞, η ≠ 0 ∧ (K : ℝ≥0∞) * (s.card * η) ≤ ε := by
    refine ⟨ε / (K * s.card + 1), ?_, ?_⟩
    · simp [ENNReal.div_eq_zero_iff, hε.ne', ENNReal.mul_eq_top]
    · rw [← mul_assoc, ← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]; gcongr; exact le_self_add
  have hsLS : ∀ b ∈ s, b ∈ L ∩ S := fun b hb ↦ hs ▸ Finset.mem_coe.2 hb
  obtain ⟨ρ, hρ⟩ := exists_radius_le_add hF (fun b hb ↦ (hsLS b hb).2)
    (fun b hb ↦ hK b (hsLS b hb)) hη
  have hρF := fun b hb ↦ (hρ b hb).2.1
  have hρK := fun b hb ↦ (hρ b hb).2.2
  have hcov := h.eventually_subset_biUnion_ball hL hS hs fun b hb ↦ (hρ b hb).1
  have hKall : ∀ᶠ n in atTop, ∀ b ∈ s, (Λ n ∩ ball b (ρ b)).encard ≤ K :=
    (Finset.eventually_all s).2 hρK
  refine (limsup_le_of_le (by isBoundedDefault) (a := (K : ℝ≥0∞) * ∑ b ∈ s, (F b + η)) ?_).trans ?_
  · filter_upwards [hcov, hKall] with n h1 h2
    calc ∑' a : (Λ n ∩ S : Set ℂ), F a
        ≤ ∑' a : (⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          tsum_mono_subtype F h1
      _ ≤ ∑ b ∈ s, ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          tsum_biUnion_le F s _
      _ ≤ ∑ b ∈ s, K * (F b + η) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          calc ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a
              ≤ ∑' _ : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), (F b + η) :=
                tsum_le_tsum fun a ↦ hρF b hb a ⟨a.property.1.2, a.property.2⟩
            _ = ((Λ n ∩ S) ∩ ball b (ρ b)).encard * (F b + η) := ENNReal.tsum_set_const _ _
            _ ≤ K * (F b + η) := by
                gcongr
                have := (encard_le_encard (inter_subset_inter_left (ball b (ρ b))
                  (inter_subset_left (s := Λ n) (t := S)))).trans (h2 b hb)
                exact_mod_cast this
      _ = K * ∑ b ∈ s, (F b + η) := (Finset.mul_sum ..).symm
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    gcongr

/-- A set with a bounded number of points in a neighbourhood of every point is finite in every
disc. -/
private lemma finite_inter_closedBall_of_encard_le {L : Set ℂ} {K : ℕ}
    (hL : ∀ b : ℂ, ∃ ε : ℝ, 0 < ε ∧ (L ∩ ball b ε).encard ≤ K) (r : ℝ) :
    (L ∩ closedBall 0 r).Finite := by
  choose ε hε hK using hL
  obtain ⟨t, -, hcov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover
    (fun b ↦ ball b (ε b)) fun b _ ↦ ball_mem_nhds b (hε b)
  have : (⋃ b ∈ t, L ∩ ball b (ε b)).Finite :=
    t.finite_toSet.biUnion fun b _ ↦ finite_of_encard_le_coe (hK b)
  refine this.subset fun x hx ↦ ?_
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hx.2)
  exact mem_iUnion₂.2 ⟨b, hb, hx.1, hxb⟩

/-- The terms of the sampling sums are continuous functions of the point. -/
theorem continuous_enorm_sq_div_fockKernel {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ ‖f z‖ₑ ^ 2 / ‖fockKernel z z‖ₑ := by
  have hpos : ∀ z, 0 < ‖fockKernel z z‖ := fun z ↦ norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hk : Continuous fun z ↦ ‖fockKernel z z‖ := by
    unfold fockKernel
    fun_prop
  have h : Continuous fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2 / ‖fockKernel z z‖) :=
    ENNReal.continuous_ofReal.comp ((hf.norm.pow 2).div hk fun z ↦ (hpos z).ne')
  refine h.congr fun z ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (hpos z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ofReal_norm]

/-- (15) for uniformly separated sets, when the limit has no point in the boundary of the disc. -/
theorem WeaklyConverges.tendsto_sampleSum {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsSeparatedBy δ (Λ n)) {c : ℂ} {r : ℝ}
    (hL : L ∩ sphere c r = ∅) {f : ℂ → ℂ} (hf : Continuous f) :
    Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) f) atTop
      (𝓝 (sampleSum fockKernel (L ∩ closedBall c r) f)) := by
  have hloc : ∀ (b : ℂ) n, (Λ n ∩ ball b (δ / 2)).encard ≤ (1 : ℕ) := by
    intro b n
    rw [Nat.cast_one, encard_le_one_iff]
    intro a a' ha ha'
    by_contra hne
    have h1 := hsep n a ha.1 a' ha'.1 hne
    have h2 := mem_ball.1 ha.2
    have h3 := mem_ball.1 ha'.2
    linarith [dist_triangle_right a a' b]
  have hLfin := finite_inter_closedBall_of_encard_le (L := L) (K := 1) fun b ↦
    ⟨δ / 2, half_pos hδ, h.encard_inter_ball_le (Frequently.of_forall (hloc b))⟩
  have hF := continuous_enorm_sq_div_fockKernel hf
  have hLB : L ∩ closedBall c r = L ∩ ball c r := by
    rw [← ball_union_sphere, inter_union_distrib_left, hL, union_empty]
  have hlow := h.le_liminf (isOpen_ball (x := c) (ε := r)) hF.continuousOn
  have hup := h.limsup_le hLfin (isCompact_closedBall c r) (K := 1)
    (fun b _ ↦ ⟨δ / 2, half_pos hδ, Eventually.of_forall (hloc b)⟩) hF.continuousOn
  rw [Nat.cast_one, one_mul] at hup
  unfold sampleSum
  refine tendsto_of_le_liminf_of_limsup_le ?_ hup
  rw [hLB]
  exact hlow.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
    tsum_mono_subtype (fun z ↦ ‖f z‖ₑ ^ 2 / ‖fockKernel z z‖ₑ)
      (inter_subset_inter_right _ ball_subset_closedBall)))

/-- Weak convergence follows from uniform closeness. -/
private lemma weaklyConverges_of_forall_near {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n, ∃ b ∈ L, dist a b < ε) ∧ ∀ b ∈ L, ∃ a ∈ Λ n, dist a b < ε) :
    WeaklyConverges Λ L :=
  weaklyConverges_iff.2 fun _ ε hε ↦ (h ε hε).mono fun _ hn ↦
    ⟨fun a ha ↦ hn.1 a ha.1, fun b hb ↦ hn.2 b hb.1⟩

/-- A set with at most one point is separated. -/
private lemma isSeparatedBy_of_subsingleton {Λ : Set ℂ} (h : Λ.Subsingleton) (δ : ℝ) :
    IsSeparatedBy δ Λ :=
  fun _ ha _ hb hab ↦ absurd (h ha hb) hab

/-- The convergence (15) as printed is false for uniformly separated sets, for any multiplicities
`m ≥ 1`, if the limit has points in the boundary of the disc. -/
theorem eq15_boundary_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ) (c : ℂ) (r : ℝ), 0 < r ∧ (∀ n, IsSeparatedBy 1 (Λ n)) ∧
      WeaklyConverges Λ L ∧ ∀ m : ℂ → ℕ, (∀ w, 1 ≤ m w) →
        ¬ Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) fun _ ↦ 1) atTop
          (𝓝 (∑' w : (L ∩ closedBall c r : Set ℂ), m w * (1 / ‖fockKernel w w‖ₑ))) := by
  set x : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have htend : Tendsto x atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
    rw [add_zero] at h1
    exact (Complex.continuous_ofReal.tendsto 1).comp h1
  refine ⟨fun n ↦ {x n}, {1}, 0, 1, one_pos,
    fun n ↦ isSeparatedBy_of_subsingleton subsingleton_singleton 1, ?_, fun m hm hcon ↦ ?_⟩
  · refine weaklyConverges_of_forall_near fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 htend ε hε] with n hn
    simpa using hn
  have h0 : ∀ n, ({x n} ∩ closedBall 0 1 : Set ℂ) = ∅ := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    rw [singleton_inter_eq_empty, mem_closedBall_zero_iff,
      Complex.norm_of_nonneg (by positivity), not_le]
    linarith
  have hsum : ∀ n, sampleSum fockKernel ({x n} ∩ closedBall 0 1) (fun _ ↦ 1) = 0 := fun n ↦ by
    unfold sampleSum
    rw [h0, tsum_empty]
  have hL : ({1} ∩ closedBall 0 1 : Set ℂ) = {1} := by simp
  simp only [hsum] at hcon
  have := tendsto_nhds_unique hcon tendsto_const_nhds
  rw [hL, tsum_singleton (1 : ℂ) fun w ↦ (m w : ℝ≥0∞) * (1 / ‖fockKernel w w‖ₑ)] at this
  refine mul_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hm 1))) ?_ this
  exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, eNorm_ne_top⟩

/-- If the sets are `{0}` for even `n` and contain `0` and a second point `x n → 0` for odd `n`,
then the sampling sums of the constant `1` over the discs of radius `2` do not converge. -/
private lemma not_tendsto_sampleSum_alternating {x : ℕ → ℂ} (htend : Tendsto x atTop (𝓝 0))
    (hx0 : ∀ n, (0 : ℂ) ≠ x n) {Λ : ℕ → Set ℂ} (hsub : ∀ n, Λ n ⊆ closedBall 0 2)
    (heven : ∀ k, Λ (2 * k) = {0}) (hodd : ∀ k, Λ (2 * k + 1) = {0, x (2 * k + 1)}) (l : ℝ≥0∞) :
    ¬ Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall 0 2) fun _ ↦ 1) atTop (𝓝 l) := by
  intro hcon
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖(1 : ℂ)‖ₑ ^ 2 / ‖fockKernel z z‖ₑ with hF
  have hFc : Continuous F := continuous_enorm_sq_div_fockKernel continuous_const
  have hF0 : F 0 = 1 := by simp [hF, fockKernel]
  have hseven : ∀ k, sampleSum fockKernel (Λ (2 * k) ∩ closedBall 0 2) (fun _ ↦ 1) = 1 := by
    intro k
    rw [inter_eq_left.2 (hsub _), heven]
    exact (tsum_singleton (0 : ℂ) F).trans hF0
  have hsodd : ∀ k, sampleSum fockKernel (Λ (2 * k + 1) ∩ closedBall 0 2) (fun _ ↦ 1) =
      1 + F (x (2 * k + 1)) := by
    intro k
    have h : Λ (2 * k + 1) = (({0, x (2 * k + 1)} : Finset ℂ) : Set ℂ) := by
      rw [Finset.coe_pair, hodd]
    rw [inter_eq_left.2 (hsub _), h]
    refine (Finset.tsum_subtype ({0, x (2 * k + 1)} : Finset ℂ) F).trans ?_
    rw [Finset.sum_pair (hx0 _), hF0]
  have h1 := hcon.comp (tendsto_id.const_mul_atTop' two_pos)
  have h2 := hcon.comp ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos))
  simp only [Function.comp_def, id_eq, hseven] at h1
  simp only [Function.comp_def, id_eq, hsodd] at h2
  have h3 : Tendsto (fun k ↦ 1 + F (x (2 * k + 1))) atTop (𝓝 (1 + 1)) := by
    refine tendsto_const_nhds.add (hF0 ▸ (hFc.tendsto 0).comp (htend.comp ?_))
    exact (tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' two_pos)
  have h4 := tendsto_nhds_unique h2 h3
  rw [tendsto_nhds_unique h1 tendsto_const_nhds] at h4
  norm_num at h4

/-- The convergence (15) as printed is false for unions of two uniformly separated sets, for any
multiplicities, also if the limit has no point in the boundary of the disc: the number of points of
`Λₙ` which converge to a point of the limit can change with `n`. -/
theorem eq15_multiplicity_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ) (c : ℂ) (r : ℝ), 0 < r ∧
      (∀ n, ∃ P : Fin 2 → Set ℂ, (∀ i, IsSeparatedBy 1 (P i)) ∧ ⋃ i, P i = Λ n) ∧
      WeaklyConverges Λ L ∧ L ∩ sphere c r = ∅ ∧ ∀ m : ℂ → ℕ,
        ¬ Tendsto (fun n ↦ sampleSum fockKernel (Λ n ∩ closedBall c r) fun _ ↦ 1) atTop
          (𝓝 (∑' w : (L ∩ closedBall c r : Set ℂ), m w * (1 / ‖fockKernel w w‖ₑ))) := by
  set x : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  set Λ : ℕ → Set ℂ := fun n ↦ if Even n then {0} else {0, x n} with hΛ
  have htend : Tendsto x atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hx0 : ∀ n, (0 : ℂ) ≠ x n := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact (Complex.ofReal_ne_zero.2 this.ne').symm
  have hx2 : ∀ n, x n ∈ closedBall (0 : ℂ) 2 := fun n ↦ by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg (by positivity)]
    linarith
  have hsub : ∀ n, Λ n ⊆ closedBall 0 2 := fun n a ha ↦ by
    have : a = 0 ∨ a = x n := by
      simp only [hΛ] at ha
      split_ifs at ha
      exacts [Or.inl ha, ha]
    rcases this with rfl | rfl
    exacts [mem_closedBall_self zero_le_two, hx2 n]
  have h0mem : ∀ n, (0 : ℂ) ∈ Λ n := fun n ↦ by
    simp only [hΛ]
    split_ifs <;> simp
  refine ⟨Λ, {0}, 0, 2, two_pos, fun n ↦ ?_, ?_, by simp, fun m hcon ↦ ?_⟩
  · refine ⟨![{0}, if Even n then ∅ else {x n}], fun i ↦
      isSeparatedBy_of_subsingleton ?_ 1, ?_⟩
    · fin_cases i
      · exact subsingleton_singleton
      · dsimp; split_ifs
        exacts [subsingleton_empty, subsingleton_singleton]
    · ext a
      simp only [hΛ, mem_iUnion, Fin.exists_fin_two]
      dsimp
      split_ifs <;> simp
  · refine weaklyConverges_of_forall_near fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 htend ε hε] with n hn
    refine ⟨fun a ha ↦ ⟨0, rfl, ?_⟩, fun b hb ↦ ⟨0, h0mem n, by rwa [hb, dist_self]⟩⟩
    simp only [hΛ] at ha
    split_ifs at ha
    · rwa [ha, dist_self]
    · rcases ha with rfl | rfl
      exacts [by rwa [dist_self], hn]
  exact not_tendsto_sampleSum_alternating htend hx0 hsub
    (fun k ↦ ite_eq_left (even_two_mul k))
    (fun k ↦ ite_eq_right (Nat.not_even_two_mul_add_one k)) _ hcon

end MZFock

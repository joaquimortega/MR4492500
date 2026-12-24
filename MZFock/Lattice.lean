/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockHypersurfaces.Planar

/-!
# Counting the points of a square lattice in a disc

**Provenance.** Copied from the sibling project MR2217685, commit `b69b41f`, file
`FockHypersurfaces/Sequences/Lattice.lean` (Apache-2.0, same author); only the namespace, the
import and the `open` commands are changed.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MZFock

open FH (IsSeparated)

/-- The square lattice `aℤ[i]`. -/
def lattice (a : ℝ) : Set ℂ :=
  Set.range fun k : ℤ × ℤ ↦ (⟨a * k.1, a * k.2⟩ : ℂ)

/-- Different points of the lattice are at distance at least `a`. -/
theorem dist_le_of_mem_lattice {a : ℝ} (ha : 0 < a) :
    ∀ x ∈ lattice a, ∀ y ∈ lattice a, x ≠ y → a ≤ dist x y := by
  rintro x ⟨⟨k, l⟩, rfl⟩ y ⟨⟨k', l'⟩, rfl⟩ hxy
  have key (i j : ℤ) (h : i ≠ j) : a ≤ |a * i - a * j| := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    refine le_mul_of_one_le_right ha.le ?_
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  rw [dist_eq_norm]
  rcases eq_or_ne k k' with rfl | hk
  · have hl : l ≠ l' := fun h ↦ hxy (by rw [h])
    refine le_trans (key l l' hl) (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
    simp
  · refine le_trans (key k k' hk) (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _))
    simp

/-- The lattice is `a`-separated. -/
theorem isSeparated_lattice {a : ℝ} (ha : 0 < a) : IsSeparated a (lattice a) :=
  ⟨ha, dist_le_of_mem_lattice ha⟩

/-- A disc contains finitely many points of the lattice. -/
theorem finite_lattice_inter_ball {a : ℝ} (ha : 0 < a) (z : ℂ) (r : ℝ) :
    (lattice a ∩ ball z r).Finite := by
  exact ((isSeparated_lattice ha).finite_inter (isCompact_closedBall z r)).subset
    (inter_subset_inter_right _ ball_subset_closedBall)

/-- The half-open square of side `a` centred at `γ`. -/
private def square (a : ℝ) (γ : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (γ.re - a / 2) (γ.re + a / 2) ×ˢ Ico (γ.im - a / 2) (γ.im + a / 2))

private theorem mem_square {a : ℝ} {γ w : ℂ} :
    w ∈ square a γ ↔ (γ.re - a / 2 ≤ w.re ∧ w.re < γ.re + a / 2) ∧
      γ.im - a / 2 ≤ w.im ∧ w.im < γ.im + a / 2 :=
  Iff.rfl

private theorem measurableSet_square (a : ℝ) (γ : ℂ) : MeasurableSet (square a γ) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

private theorem volume_square {a : ℝ} (ha : 0 < a) (γ : ℂ) :
    volume (square a γ) = ENNReal.ofReal (a ^ 2) := by
  rw [square, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sq, ENNReal.ofReal_mul ha.le]
  ring_nf

private theorem dist_le_of_mem_square {a : ℝ} {γ w : ℂ} (h : w ∈ square a γ) : dist w γ ≤ a := by
  rw [mem_square] at h
  have h1 : |(w - γ).re| ≤ a / 2 := by
    rw [sub_re, abs_le]
    constructor <;> linarith [h.1.1, h.1.2]
  have h2 : |(w - γ).im| ≤ a / 2 := by
    rw [sub_im, abs_le]
    constructor <;> linarith [h.2.1, h.2.2]
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private theorem exists_mem_square {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ∃ γ ∈ lattice a, w ∈ square a γ := by
  have key (t : ℝ) : a * ⌊t / a + 1 / 2⌋ - a / 2 ≤ t ∧ t < a * ⌊t / a + 1 / 2⌋ + a / 2 := by
    have h1 := Int.floor_le (t / a + 1 / 2)
    have h2 := Int.lt_floor_add_one (t / a + 1 / 2)
    have h3 : a * (t / a) = t := mul_div_cancel₀ t ha.ne'
    have h4 := mul_le_mul_of_nonneg_left h1 ha.le
    have h5 := mul_lt_mul_of_pos_left h2 ha
    rw [mul_add, h3] at h4 h5
    rw [mul_add] at h5
    constructor <;> linarith
  exact ⟨_, ⟨(⌊w.re / a + 1 / 2⌋, ⌊w.im / a + 1 / 2⌋), rfl⟩,
    mem_square.2 ⟨key w.re, key w.im⟩⟩

private theorem disjoint_square {a : ℝ} (ha : 0 < a) :
    (lattice a).PairwiseDisjoint (square a) := by
  rintro x ⟨⟨k, l⟩, rfl⟩ y ⟨⟨k', l'⟩, rfl⟩ hxy
  refine disjoint_left.2 fun w hx hy ↦ hxy ?_
  rw [mem_square] at hx hy
  have key (i j : ℤ) (t : ℝ) (h1 : a * i - a / 2 ≤ t) (h2 : t < a * i + a / 2)
      (h3 : a * j - a / 2 ≤ t) (h4 : t < a * j + a / 2) : i = j := by
    have h5 : a * ((i : ℝ) - j) < a * 1 := by linarith
    have h6 : a * ((j : ℝ) - i) < a * 1 := by linarith
    have h7 : i - j < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h5 ha.le
    have h8 : j - i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h6 ha.le
    lia
  rw [key k k' w.re hx.1.1 hx.1.2 hy.1.1 hy.1.2, key l l' w.im hx.2.1 hx.2.2 hy.2.1 hy.2.2]

private theorem volume_iUnion_square {a : ℝ} (ha : 0 < a) (F : Finset ℂ) (hF : ↑F ⊆ lattice a) :
    volume (⋃ γ ∈ F, square a γ) = ENNReal.ofReal (a ^ 2 * F.card) := by
  rw [measure_biUnion_finset ((disjoint_square ha).subset hF)
    fun γ _ ↦ measurableSet_square a γ]
  simp only [volume_square ha]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (sq_nonneg a),
    ENNReal.ofReal_natCast]

private theorem volume_ball_eq {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

/-- Lower bound for the number of points of the lattice in a disc. -/
theorem le_ncard_lattice {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (z : ℂ) :
    Real.pi * (r - a) ^ 2 ≤ a ^ 2 * (lattice a ∩ ball z r).ncard := by
  have hfin := finite_lattice_inter_ball ha z r
  have hsub : ball z (r - a) ⊆ ⋃ γ ∈ hfin.toFinset, square a γ := fun w hw ↦ by
    obtain ⟨γ, hγ, hwγ⟩ := exists_mem_square ha w
    refine mem_iUnion₂.2 ⟨γ, hfin.mem_toFinset.2 ⟨hγ, ?_⟩, hwγ⟩
    have h1 := dist_le_of_mem_square hwγ
    rw [dist_comm] at h1
    rw [mem_ball] at hw ⊢
    have := dist_triangle γ w z
    linarith
  have h := measure_mono (μ := volume) hsub
  rw [volume_ball_eq (sub_nonneg.2 har), volume_iUnion_square ha _ (by simp),
    ← ncard_eq_toFinset_card _ hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- Upper bound for the number of points of the lattice in a disc. -/
theorem ncard_lattice_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (z : ℂ) :
    a ^ 2 * (lattice a ∩ ball z r).ncard ≤ Real.pi * (r + a) ^ 2 := by
  have hfin := finite_lattice_inter_ball ha z r
  have hsub : ⋃ γ ∈ hfin.toFinset, square a γ ⊆ ball z (r + a) := by
    refine iUnion₂_subset fun γ hγ w hw ↦ ?_
    have h1 := dist_le_of_mem_square hw
    have h2 := mem_ball.1 (hfin.mem_toFinset.1 hγ).2
    rw [mem_ball]
    have := dist_triangle w γ z
    linarith
  have h := measure_mono (μ := volume) hsub
  rw [volume_ball_eq (by linarith), volume_iUnion_square ha _ (by simp),
    ← ncard_eq_toFinset_card _ hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end MZFock

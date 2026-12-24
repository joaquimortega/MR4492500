/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.Tail

/-!
# Interpolation and Riesz sequences (Section 6)

Sets of interpolation and Riesz sequences of normalized kernels, and Theorem 6.1.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- Interpolation in the Fock space with a bound for the norm. -/
theorem IsInterpolatingFock.exists_constant {Λ : Set ℂ} (h : IsInterpolatingFock Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℂ → ℂ, ∑' w : Λ, ‖a w‖ₑ ^ 2 < ∞ → ∃ f : ℂ → ℂ, MemFock f ∧
      (∀ w ∈ Λ, f w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) = a w) ∧
        fockSq f ≤ ENNReal.ofReal M * ∑' w : Λ, ‖a w‖ₑ ^ 2 := by
  sorry

/-- A set of interpolation is uniformly separated. -/
theorem IsInterpolatingFock.exists_isSeparatedBy {Λ : Set ℂ} (h : IsInterpolatingFock Λ) :
    ∃ δ : ℝ, 0 < δ ∧ IsSeparatedBy δ Λ := by
  sorry

/-- **(17)**: `Λ` is a set of interpolation if and only if the normalized kernels satisfy the lower
Riesz inequality. The upper inequality follows, see `isInterpolatingFock_iff_riesz`. -/
theorem isInterpolatingFock_iff_lowerRiesz {Λ : Set ℂ} :
    IsInterpolatingFock Λ ↔ ∃ A : ℝ, 0 < A ∧ LowerRiesz A fockKernel Λ := by
  sorry

/-- **(17)**: `Λ` is a set of interpolation if and only if the normalized kernels are a Riesz
sequence. -/
theorem isInterpolatingFock_iff_riesz {Λ : Set ℂ} :
    IsInterpolatingFock Λ ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ LowerRiesz A fockKernel Λ ∧ UpperRiesz B fockKernel Λ := by
  sorry

/-- For the kernels of `𝒫ₙ` the lower Riesz inequality with the constant `A` is interpolation with
`‖p‖² ≤ A⁻¹ ‖a‖²`. (The paper writes `A` in place of `A⁻¹` after Definition 6.1.) -/
theorem lowerRiesz_iff_interpolation {n : ℕ} {Λ : Set ℂ} {A : ℝ} (hA : 0 < A) :
    LowerRiesz A (fockKernelN n) Λ ↔ ∀ a : ℂ → ℂ, ∃ p : ℂ[X],
      p.natDegree ≤ n ∧ (∀ w ∈ Λ, p.eval w / (√‖fockKernelN n w w‖ : ℝ) = a w) ∧
        fockSq (fun z ↦ p.eval z) ≤ ENNReal.ofReal A⁻¹ * ∑' w : Λ, ‖a w‖ₑ ^ 2 := by
  sorry

/-- For the kernels of `𝒫ₙ` the upper Riesz inequality is the upper Marcinkiewicz–Zygmund
inequality. -/
theorem upperRiesz_iff_upperMZ {n : ℕ} {Λ : Set ℂ} {B : ℝ} :
    UpperRiesz B (fockKernelN n) Λ ↔ UpperMZ B n Λ := by
  sorry

/-- The Gram matrix `G_{μλ} = ⟨κ_{n,λ}, κ_{n,μ}⟩` of the normalized kernels of `𝒫ₙ`. -/
noncomputable def gramMatrix (n : ℕ) (s : Finset ℂ) : Matrix s s ℂ :=
  fun μ w ↦ fockKernelN n μ w / (√‖fockKernelN n μ μ‖ * √‖fockKernelN n w w‖ : ℝ)

/-- The entries of the Gram matrix are the inner products in the Fock space. -/
theorem gramMatrix_eq_integral (n : ℕ) (s : Finset ℂ) (μ w : s) :
    gramMatrix n s μ w = ∫ z, normKernel (fockKernelN n) w z *
      conj (normKernel (fockKernelN n) μ z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
  sorry

open scoped ComplexOrder in
/-- The condition after Definition 6.1: the lower Riesz inequality with the constant `A` means that
the smallest eigenvalue of the Gram matrix is at least `A`. -/
theorem lowerRiesz_iff_posSemidef {n : ℕ} (s : Finset ℂ) {A : ℝ} :
    LowerRiesz A (fockKernelN n) s ↔ (gramMatrix n s - (A : ℂ) • 1).PosSemidef := by
  sorry

/-- An interpolating set for `𝒫ₙ` has at most `n + 1` points. -/
theorem encard_le_of_lowerRiesz {n : ℕ} {Λ : Set ℂ} {A : ℝ} (hA : 0 < A)
    (h : LowerRiesz A (fockKernelN n) Λ) : Λ.encard ≤ (n + 1 : ℕ) := by
  sorry

/-- The diagonal of the matrix `E` in the proof of Theorem 6.1:
`‖κ_λ - κ_{n,λ}‖² ≤ 2 (1 - Γ(n + 1, π|λ|²) / n!)`. -/
theorem fockSq_normKernel_sub_le (n : ℕ) (w : ℂ) :
    fockSq (fun z ↦ normKernel fockKernel w z - normKernel (fockKernelN n) w z) ≤
      ENNReal.ofReal (2 * (1 - incGamma n (Real.pi * ‖w‖ ^ 2) / n.factorial)) := by
  sorry

/-- **Theorem 6.1**, with the constants: if the normalized kernels of `Λ` are a Riesz sequence with
bounds `A`, `B`, then for `τ` large the normalized kernels of `𝒫ₙ` for the sets `Λ ∩ B_{ρₙ}`,
`πρₙ² = n - √n (√(2 log n) + τ)`, are Riesz sequences with bounds `A/4` and `B + A/4 + √(AB)`. -/
theorem theorem6_1_bounds {Λ : Set ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hl : LowerRiesz A fockKernel Λ) (hu : UpperRiesz B fockKernel Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))).Finite ∧
        LowerRiesz (A / 4) (fockKernelN n) (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))) ∧
          UpperRiesz (B + A / 4 + √(A * B)) (fockKernelN n)
            (Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ))) := by
  sorry

/-- **Theorem 6.1**: if `Λ` is a set of interpolation, then for `τ` large enough the sets
`Λ ∩ B_{ρₙ}`, `πρₙ² = n - √n (√(2 log n) + τ)`, form a uniform interpolating family. -/
theorem theorem6_1 {Λ : Set ℂ} (hΛ : IsInterpolatingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      IsUniformRiesz fun n ↦ Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ)) := by
  sorry

/-- A uniform interpolating family in the sense of Definition 6.1 is one in the sense of the
introduction. -/
theorem IsUniformRiesz.isUniformInterpolating {Λ : ℕ → Set ℂ} (h : IsUniformRiesz Λ) :
    IsUniformInterpolating Λ := by
  sorry

/-- **Theorem 1.2 (i)**. -/
theorem theorem1_2_i {Λ : Set ℂ} (hΛ : IsInterpolatingFock Λ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≥ τ₀,
      IsUniformInterpolating fun n ↦ Λ ∩ fockDisc (n - √n * (√(2 * Real.log n) + τ)) := by
  sorry

end MZFock

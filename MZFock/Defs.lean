/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions

The definitions of K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for
polynomials in Fock space*, Math. Z. 302 (2022), 1409–1428.

Polynomials are `ℂ[X]`, and `𝒫ₙ` is the set of the polynomials `p` with `p.natDegree ≤ n`. Squares
of norms and sampling sums have values in `[0, ∞]`, so that no summability has to be assumed: a
finite upper bound for a sampling sum contains its convergence.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-! ### The Fock space -/

/-- The square of the norm (1) of the Fock space, `‖f‖² = ∫ |f(z)|² e^{-π|z|²} dm(z)`. -/
noncomputable def fockSq (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(Real.pi * ‖z‖ ^ 2)))

/-- The Fock space `ℱ²`: the entire functions with finite norm. -/
structure MemFock (f : ℂ → ℂ) : Prop where
  /-- `f` is entire. -/
  differentiable : Differentiable ℂ f
  /-- `f` has finite norm. -/
  fockSq_lt_top : fockSq f < ∞

/-- The reproducing kernel of the Fock space, `k(z, w) = e^{π z w̄}`. -/
noncomputable def fockKernel (z w : ℂ) : ℂ := Complex.exp (Real.pi * z * conj w)

/-- The reproducing kernel (3) of `𝒫ₙ`, `kₙ(z, w) = ∑_{k ≤ n} (π z w̄)ᵏ / k!`. -/
noncomputable def fockKernelN (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (Real.pi * z * conj w) ^ k / (k.factorial : ℂ)

/-- The normalized monomial `e_k(z) = (πᵏ / k!)^{1/2} zᵏ`. -/
noncomputable def monomialFock (k : ℕ) (z : ℂ) : ℂ :=
  (√(Real.pi ^ k / k.factorial) : ℝ) * z ^ k

/-- The normalized kernel `κ_w(z) = K(z, w) / K(w, w)^{1/2}`. -/
noncomputable def normKernel (K : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ := K z w / (√‖K w w‖ : ℝ)

/-- The closed disc `B_ρ` with centre `0` and `π ρ² = x`. It is empty for `x < 0`. -/
def fockDisc (x : ℝ) : Set ℂ := {z | Real.pi * ‖z‖ ^ 2 ≤ x}

/-! ### The incomplete gamma function -/

/-- The incomplete gamma function (4) for integers, `Γ(n + 1, x) = ∫_x^∞ tⁿ e^{-t} dt`. -/
noncomputable def incGamma (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi x, t ^ n * Real.exp (-t)

/-- The analytic extension of `x ↦ Γ(n + 1, x)` to the complex plane: the integral of `tⁿ e^{-t}`
over the half-line `ζ + [0, ∞)`. -/
noncomputable def incGammaC (n : ℕ) (ζ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (ζ + t) ^ n * Complex.exp (-(ζ + t))

/-- The lower incomplete gamma function (5), `γ(n + 1, x) = ∫_0^x tⁿ e^{-t} dt`. -/
noncomputable def lowerGamma (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ n * Real.exp (-t)

/-- The complementary error function, `erfc(y) = (2/√π) ∫_y^∞ e^{-t²} dt`. -/
noncomputable def erfc (y : ℝ) : ℝ := 2 / √Real.pi * ∫ t in Ioi y, Real.exp (-t ^ 2)

/-! ### Sampling sets and Marcinkiewicz–Zygmund families -/

/-- The sampling sum `∑_{λ ∈ Λ} |f(λ)|² / K(λ, λ)`. -/
noncomputable def sampleSum (K : ℂ → ℂ → ℂ) (Λ : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' a : Λ, ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ

/-- The sampling inequalities for the Fock space with the bounds `A` and `B`. -/
def SamplingBounds (A B : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock f →
    ENNReal.ofReal A * fockSq f ≤ sampleSum fockKernel Λ f ∧
      sampleSum fockKernel Λ f ≤ ENNReal.ofReal B * fockSq f

/-- `Λ` is a sampling set for the Fock space. -/
def IsSamplingFock (Λ : Set ℂ) : Prop := ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ SamplingBounds A B Λ

/-- The upper Marcinkiewicz–Zygmund inequality with constant `B`, for the degree `n` and the set
`Λ`. -/
def UpperMZ (B : ℝ) (n : ℕ) (Λ : Set ℂ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ n →
    sampleSum (fockKernelN n) Λ (fun z ↦ p.eval z) ≤ ENNReal.ofReal B * fockSq fun z ↦ p.eval z

/-- The lower Marcinkiewicz–Zygmund inequality with constant `A`, for the degree `n` and the set
`Λ`. -/
def LowerMZ (A : ℝ) (n : ℕ) (Λ : Set ℂ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ n →
    ENNReal.ofReal A * fockSq (fun z ↦ p.eval z) ≤ sampleSum (fockKernelN n) Λ fun z ↦ p.eval z

/-- `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in the Fock space, see (2). -/
def IsMZFamily (Λ : ℕ → Set ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (Λ n).Finite ∧ LowerMZ A n (Λ n) ∧ UpperMZ B n (Λ n)

/-! ### Interpolation -/

/-- `Λ` is a set of interpolation for the Fock space: for every `a ∈ ℓ²(Λ)` there is `f ∈ ℱ²` with
`f(λ) e^{-π|λ|²/2} = a_λ`. -/
def IsInterpolatingFock (Λ : Set ℂ) : Prop :=
  ∀ a : ℂ → ℂ, ∑' w : Λ, ‖a w‖ₑ ^ 2 < ∞ →
    ∃ f : ℂ → ℂ, MemFock f ∧ ∀ w ∈ Λ, f w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) = a w

/-- `(Λₙ)` is a uniform interpolating family, as in the introduction: for every `a ∈ ℓ²(Λₙ)` there
is `p ∈ 𝒫ₙ` with `p(λ) kₙ(λ, λ)^{-1/2} = a_λ` and `‖p‖² ≤ M ‖a‖²`. -/
def IsUniformInterpolating (Λ : ℕ → Set ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (Λ n).Finite ∧ ∀ a : ℂ → ℂ, ∃ p : ℂ[X],
    p.natDegree ≤ n ∧ (∀ w ∈ Λ n, p.eval w / (√‖fockKernelN n w w‖ : ℝ) = a w) ∧
      fockSq (fun z ↦ p.eval z) ≤ ENNReal.ofReal M * ∑' w : Λ n, ‖a w‖ₑ ^ 2

/-- The lower inequality in (17) and (18): `A ‖a‖² ≤ ‖∑ a_λ κ_λ‖²` for the normalized kernels of the
points of `Λ` and all `a` with finite support. -/
def LowerRiesz (A : ℝ) (K : ℂ → ℂ → ℂ) (Λ : Set ℂ) : Prop :=
  ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ a : ℂ → ℂ,
    ENNReal.ofReal (A * ∑ w ∈ s, ‖a w‖ ^ 2) ≤ fockSq fun z ↦ ∑ w ∈ s, a w * normKernel K w z

/-- The upper inequality in (17) and (18): `‖∑ a_λ κ_λ‖² ≤ B ‖a‖²` for the normalized kernels of the
points of `Λ` and all `a` with finite support. -/
def UpperRiesz (B : ℝ) (K : ℂ → ℂ → ℂ) (Λ : Set ℂ) : Prop :=
  ∀ s : Finset ℂ, ↑s ⊆ Λ → ∀ a : ℂ → ℂ,
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel K w z) ≤ ENNReal.ofReal (B * ∑ w ∈ s, ‖a w‖ ^ 2)

/-- `(Λₙ)` is a uniform interpolating family in the sense of Definition 6.1: the normalized kernels
of `𝒫ₙ` at the points of `Λₙ` are Riesz sequences with bounds that do not depend on `n`. -/
def IsUniformRiesz (Λ : ℕ → Set ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (Λ n).Finite ∧ LowerRiesz A (fockKernelN n) (Λ n) ∧ UpperRiesz B (fockKernelN n) (Λ n)

/-! ### Separation and densities -/

/-- `Λ` is uniformly separated with separation `δ`. -/
def IsSeparatedBy (δ : ℝ) (Λ : Set ℂ) : Prop := ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b

/-- `Λ` is relatively separated: a finite union of uniformly separated sets. -/
def IsRelativelySeparated (Λ : Set ℂ) : Prop :=
  ∃ (K : ℕ) (δ : ℝ) (P : Fin K → Set ℂ), 0 < δ ∧ (∀ i, IsSeparatedBy δ (P i)) ∧ ⋃ i, P i = Λ

/-- The lower Beurling density `D⁻(Λ) = liminf_{r → ∞} inf_z #(Λ ∩ B(z, r)) / |B(z, r)|`. -/
noncomputable def lowerBeurling (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, ((Λ ∩ closedBall z r).encard : ℝ≥0∞) / volume (closedBall z r))
    atTop

/-- The upper Beurling density `D⁺(Λ) = limsup_{r → ∞} sup_z #(Λ ∩ B(z, r)) / |B(z, r)|`. -/
noncomputable def upperBeurling (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, ((Λ ∩ closedBall z r).encard : ℝ≥0∞) / volume (closedBall z r))
    atTop

/-! ### Weak limits -/

/-- `(Λₙ)` converges weakly to `Λ`, Section 5: for every compact disc `B` the Hausdorff distance
between `(Λₙ ∩ B) ∪ ∂B` and `(Λ ∩ B) ∪ ∂B` tends to `0`. -/
def WeaklyConverges (Λ : ℕ → Set ℂ) (L : Set ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 < r →
    Tendsto (fun n ↦ hausdorffDist (Λ n ∩ closedBall c r ∪ sphere c r)
      (L ∩ closedBall c r ∪ sphere c r)) atTop (𝓝 0)

/-! ### The Bargmann transform and Gabor frames -/

/-- The Bargmann transform `B f(z) = 2^{1/4} ∫ f(t) e^{2πzt - πt²} dt e^{-πz²/2}`. -/
noncomputable def bargmann (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) *
    (∫ t : ℝ, f t * Complex.exp (2 * Real.pi * z * t - Real.pi * t ^ 2)) *
      Complex.exp (-(Real.pi * z ^ 2 / 2))

/-- The time-frequency shift `φ_z(t) = e^{-2πiyt} e^{-π(t-x)²}`, `z = x + iy`, of the Gaussian, see
Section 7. -/
noncomputable def gaussianShift (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * z.im * t)) * Real.exp (-(Real.pi * (t - z.re) ^ 2))

/-- The time-frequency shift `g_z(t) = e^{2πiξt} g(t - x)`, `z = (x, ξ)`, as in the introduction. -/
noncomputable def timeFreqShift (g : ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z.im * t) * g (t - z.re)

/-- The normalized Hermite function `h_k(t) = c_k e^{πt²} (d/dt)ᵏ e^{-2πt²}`, with
`c_k = (-1)ᵏ 2^{1/4} (2π)^{-k} (πᵏ / k!)^{1/2}`. -/
noncomputable def hermiteFun (k : ℕ) (t : ℝ) : ℂ :=
  ((-1) ^ k * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi) ^ k * √(Real.pi ^ k / k.factorial) *
    (Real.exp (Real.pi * t ^ 2) *
      iteratedDeriv k (fun s : ℝ ↦ Real.exp (-(2 * Real.pi * s ^ 2))) t) : ℝ)

/-- The space `Vₙ` spanned by the Hermite functions `h_0, …, h_n`. -/
noncomputable def hermiteSpan (n : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (hermiteFun '' {k | k ≤ n})

/-- The square of the norm of `L²(ℝ)`. -/
noncomputable def lineSq (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ t, ‖f t‖ₑ ^ 2

/-- The frame inequalities `A ‖f‖² ≤ ∑_{λ ∈ Λ} |⟨f, g_λ⟩|² ≤ B ‖f‖²` in `L²(ℝ)` for the function
`f` and the family `g`. -/
def FrameBoundsAt (A B : ℝ) (g : ℂ → ℝ → ℂ) (Λ : Set ℂ) (f : ℝ → ℂ) : Prop :=
  ENNReal.ofReal A * lineSq f ≤ ∑' w : Λ, ‖∫ t, f t * conj (g w t)‖ₑ ^ 2 ∧
    ∑' w : Λ, ‖∫ t, f t * conj (g w t)‖ₑ ^ 2 ≤ ENNReal.ofReal B * lineSq f

/-- `{g_λ : λ ∈ Λ}` is a frame for `L²(ℝ)`. -/
def IsFrame (g : ℂ → ℝ → ℂ) (Λ : Set ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f : ℝ → ℂ, MemLp f 2 → FrameBoundsAt A B g Λ f

end MZFock

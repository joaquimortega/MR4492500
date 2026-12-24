/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling hypersurfaces for the
Bargmann-Fock space in higher dimensions*, Math. Ann. **335** (2006), 79–107 (MR2217685).

This file imports only `Mathlib` and contains every definition used in the statements of the main
theorems. It is copied verbatim into `FHChallenge.lean`, the self-contained file checked by
`lake comparator`.

## Conventions

* A hypersurface is given, as in the paper (p. 80), by a defining function: `W = {T = 0}` with `T`
  entire and `dT ≠ 0` on `W` (`IsDefining`).
* `levi u z v = (∂∂̄u)(v, v̄)` is the Levi form `∑ ∂²u/∂zᵢ∂z̄ⱼ vᵢ v̄ⱼ`; for `u = ‖z‖²` it is `‖v‖²`.
  Inequalities between `(1,1)`-forms are tested on the vectors `v`.
* `√-1 ∂∂̄φ ≃ ω` is understood in the sense of currents (`IsWeight`), as in the paper.
* `ωⁿ` and `ωⁿ⁻¹` are replaced by Lebesgue measure and by the Hausdorff measure of real dimension
  `2n - 2`, which are constant multiples of them on `ℂⁿ` and on `W`.
* Norms, masses and densities take values in `[0, ∞]`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FH

/-- The space `ℂⁿ` with its Euclidean norm. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-! ## The Levi form and plurisubharmonic weights -/

/-- The Levi form `(∂∂̄u)(v, v̄) = ¼ (D²u(v, v) + D²u(iv, iv))` of `u` at `z`. -/
def levi (u : Cn n → ℝ) (z v : Cn n) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) z v v + fderiv ℝ (fderiv ℝ u) z (I • v) (I • v)) / 4

/-- `χ` is a real test function on the open set `U`: smooth, with compact support in `U`. -/
structure IsTest (U : Set (Cn n)) (χ : Cn n → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) χ
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ U

/-- The standing hypothesis on the weight (p. 79): `m ω ≤ √-1 ∂∂̄φ ≤ M ω` in the sense of currents,
with `m > 0`. A plurisubharmonic function with these bounds is itself continuous, so continuity is
not a restriction. -/
structure IsWeight (m M : ℝ) (φ : Cn n → ℝ) : Prop where
  continuous : Continuous φ
  pos : 0 < m
  le_integral : ∀ χ : Cn n → ℝ, IsTest univ χ → (∀ z, 0 ≤ χ z) → ∀ v : Cn n,
    m * ‖v‖ ^ 2 * ∫ z, χ z ≤ ∫ z, φ z * levi χ z v
  integral_le : ∀ χ : Cn n → ℝ, IsTest univ χ → (∀ z, 0 ≤ χ z) → ∀ v : Cn n,
    ∫ z, φ z * levi χ z v ≤ M * ‖v‖ ^ 2 * ∫ z, χ z

/-! ## Hypersurfaces -/

/-- `T` is a defining function of the smooth hypersurface `W = {T = 0}` (p. 80): `T` is entire and
`dT` does not vanish on `W`. -/
structure IsDefining (T : Cn n → ℂ) : Prop where
  differentiable : Differentiable ℂ T
  fderiv_ne_zero : ∀ z, T z = 0 → fderiv ℂ T z ≠ 0

/-- The hypersurface `W = {T = 0}`. -/
def zeroSet (T : Cn n → ℂ) : Set (Cn n) :=
  {z | T z = 0}

/-- Uniform flatness, condition (F) of Section 3 (p. 83), with thickness `ε`: the map
`(w, ν) ↦ w + ν` is injective on the vectors `ν` normal to `W` at `w` with `‖ν‖ < ε`. This is the
part of "`N_ε(W)` is a tubular neighbourhood of `W`" that the proofs use. -/
structure IsUniformlyFlat (ε : ℝ) (T : Cn n → ℂ) : Prop where
  pos : 0 < ε
  injective : ∀ w₁ ∈ zeroSet T, ∀ w₂ ∈ zeroSet T,
    ∀ ν₁ ∈ (fderiv ℂ T w₁).toLinearMap.kerᗮ, ∀ ν₂ ∈ (fderiv ℂ T w₂).toLinearMap.kerᗮ,
      ‖ν₁‖ < ε → ‖ν₂‖ < ε → w₁ + ν₁ = w₂ + ν₂ → w₁ = w₂

/-- `f` is a holomorphic function on the hypersurface `W = {T = 0}`: near each point of `W` it is
the restriction of a holomorphic function of the ambient space. Only the values of `f` on `W`
matter. -/
def IsHolomorphicOn (T : Cn n → ℂ) (f : Cn n → ℂ) : Prop :=
  ∀ w ∈ zeroSet T, ∃ F : Cn n → ℂ, AnalyticAt ℂ F w ∧ ∀ᶠ z in 𝓝 w, z ∈ zeroSet T → F z = f z

/-- The area measure of `W = {T = 0}`: the Hausdorff measure of real dimension `2n - 2`. -/
def area (T : Cn n → ℂ) : Measure (Cn n) :=
  (Measure.hausdorffMeasure (2 * n - 2 : ℝ)).restrict (zeroSet T)

/-! ## Densities -/

/-- The mass of the positive current `√-1 ∂∂̄u (v, v̄)` in the ball `B(z, r)`: the supremum of
`∫ u ∂ᵥ∂̄ᵥχ` over the test functions `0 ≤ χ ≤ 1` on the ball. For `u = log |T|` it is
`Vol(B(z, r)) Υ_W(z, r)(v, v)` (p. 80), for `u = φ` it is `Vol(B(z, r)) √-1∂∂̄φ_r(v, v)`. -/
def leviMass (u : Cn n → ℝ) (z : Cn n) (r : ℝ) (v : Cn n) : ℝ≥0∞ :=
  ⨆ (χ : Cn n → ℝ) (_ : IsTest (ball z r) χ) (_ : ∀ x, χ x ∈ Icc (0 : ℝ) 1),
    ENNReal.ofReal (∫ x, u x * levi χ x v)

/-- The density `D(W, z, r) = sup_v Υ_W(z, r)(v, v) / √-1∂∂̄φ_r(v, v)` (p. 81). -/
def density (φ : Cn n → ℝ) (T : Cn n → ℂ) (z : Cn n) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (v : Cn n) (_ : v ≠ 0), leviMass (fun x ↦ Real.log ‖T x‖) z r v / leviMass φ z r v

/-- The upper density `D⁺(W) = limsup_{r → ∞} sup_z D(W, z, r)` (p. 81). -/
def upperDensity (φ : Cn n → ℝ) (T : Cn n → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z, density φ T z r) atTop

/-- The lower density `D⁻(W) = liminf_{r → ∞} inf_z D(W, z, r)` (p. 81). -/
def lowerDensity (φ : Cn n → ℝ) (T : Cn n → ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z, density φ T z r) atTop

/-! ## The spaces, interpolation and sampling -/

/-- The norm of `BF^p_φ(ℂⁿ)` (p. 79): `(∫ |F|^p e^{-pφ})^{1/p}`, and `sup |F| e^{-φ}` for
`p = ∞`. -/
def fockNorm (φ : Cn n → ℝ) (p : ℝ≥0∞) (F : Cn n → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ z, ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))
  else eLpNorm (fun z ↦ ‖F z‖ * Real.exp (-φ z)) p volume

/-- `F ∈ BF^p_φ(ℂⁿ)`: `F` is entire with finite norm. -/
def MemFock (φ : Cn n → ℝ) (p : ℝ≥0∞) (F : Cn n → ℂ) : Prop :=
  Differentiable ℂ F ∧ fockNorm φ p F < ∞

/-- The norm of `bf^p_φ(W)` (p. 80): `(∫_W |f|^p e^{-pφ})^{1/p}` with respect to the area of `W`,
and `sup_W |f| e^{-φ}` for `p = ∞`. -/
def traceNorm (φ : Cn n → ℝ) (p : ℝ≥0∞) (T : Cn n → ℂ) (f : Cn n → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ z ∈ zeroSet T, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
  else eLpNorm (fun z ↦ ‖f z‖ * Real.exp (-φ z)) p (area T)

/-- `W = {T = 0}` is an interpolation hypersurface for `BF^p_φ` (p. 80): every `f ∈ bf^p_φ(W)` is
the restriction of some `F ∈ BF^p_φ(ℂⁿ)`. -/
def IsInterpolating (φ : Cn n → ℝ) (p : ℝ≥0∞) (T : Cn n → ℂ) : Prop :=
  ∀ f : Cn n → ℂ, IsHolomorphicOn T f → traceNorm φ p T f < ∞ →
    ∃ F : Cn n → ℂ, MemFock φ p F ∧ ∀ z ∈ zeroSet T, F z = f z

/-- `W = {T = 0}` is a sampling hypersurface for `BF^p_φ` (p. 80, (1)): the norms of `F` on `ℂⁿ`
and on `W` are comparable for `F ∈ BF^p_φ(ℂⁿ)`. -/
def IsSampling (φ : Cn n → ℝ) (p : ℝ≥0∞) (T : Cn n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ F : Cn n → ℂ, MemFock φ p F →
    fockNorm φ p F ≤ C * traceNorm φ p T F ∧ traceNorm φ p T F ≤ C * fockNorm φ p F

/-! ## Sequences (Section 7) -/

/-- The norm of `ℓ^p_φ(Σ)` (p. 102). -/
def seqNorm (φ : Cn n → ℝ) (p : ℝ≥0∞) (S : Set (Cn n)) (a : Cn n → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ s ∈ S, ENNReal.ofReal (‖a s‖ * Real.exp (-φ s))
  else (∑' s : S, ENNReal.ofReal (‖a s‖ * Real.exp (-φ s)) ^ p.toReal) ^ (1 / p.toReal)

/-- `Σ` is an interpolation sequence for `BF^p_φ` (p. 103). -/
def IsInterpolatingSeq (φ : Cn n → ℝ) (p : ℝ≥0∞) (S : Set (Cn n)) : Prop :=
  ∀ a : Cn n → ℂ, seqNorm φ p S a < ∞ → ∃ F : Cn n → ℂ, MemFock φ p F ∧ ∀ s ∈ S, F s = a s

/-- `Σ` is a sampling sequence for `BF^p_φ` (p. 103). -/
def IsSamplingSeq (φ : Cn n → ℝ) (p : ℝ≥0∞) (S : Set (Cn n)) : Prop :=
  ∃ C : ℝ≥0, ∀ F : Cn n → ℂ, MemFock φ p F →
    fockNorm φ p F ≤ C * seqNorm φ p S F ∧ seqNorm φ p S F ≤ C * fockNorm φ p F

/-- `Γ ⊆ ℂ` is uniformly separated with constant `δ`. -/
def IsSeparated (δ : ℝ) (Γ : Set ℂ) : Prop :=
  0 < δ ∧ ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b

/-- The sequence `Σ = {(γ, λ) ; γ ∈ Γ, λ ∈ Λ_γ}` of points on the parallel lines `{γ} × ℂ` of `ℂ²`
(p. 104). -/
def lineSeq (Γ : Set ℂ) (Λ : ℂ → Set ℂ) : Set (Cn 2) :=
  {x | x 0 ∈ Γ ∧ x 1 ∈ Λ (x 0)}

/-- The matrix `(∂²φ/∂zᵢ∂z̄ⱼ)` of the Levi form of a `C²` function. -/
def leviMatrix (φ : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦
    let D (v w : Cn n) : ℝ := fderiv ℝ (fderiv ℝ φ) z v w
    let e (k : Fin n) : Cn n := EuclideanSpace.single k 1
    ((D (e i) (e j) + D (I • e i) (I • e j) : ℝ) + (D (e i) (I • e j) - D (I • e i) (e j) : ℝ) * I)
      / 4

/-- The number of points of `Γ` in the disc `D(z, r)`. (The value is `0` if there are infinitely
many points; this does not happen for the separated sets considered here.) -/
def count (Γ : Set ℂ) (z : ℂ) (r : ℝ) : ℝ :=
  (Γ ∩ ball z r).ncard

/-- The mass `∫_{D(w, r)} ∂²φ/∂w∂w̄ (γ, ·)` of the weight `φ(γ, ·)` on the line `{γ} × ℂ`. -/
def lineMass (φ : Cn 2 → ℝ) (γ w : ℂ) (r : ℝ) : ℝ :=
  ∫ ζ in ball w r, (leviMatrix φ !₂[γ, ζ] 1 1).re

end FH

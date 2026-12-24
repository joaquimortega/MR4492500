/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZFock.FockNorm
public import MZFock.HilbertTools

/-!
# The Fock space as a Hilbert space

The map `c ↦ ∑ c_k e_k` identifies `ℓ²` with the Fock space, and the polynomials of degree at most
`n` with `ℂⁿ⁺¹`. The value at `z` is the inner product with the vector of the kernel.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- The conjugates of the values `e_k(w)` are square summable. -/
theorem memℓp_kernelVec (w : ℂ) : Memℓp (fun k : ℕ ↦ conj (monomialFock k w)) 2 := by
  sorry

/-- The truncated sequence is square summable. -/
theorem memℓp_kernelVecTrunc (n : ℕ) (w : ℂ) :
    Memℓp (fun k : ℕ ↦ if k ≤ n then conj (monomialFock k w) else 0) 2 := by
  sorry

/-- The vector of `ℓ²` which represents the kernel `k(·, w)`: its coordinates are the conjugates of
`e_k(w)`. -/
noncomputable def kernelVec (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ conj (monomialFock k w), memℓp_kernelVec w⟩

/-- The coordinates of `kernelVec`. -/
theorem kernelVec_apply (w : ℂ) (k : ℕ) : kernelVec w k = conj (monomialFock k w) := rfl

/-- The entire function `∑ c_k e_k`. -/
noncomputable def ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ℂ := inner ℂ (kernelVec z) c

/-- The power series of `ofL2 c`. -/
theorem hasSum_ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    HasSum (fun k ↦ c k * monomialFock k z) (ofL2 c z) := by
  sorry

/-- The Fock space is the image of `ℓ²`. -/
theorem memFock_iff_exists_ofL2 {f : ℂ → ℂ} : MemFock f ↔ ∃ c, f = ofL2 c := by
  sorry

/-- `ofL2` is additive. -/
theorem ofL2_add (c d : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (c + d) z = ofL2 c z + ofL2 d z := by
  sorry

/-- `ofL2` is homogeneous. -/
theorem ofL2_smul (a : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (a • c) z = a * ofL2 c z := by
  sorry

/-- `ofL2` is injective. -/
theorem ofL2_injective : Function.Injective ofL2 := by
  sorry

/-- `ofL2` is an isometry. -/
theorem fockSq_ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) : fockSq (ofL2 c) = ENNReal.ofReal (‖c‖ ^ 2) := by
  sorry

/-- The inner product of the Fock space is the one of `ℓ²`. -/
theorem integral_ofL2_mul_conj (c d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∫ z, ofL2 c z * conj (ofL2 d z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = inner ℂ d c := by
  sorry

/-- The reproducing property in `ℓ²`: `⟨k_z, k_w⟩ = k(z, w)`. -/
theorem inner_kernelVec (z w : ℂ) : inner ℂ (kernelVec z) (kernelVec w) = fockKernel z w := by
  sorry

/-- The vector of `ℂⁿ⁺¹` which represents the kernel `kₙ(·, w)`. -/
noncomputable def kernelVecN (n : ℕ) (w : ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦ conj (monomialFock k w)

/-- The polynomial `∑_{k ≤ n} c_k e_k`. -/
noncomputable def polyOfVec {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) : ℂ[X] :=
  ∑ k : Fin (n + 1),
    Polynomial.monomial (k : ℕ) (c k * (√(Real.pi ^ (k : ℕ) / (k : ℕ).factorial) : ℝ))

/-- The degree of `polyOfVec c`. -/
theorem natDegree_polyOfVec_le {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) :
    (polyOfVec c).natDegree ≤ n := by
  sorry

/-- The values of `polyOfVec c`. -/
theorem eval_polyOfVec {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) (z : ℂ) :
    (polyOfVec c).eval z = inner ℂ (kernelVecN n z) c := by
  sorry

/-- `polyOfVec` is an isometry. -/
theorem fockSq_polyOfVec {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) :
    fockSq (fun z ↦ (polyOfVec c).eval z) = ENNReal.ofReal (‖c‖ ^ 2) := by
  sorry

/-- Every polynomial of degree at most `n` is of the form `polyOfVec c`. -/
theorem exists_eq_polyOfVec {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ c : EuclideanSpace ℂ (Fin (n + 1)), p = polyOfVec c := by
  sorry

/-- The reproducing property in `ℂⁿ⁺¹`: `⟨k_{n,z}, k_{n,w}⟩ = kₙ(z, w)`. -/
theorem inner_kernelVecN (n : ℕ) (z w : ℂ) :
    inner ℂ (kernelVecN n z) (kernelVecN n w) = fockKernelN n z w := by
  sorry

/-- The kernel `kₙ(·, w)` is a polynomial of degree at most `n` with `‖kₙ(·, w)‖² = kₙ(w, w)`. -/
theorem exists_polynomial_fockKernelN (n : ℕ) (w : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z, p.eval z = fockKernelN n z w) ∧
      fockSq (fun z ↦ p.eval z) = ‖fockKernelN n w w‖ₑ := by
  sorry

/-- The vector of `ℓ²` which represents the kernel `kₙ(·, w)`: the truncation of `kernelVec w`. -/
noncomputable def kernelVecTrunc (n : ℕ) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ if k ≤ n then conj (monomialFock k w) else 0, memℓp_kernelVecTrunc n w⟩

/-- The function represented by `kernelVecTrunc n w` is `kₙ(·, w)`. -/
theorem ofL2_kernelVecTrunc (n : ℕ) (w z : ℂ) :
    ofL2 (kernelVecTrunc n w) z = fockKernelN n z w := by
  sorry

/-- The norm of a combination of normalized kernels of the Fock space, in `ℓ²`. -/
theorem fockSq_sum_normKernel (s : Finset ℂ) (a : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel fockKernel w z) =
      ENNReal.ofReal
        (‖∑ w ∈ s, a w • ((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w‖ ^ 2) := by
  sorry

/-- The norm of a combination of normalized kernels of `𝒫ₙ`, at the points `v w`, in `ℓ²`. -/
theorem fockSq_sum_normKernel_trunc (n : ℕ) (s : Finset ℂ) (a v : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) (v w) z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • ((√‖fockKernelN n (v w) (v w)‖)⁻¹ : ℂ) •
        kernelVecTrunc n (v w)‖ ^ 2) := by
  sorry

/-- `⟨k_{n,z}, k_{n,w}⟩ = kₙ(z, w)` in `ℓ²`. -/
theorem inner_kernelVecTrunc (n : ℕ) (z w : ℂ) :
    inner ℂ (kernelVecTrunc n z) (kernelVecTrunc n w) = fockKernelN n z w := by
  sorry

/-! ### Properties of the reproducing kernels -/

/-- The monomials `e_k` are orthonormal. -/
theorem integral_monomialFock_mul_conj (j k : ℕ) :
    ∫ z, monomialFock j z * conj (monomialFock k z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      if j = k then 1 else 0 := by
  sorry

/-- `k(z, w) = e^{π z w̄}` is the reproducing kernel of the Fock space. -/
theorem integral_mul_conj_fockKernel {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ∫ z, f z * conj (fockKernel z w) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = f w := by
  sorry

/-- `kₙ` is the reproducing kernel of `𝒫ₙ`. -/
theorem integral_mul_conj_fockKernelN {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ∫ z, p.eval z * conj (fockKernelN n z w) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = p.eval w := by
  sorry

/-- The kernels `kₙ` converge to `k`. -/
theorem tendsto_fockKernelN (z w : ℂ) :
    Tendsto (fun n ↦ fockKernelN n z w) atTop (𝓝 (fockKernel z w)) := by
  sorry

/-- `|p(λ)|² ≤ ‖p‖² kₙ(λ, λ)` for `p ∈ 𝒫ₙ`. -/
theorem enorm_eval_sq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ₑ ^ 2 ≤ fockSq (fun z ↦ p.eval z) * ‖fockKernelN n w w‖ₑ := by
  sorry

/-- `|f(λ)|² ≤ ‖f‖² k(λ, λ)` in the Fock space. -/
theorem enorm_sq_le {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ‖f w‖ₑ ^ 2 ≤ fockSq f * ‖fockKernel w w‖ₑ := by
  sorry

/-- The function `|f(z)| e^{-π|z|²/2}` satisfies a Lipschitz condition. -/
theorem abs_norm_mul_exp_sub_le {f : ℂ → ℂ} (hf : MemFock f) (z w : ℂ) :
    |‖f z‖ * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) - ‖f w‖ * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2))| ≤
      √Real.pi * ‖z - w‖ * √(fockSq f).toReal := by
  sorry

end MZFock

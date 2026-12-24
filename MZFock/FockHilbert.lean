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

## Implementation notes

The integrals `∫ f ḡ e^{-π|z|²}` are computed from the linear isometry `c ↦ (ofL2 c) e^{-π|·|²/2}`
of `ℓ²` into `L²(ℂ)`, so that no orthogonality of monomials is integrated directly.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZFock

/-- `|e_k(w)|² = (π|w|²)ᵏ / k!`. -/
private theorem norm_sq_monomialFock (k : ℕ) (w : ℂ) :
    ‖monomialFock k w‖ ^ 2 = (Real.pi * ‖w‖ ^ 2) ^ k / k.factorial := by
  rw [monomialFock, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    mul_comm k 2, pow_mul, mul_pow]
  ring

/-- The conjugates of the values `e_k(w)` are square summable. -/
theorem memℓp_kernelVec (w : ℂ) : Memℓp (fun k : ℕ ↦ conj (monomialFock k w)) 2 := by
  refine memℓp_gen ?_
  simpa [norm_sq_monomialFock] using Real.summable_pow_div_factorial (Real.pi * ‖w‖ ^ 2)

/-- The truncated sequence is square summable. -/
theorem memℓp_kernelVecTrunc (n : ℕ) (w : ℂ) :
    Memℓp (fun k : ℕ ↦ if k ≤ n then conj (monomialFock k w) else 0) 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  rw [ite_eq_right (by omega)]
  simp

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
  refine (lp.hasSum_inner (𝕜 := ℂ) (kernelVec z) c).congr_fun fun k ↦ ?_
  rw [RCLike.inner_apply, kernelVec_apply, Complex.conj_conj]

/-- A power series which converges in the whole plane is entire. -/
private theorem differentiable_of_hasSum_pow {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z)) : Differentiable ℂ f := by
  intro z
  set R : ℝ := ‖z‖ + 1 with hR
  have hsum : Summable fun k ↦ ‖a k * (R : ℂ) ^ k‖ := (hf R).summable.norm
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' k, a k * w ^ k) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun k ↦ by fun_prop) isOpen_ball fun k w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  have he : f = fun w ↦ ∑' k, a k * w ^ k := funext fun w ↦ (hf w).tsum_eq.symm
  rw [he]
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by simp [hR]))

/-- The power series of `ofL2 c`, with its Taylor coefficients. -/
private theorem hasSum_ofL2_pow (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    HasSum (fun k ↦ (c k * (√(Real.pi ^ k / k.factorial) : ℝ)) * z ^ k) (ofL2 c z) := by
  simpa only [monomialFock, mul_assoc] using hasSum_ofL2 c z

/-- `‖c‖² = ∑ |c_k|²` in `ℓ²`. -/
private theorem hasSum_norm_sq (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k ↦ ‖c k‖ ^ 2) (‖c‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) c

/-- `ofL2` is an isometry (used before its public statement). -/
private theorem fockSq_ofL2_aux (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    fockSq (ofL2 c) = ENNReal.ofReal (‖c‖ ^ 2) := by
  rw [fockSq_of_hasSum (hasSum_ofL2_pow c), ← (hasSum_norm_sq c).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hasSum_norm_sq c).summable]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

/-- The Fock space is the image of `ℓ²`. -/
theorem memFock_iff_exists_ofL2 {f : ℂ → ℂ} : MemFock f ↔ ∃ c, f = ofL2 c := by
  constructor
  · intro hf
    set a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 with ha
    have hs : ∀ z, HasSum (fun k ↦ a k * z ^ k) (f z) := fun z ↦ by
      refine (Complex.hasSum_taylorSeries_of_entire hf.differentiable 0 z).congr_fun fun k ↦ ?_
      simp only [ha, sub_zero, smul_eq_mul]
      ring
    set d : ℕ → ℂ := fun k ↦ a k * (√(k.factorial / Real.pi ^ k) : ℝ) with hd
    have hsum : Summable fun k ↦ ‖d k‖ ^ 2 := by
      have hfin := hf.fockSq_lt_top.ne
      rw [fockSq_of_hasSum hs] at hfin
      refine (ENNReal.summable_toReal hfin).congr fun k ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
        ENNReal.toReal_ofReal (by positivity), hd]
      simp only
      rw [norm_mul (a k), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
    have hmem : Memℓp d 2 := memℓp_gen (by simpa using hsum)
    refine ⟨⟨d, hmem⟩, funext fun z ↦ (hs z).unique ?_⟩
    refine (hasSum_ofL2_pow ⟨d, hmem⟩ z).congr_fun fun k ↦ ?_
    have h1 : √(k.factorial / Real.pi ^ k) * √(Real.pi ^ k / k.factorial) = 1 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
      congr 1
      field_simp
    change a k * z ^ k = d k * _ * z ^ k
    rw [hd]
    simp only
    rw [mul_assoc (a k), ← Complex.ofReal_mul, h1, Complex.ofReal_one, mul_one]
  · rintro ⟨c, rfl⟩
    exact ⟨differentiable_of_hasSum_pow (hasSum_ofL2_pow c),
      (fockSq_ofL2_aux c).trans_lt ENNReal.ofReal_lt_top⟩

/-- `ofL2` is additive. -/
theorem ofL2_add (c d : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (c + d) z = ofL2 c z + ofL2 d z := by
  exact inner_add_right _ _ _

/-- `ofL2` is homogeneous. -/
theorem ofL2_smul (a : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) : ofL2 (a • c) z = a * ofL2 c z := by
  exact inner_smul_right _ _ _

/-- `ofL2` is injective. -/
theorem ofL2_injective : Function.Injective ofL2 := by
  intro c d h
  have h0 : ofL2 (c - d) = fun _ ↦ 0 := funext fun z ↦ by
    rw [ofL2, inner_sub_right]
    exact sub_eq_zero.2 (congrFun h z)
  have h1 := fockSq_ofL2_aux (c - d)
  rw [h0] at h1
  simp only [fockSq, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, lintegral_zero] at h1
  have h2 : ‖c - d‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h2 (sq_nonneg _))))

/-- `ofL2` is an isometry. -/
theorem fockSq_ofL2 (c : lp (fun _ : ℕ ↦ ℂ) 2) : fockSq (ofL2 c) = ENNReal.ofReal (‖c‖ ^ 2) := by
  exact fockSq_ofL2_aux c

/-- `(e^{-π|z|²/2})² = e^{-π|z|²}`. -/
private theorem exp_half_mul_exp_half (z : ℂ) :
    Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) =
      Real.exp (-(Real.pi * ‖z‖ ^ 2)) := by
  rw [← Real.exp_add]
  ring_nf

/-- The function `(ofL2 c)(z) e^{-π|z|²/2}` belongs to `L²(ℂ)`, with norm `‖c‖`. -/
private theorem eLpNorm_ofL2_mul_exp (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    eLpNorm (fun z ↦ ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)) 2 volume =
      ENNReal.ofReal ‖c‖ := by
  have h : ∫⁻ z, ‖ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ‖c‖ ^ (2 : ℝ) := by
    simp only [ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← fockSq_ofL2 c, fockSq]
    refine lintegral_congr fun z ↦ ?_
    rw [eNorm_mul, mul_pow, ← ofReal_norm (Complex.ofReal _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq,
      sq (Real.exp _), exp_half_mul_exp_half, ← sq]
  have hc : Continuous (ofL2 c) := (differentiable_of_hasSum_pow (hasSum_ofL2_pow c)).continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (by fun_prop : Continuous _).aestronglyMeasurable,
    ENNReal.toReal_ofNat, h, ← ENNReal.rpow_mul]
  norm_num

/-- The function `(ofL2 c)(z) e^{-π|z|²/2}` belongs to `L²(ℂ)`. -/
private theorem memLp_ofL2_mul_exp (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    MemLp (fun z ↦ ofL2 c z * (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ)) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_ofL2_mul_exp]
  exact ENNReal.ofReal_lt_top

/-- The linear isometry `c ↦ (ofL2 c)(z) e^{-π|z|²/2}` of `ℓ²` into `L²(ℂ)`. -/
private noncomputable def weightedL2 :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun c := (memLp_ofL2_mul_exp c).toLp _
  map_add' c d := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, ofL2_add, add_mul]
  map_smul' a c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, ofL2_smul, smul_eq_mul, mul_assoc]
  norm_map' c := by
    change ‖(memLp_ofL2_mul_exp c).toLp _‖ = ‖c‖
    rw [Lp.norm_toLp, eLpNorm_ofL2_mul_exp, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The inner product of the Fock space is the one of `ℓ²`. -/
theorem integral_ofL2_mul_conj (c d : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∫ z, ofL2 c z * conj (ofL2 d z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = inner ℂ d c := by
  rw [← weightedL2.inner_map_map d c, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ofL2_mul_exp c).coeFn_toLp, (memLp_ofL2_mul_exp d).coeFn_toLp]
    with z h1 h2
  change _ = inner ℂ ((memLp_ofL2_mul_exp d).toLp _ z) ((memLp_ofL2_mul_exp c).toLp _ z)
  rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← exp_half_mul_exp_half,
    Complex.ofReal_mul]
  ring

/-- `conj (e_k(w)) e_k(z) = (π z w̄)ᵏ / k!`. -/
private theorem conj_monomialFock_mul (k : ℕ) (z w : ℂ) :
    conj (monomialFock k w) * monomialFock k z = (Real.pi * z * conj w) ^ k / k.factorial := by
  have h : ((√(Real.pi ^ k / k.factorial) : ℝ) : ℂ) * (√(Real.pi ^ k / k.factorial) : ℝ) =
      (Real.pi : ℂ) ^ k / k.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [monomialFock, monomialFock, map_mul, map_pow, Complex.conj_ofReal, mul_mul_mul_comm, h,
    mul_pow, mul_pow]
  ring

/-- The reproducing property in `ℓ²`: `⟨k_z, k_w⟩ = k(z, w)`. -/
theorem inner_kernelVec (z w : ℂ) : inner ℂ (kernelVec z) (kernelVec w) = fockKernel z w := by
  have h := hasSum_ofL2 (kernelVec w) z
  have h2 : HasSum (fun k ↦ kernelVec w k * monomialFock k z) (fockKernel z w) := by
    rw [fockKernel, Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun k ↦ ?_
    rw [kernelVec_apply, conj_monomialFock_mul]
  exact h.unique h2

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
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 k.isLt)

/-- The values of `polyOfVec c`. -/
theorem eval_polyOfVec {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) (z : ℂ) :
    (polyOfVec c).eval z = inner ℂ (kernelVecN n z) c := by
  rw [polyOfVec, eval_finsetSum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = inner ℂ (conj (monomialFock k z)) (c k)
  rw [eval_monomial, RCLike.inner_apply, Complex.conj_conj, monomialFock, mul_assoc]

/-- `polyOfVec` is an isometry. -/
theorem fockSq_polyOfVec {n : ℕ} (c : EuclideanSpace ℂ (Fin (n + 1))) :
    fockSq (fun z ↦ (polyOfVec c).eval z) = ENNReal.ofReal (‖c‖ ^ 2) := by
  have hco : ∀ k : Fin (n + 1), (polyOfVec c).coeff k =
      c k * (√(Real.pi ^ (k : ℕ) / (k : ℕ).factorial) : ℝ) := fun k ↦ by
    rw [polyOfVec, finsetSum_coeff, Finset.sum_eq_single k]
    · rw [coeff_monomial_same]
    · exact fun j _ hj ↦ coeff_monomial_of_ne _ (Fin.val_injective.ne hj.symm)
    · simp
  rw [fockSq_eval (natDegree_polyOfVec_le c), EuclideanSpace.norm_sq_eq,
    ← Fin.sum_univ_eq_sum_range fun k ↦ ‖(polyOfVec c).coeff k‖ ^ 2 * (k.factorial / Real.pi ^ k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hco, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- Every polynomial of degree at most `n` is of the form `polyOfVec c`. -/
theorem exists_eq_polyOfVec {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ c : EuclideanSpace ℂ (Fin (n + 1)), p = polyOfVec c := by
  refine ⟨WithLp.toLp 2 fun k ↦ p.coeff k / (√(Real.pi ^ (k : ℕ) / (k : ℕ).factorial) : ℝ), ?_⟩
  conv_lhs => rw [p.as_sum_range' (n + 1) (Nat.lt_succ_iff.2 hp)]
  rw [polyOfVec, ← Fin.sum_univ_eq_sum_range fun k ↦ monomial k (p.coeff k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : ((√(Real.pi ^ (k : ℕ) / (k : ℕ).factorial) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  rw [PiLp.toLp_apply, div_mul_cancel₀ _ h0]

/-- The reproducing property in `ℂⁿ⁺¹`: `⟨k_{n,z}, k_{n,w}⟩ = kₙ(z, w)`. -/
theorem inner_kernelVecN (n : ℕ) (z w : ℂ) :
    inner ℂ (kernelVecN n z) (kernelVecN n w) = fockKernelN n z w := by
  rw [PiLp.inner_apply, fockKernelN,
    ← Fin.sum_univ_eq_sum_range fun k ↦ (Real.pi * z * conj w) ^ k / (k.factorial : ℂ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change inner ℂ (conj (monomialFock k z)) (conj (monomialFock k w)) = _
  rw [RCLike.inner_apply, Complex.conj_conj, conj_monomialFock_mul]

/-- `‖k_{n,w}‖² = |kₙ(w, w)|`. -/
private theorem norm_sq_kernelVecN (n : ℕ) (w : ℂ) :
    ‖kernelVecN n w‖ ^ 2 = ‖fockKernelN n w w‖ := by
  rw [← inner_kernelVecN, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

/-- `‖k_w‖² = |k(w, w)|`. -/
private theorem norm_sq_kernelVec (w : ℂ) : ‖kernelVec w‖ ^ 2 = ‖fockKernel w w‖ := by
  rw [← inner_kernelVec, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

/-- The kernel `kₙ(·, w)` is a polynomial of degree at most `n` with `‖kₙ(·, w)‖² = kₙ(w, w)`. -/
theorem exists_polynomial_fockKernelN (n : ℕ) (w : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z, p.eval z = fockKernelN n z w) ∧
      fockSq (fun z ↦ p.eval z) = ‖fockKernelN n w w‖ₑ := by
  refine ⟨polyOfVec (kernelVecN n w), natDegree_polyOfVec_le _, fun z ↦ ?_, ?_⟩
  · rw [eval_polyOfVec, inner_kernelVecN]
  · rw [fockSq_polyOfVec, norm_sq_kernelVecN, ofReal_norm]

/-- The vector of `ℓ²` which represents the kernel `kₙ(·, w)`: the truncation of `kernelVec w`. -/
noncomputable def kernelVecTrunc (n : ℕ) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ if k ≤ n then conj (monomialFock k w) else 0, memℓp_kernelVecTrunc n w⟩

/-- The function represented by `kernelVecTrunc n w` is `kₙ(·, w)`. -/
theorem ofL2_kernelVecTrunc (n : ℕ) (w z : ℂ) :
    ofL2 (kernelVecTrunc n w) z = fockKernelN n z w := by
  refine (hasSum_ofL2 _ z).unique ?_
  have h : ∀ k ∉ Finset.range (n + 1), kernelVecTrunc n w k * monomialFock k z = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    change (if k ≤ n then _ else _) * _ = 0
    rw [ite_eq_right (by omega), zero_mul]
  have he : fockKernelN n z w =
      ∑ k ∈ Finset.range (n + 1), kernelVecTrunc n w k * monomialFock k z := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    change _ = (if k ≤ n then _ else _) * _
    rw [ite_eq_left (by omega), conj_monomialFock_mul]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero h

/-- The norm of a combination of normalized kernels of the Fock space, in `ℓ²`. -/
theorem fockSq_sum_normKernel (s : Finset ℂ) (a : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel fockKernel w z) =
      ENNReal.ofReal
        (‖∑ w ∈ s, a w • ((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w‖ ^ 2) := by
  rw [← fockSq_ofL2]
  congr 1
  ext z
  simp only [ofL2, inner_sum, inner_smul_right, inner_kernelVec, normKernel, div_eq_inv_mul]

/-- The norm of a combination of normalized kernels of `𝒫ₙ`, at the points `v w`, in `ℓ²`. -/
theorem fockSq_sum_normKernel_trunc (n : ℕ) (s : Finset ℂ) (a v : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) (v w) z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • ((√‖fockKernelN n (v w) (v w)‖)⁻¹ : ℂ) •
        kernelVecTrunc n (v w)‖ ^ 2) := by
  rw [← fockSq_ofL2]
  congr 1
  ext z
  have h : ∀ w, inner ℂ (kernelVec z) (kernelVecTrunc n w) = fockKernelN n z w :=
    fun w ↦ ofL2_kernelVecTrunc n w z
  simp only [ofL2, inner_sum, inner_smul_right, h, normKernel, div_eq_inv_mul]

/-- `⟨k_{n,z}, k_{n,w}⟩ = kₙ(z, w)` in `ℓ²`. -/
theorem inner_kernelVecTrunc (n : ℕ) (z w : ℂ) :
    inner ℂ (kernelVecTrunc n z) (kernelVecTrunc n w) = fockKernelN n z w := by
  rw [← ofL2_kernelVecTrunc n w z, ofL2, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change inner ℂ (if k ≤ n then _ else _) (if k ≤ n then _ else _) =
    inner ℂ (conj (monomialFock k z)) (if k ≤ n then _ else _)
  split_ifs
  · rfl
  · rw [inner_zero_right, inner_zero_right]

/-! ### Properties of the reproducing kernels -/

/-- The monomials `e_k` are orthonormal. -/
theorem integral_monomialFock_mul_conj (j k : ℕ) :
    ∫ z, monomialFock j z * conj (monomialFock k z) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) =
      if j = k then 1 else 0 := by
  have h : ∀ (i : ℕ) (z : ℂ), ofL2 (lp.single 2 i 1) z = monomialFock i z := fun i z ↦ by
    refine (hasSum_ofL2 _ z).unique ?_
    convert hasSum_single (f := fun k ↦ (lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) k *
      monomialFock k z) i fun k hk ↦ ?_ using 1
    · rw [lp.single_apply_self, one_mul]
    · rw [lp.single_apply_ne _ _ _ hk, zero_mul]
  simp only [← h]
  rw [integral_ofL2_mul_conj, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
    lp.coeFn_single, Pi.single_apply]
  simp only [eq_comm]

/-- `k(z, w) = e^{π z w̄}` is the reproducing kernel of the Fock space. -/
theorem integral_mul_conj_fockKernel {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ∫ z, f z * conj (fockKernel z w) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = f w := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
  have h : ∀ z, fockKernel z w = ofL2 (kernelVec w) z := fun z ↦ (inner_kernelVec z w).symm
  simp only [h]
  exact integral_ofL2_mul_conj c (kernelVec w)

/-- `kₙ` is the reproducing kernel of `𝒫ₙ`. -/
theorem integral_mul_conj_fockKernelN {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ∫ z, p.eval z * conj (fockKernelN n z w) * Real.exp (-(Real.pi * ‖z‖ ^ 2)) = p.eval w := by
  set d : ℕ → ℂ := fun k ↦ p.coeff k * (√(k.factorial / Real.pi ^ k) : ℝ) with hd
  have hd0 : ∀ k, n < k → d k = 0 := fun k hk ↦ by
    simp only [hd, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk), zero_mul]
  have hmem : Memℓp d 2 := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [hd0 k (by omega)]
    simp
  set c : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨d, hmem⟩
  have hev : ∀ z, ofL2 c z = p.eval z := fun z ↦ by
    refine (hasSum_ofL2 c z).unique ?_
    have h0 : ∀ k ∉ Finset.range (n + 1), c k * monomialFock k z = 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      change d k * _ = 0
      rw [hd0 k (by omega), zero_mul]
    have he : p.eval z = ∑ k ∈ Finset.range (n + 1), c k * monomialFock k z := by
      rw [eval_eq_sum_range' (Nat.lt_succ_iff.2 hp)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : √(k.factorial / Real.pi ^ k) * √(Real.pi ^ k / k.factorial) = 1 := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
        congr 1
        field_simp
      change _ = d k * monomialFock k z
      simp only [hd, monomialFock]
      rw [mul_assoc (p.coeff k), ← mul_assoc ((√_ : ℝ) : ℂ), ← Complex.ofReal_mul, h1,
        Complex.ofReal_one, one_mul]
    rw [he]
    exact hasSum_sum_of_ne_finset_zero h0
  have hk : ∀ z, fockKernelN n z w = ofL2 (kernelVecTrunc n w) z := fun z ↦
    (ofL2_kernelVecTrunc n w z).symm
  simp only [← hev, hk]
  rw [integral_ofL2_mul_conj, ofL2, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change inner ℂ (if k ≤ n then _ else _) (d k) = inner ℂ (conj (monomialFock k w)) (d k)
  split_ifs with h
  · rfl
  · rw [hd0 k (by omega), inner_zero_right, inner_zero_right]

/-- The kernels `kₙ` converge to `k`. -/
theorem tendsto_fockKernelN (z w : ℂ) :
    Tendsto (fun n ↦ fockKernelN n z w) atTop (𝓝 (fockKernel z w)) := by
  have h : HasSum (fun k : ℕ ↦ (Real.pi * z * conj w) ^ k / (k.factorial : ℂ))
      (fockKernel z w) := by
    rw [fockKernel, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Cauchy–Schwarz for the square of the extended norm. -/
private theorem enorm_inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖inner ℂ x y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, mul_comm ‖y‖]
  gcongr
  exact norm_inner_le_norm x y

/-- `|p(λ)|² ≤ ‖p‖² kₙ(λ, λ)` for `p ∈ 𝒫ₙ`. -/
theorem enorm_eval_sq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ₑ ^ 2 ≤ fockSq (fun z ↦ p.eval z) * ‖fockKernelN n w w‖ₑ := by
  obtain ⟨c, rfl⟩ := exists_eq_polyOfVec hp
  rw [eval_polyOfVec, fockSq_polyOfVec, ← ofReal_norm (fockKernelN n w w), ← norm_sq_kernelVecN]
  exact enorm_inner_sq_le _ _

/-- `|f(λ)|² ≤ ‖f‖² k(λ, λ)` in the Fock space. -/
theorem enorm_sq_le {f : ℂ → ℂ} (hf : MemFock f) (w : ℂ) :
    ‖f w‖ₑ ^ 2 ≤ fockSq f * ‖fockKernel w w‖ₑ := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
  rw [fockSq_ofL2, ← ofReal_norm (fockKernel w w), ← norm_sq_kernelVec]
  exact enorm_inner_sq_le _ _

/-- The unit vector `e^{-π|z|²/2} k_z`. -/
private noncomputable def unitVec (z : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) : ℂ) • kernelVec z

/-- `‖u_z‖ = 1`. -/
private theorem norm_unitVec (z : ℂ) : ‖unitVec z‖ = 1 := by
  have h : ‖kernelVec z‖ = Real.exp (Real.pi * ‖z‖ ^ 2 / 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 ?_
    rw [norm_sq_kernelVec, fockKernel_self, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    ring_nf
  rw [unitVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `|⟨u_z, u_w⟩| = e^{-π|z - w|²/2}`. -/
private theorem norm_inner_unitVec (z w : ℂ) :
    ‖inner ℂ (unitVec z) (unitVec w)‖ = Real.exp (-(Real.pi * ‖z - w‖ ^ 2 / 2)) := by
  rw [unitVec, unitVec, inner_smul_left, inner_smul_right, inner_kernelVec, Complex.conj_ofReal,
    fockKernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- The distance between `u_z` and a suitable unimodular multiple of `u_w`. -/
private theorem exists_norm_unitVec_sub_le (z w : ℂ) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖unitVec z - θ • unitVec w‖ ≤ √Real.pi * ‖z - w‖ := by
  set a := inner ℂ (unitVec z) (unitVec w) with ha
  have han : ‖a‖ = Real.exp (-(Real.pi * ‖z - w‖ ^ 2 / 2)) := norm_inner_unitVec z w
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by
    rw [han]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hθ : ‖conj a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (Complex.ofReal_ne_zero.1 ha0)]
  refine ⟨_, hθ, ?_⟩
  have hin : inner ℂ (unitVec z) ((conj a / (‖a‖ : ℂ)) • unitVec w) = (‖a‖ : ℂ) := by
    rw [inner_smul_right, ← ha, div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ ha0]
  have h := norm_sub_sq (𝕜 := ℂ) (unitVec z) ((conj a / (‖a‖ : ℂ)) • unitVec w)
  rw [hin, norm_smul, hθ, one_mul, norm_unitVec, norm_unitVec, RCLike.re_to_complex,
    Complex.ofReal_re] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h, han, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  linarith [Real.add_one_le_exp (-(Real.pi * ‖z - w‖ ^ 2 / 2))]

/-- `|(ofL2 c)(z)| e^{-π|z|²/2} = |⟨u_z, c⟩|`. -/
private theorem norm_ofL2_mul_exp (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℂ) :
    ‖ofL2 c z‖ * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) = ‖inner ℂ (unitVec z) c‖ := by
  rw [unitVec, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, ofL2]

/-- The function `|f(z)| e^{-π|z|²/2}` satisfies a Lipschitz condition. -/
theorem abs_norm_mul_exp_sub_le {f : ℂ → ℂ} (hf : MemFock f) (z w : ℂ) :
    |‖f z‖ * Real.exp (-(Real.pi * ‖z‖ ^ 2 / 2)) - ‖f w‖ * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2))| ≤
      √Real.pi * ‖z - w‖ * √(fockSq f).toReal := by
  obtain ⟨c, rfl⟩ := memFock_iff_exists_ofL2.1 hf
  rw [fockSq_ofL2, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    norm_ofL2_mul_exp, norm_ofL2_mul_exp]
  obtain ⟨θ, hθ, hle⟩ := exists_norm_unitVec_sub_le z w
  have h : ‖inner ℂ (unitVec w) c‖ = ‖inner ℂ (θ • unitVec w) c‖ := by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hθ, one_mul]
  rw [h]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end MZFock

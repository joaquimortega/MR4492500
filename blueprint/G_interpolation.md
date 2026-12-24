# G. `Interpolation` (Theorem 6.1), `InterpolationLimits` (Theorem 6.2)
**Dictionary.** `u_w=kernelVec w/K(w)^{1/2}` (unit vectors of `ℓ²`), `u_{n,w}=kernelVecTrunc n w/K_n(w)^{1/2}`. `normKernel k w=ofL2 u_w`, `normKernel k_n w=ofL2 u_{n,w}`; `ofL2` is linear and isometric, so `‖∑a_wκ_w‖²=‖∑a_wu_w‖²` (`fockSq_sum_normKernel`, `fockSq_sum_normKernel_trunc`; the second at points `v w`, for Theorem 6.2). `⟨u_w,c⟩=(ofL2 c)(w)e^{-π|w|²/2}`. The same in `ℂⁿ⁺¹` with `kernelVecN`, where `⟨u_{n,w},c⟩=p(w)/K_n(w)^{1/2}`, `p=polyOfVec c`.
1. **(17), lower.** `ι=Λ`. (⇒) A 1 and A 2. (⇐) A 3. (Finite sets of the subtype and finite subsets of `Λ`.)
2. **`exists_constant`**: A 1 with `v_w=u_w`. **Separated.** The constant `M` of `exists_constant`. For `λ≠μ` in `Λ` take `f`, `‖f‖² ≤ M`, `f(λ)e^{-π|λ|²/2}=1`, `f(μ)=0`; Lipschitz (C 11): `1 ≤ √π|λ-μ|√M`.
3. **(17), upper.** 2, (13) and A 4.
4. **`lowerRiesz_iff_interpolation`**: A 2 and A 3 (or finite dimension) in `ℂⁿ⁺¹`. (⇒): `Λ` is finite by 6. (⇐): for a finite `s⊆Λ` only the data that are `0` outside `s` are used. **`upperRiesz_iff_upperMZ`**: A 4; the sampling sum is the supremum of the finite sums. For `B<0` both sides are the ones for `B=0` (proof in `scratch/rv2/F.lean`).
5. **Gram.** `‖∑a_wκ_{n,w}‖²=∑conj(a_μ)a_wG_{μw}`, `G` hermitian; `∑conj(a_μ)a_w(G-A)_{μw} ≥ 0`. (True for every real `A`; if `A<0` both sides hold.) A subset of `s` is the case of coefficients `0`.
6. **At most `n+1` points**: a finite subset has linearly independent vectors `u_{n,w}` in `ℂⁿ⁺¹`.
7. **Diagonal.** `⟨kernelVec w,kernelVecTrunc n w⟩=K_n(w)`, `‖u_w-u_{n,w}‖²=2-2(K_n/K)^{1/2} ≤ 2(1-K_n/K)=2(1-Q_n(π|w|²))`.
8. **Theorem 6.1.** `δ` the separation of `Λ` (lower inequality, 1, 2). `τ_n=√(2 log n)+τ`, `Λ_n=Λ∩{π|z|² ≤ n-√nτ_n}`. Count (D 8): `#Λ_n ≤ (2√(n/π)/δ+1)² ≤ C₀n`, `n≥1`, `C₀=(2/(√πδ)+1)²`. (The paper uses `D⁺(Λ)<1` and gets `n`; any `C₀n` is enough.) If `Λ_n≠∅`, `τ_n ≤ √n`, and for `λ∈Λ_n`, by (iii), `1-Q_n(π|λ|²) ≤ 1-Q_n(n-√nτ_n) ≤ e^{-τ_n²/2}/2`. `τ_n²/2 ≥ log n+τ²/2`. So `∑_{Λ_n}‖κ_λ-κ_{n,λ}‖² ≤ C₀n·e^{-τ_n²/2} ≤ C₀e^{-τ²/2} ≤ A/4` for `τ≥τ₀`. A 6: `‖∑a_λ(κ_λ-κ_{n,λ})‖² ≤ (A/4)‖a‖²`, (19). Triangle inequality: `‖∑aκ_n‖ ≥ (√A-√A/2)‖a‖`, `‖∑aκ_n‖ ≤ (√B+√A/2)‖a‖`, `(√B+√A/2)²=B+A/4+√(AB)`.
9. 1.2 (i), `IsUniformRiesz → IsUniformInterpolating`: 4 with `M=A^{-1}`.

## Theorem 6.2
**(20).** `n=φ(j)`, `λ=u_j → w`. `‖u_w-u_{n,λ}‖²=2-2Re k_n(w,λ)/(K(w)K_n(λ))^{1/2}`. `k_n(w,λ)=e^{πwλ̄}Q_n(πwλ̄)`; `Q_n(π|w|²) → 1` (iv) and Lemma 3.1 (`ε=1/2`, `τ=1`, `π|w|²<n/2`, `|w-λ|≤1` for large `j`) give `Q_n(πwλ̄) → 1`; `K_n(λ)=K(λ)Q_n(π|λ|²) → K(w)` by the uniform convergence in (iv). So the limit of the quotient is `1`.
**6.2.** By 4, `LowerRiesz M⁻¹ k_n Λ_n`, `n≥n₀`. `s⊆L` finite, `a` coefficients. For `b∈s`: `dist(b,Λ_{φ(j)}) → 0` (`weaklyConverges_iff`), choose `u_b(j)∈Λ_{φ(j)}` with `|u_b(j)-b| ≤ dist(b,Λ_{φ(j)})+1/(j+1)` when the set is not empty. For large `j` the `u_b(j)`, `b∈s`, are different, so `M⁻¹∑|a_b|² ≤ ‖∑a_bκ_{n,u_b(j)}‖²`. By (20) and the triangle inequality the right side tends to `‖∑a_bκ_b‖²`. So `LowerRiesz M⁻¹ k L`, and 1.

## Implementation notes
- `exists_constant` and `exists_isSeparatedBy` are `IsInterpolatingFock.exists_constant` and `IsInterpolatingFock.exists_isSeparatedBy`.
- The Lipschitz step of "Separated" is `MemFock.norm_mul_exp_le_of_apply_eq_zero`; `K` uses it too.
- The norm one statements for `u_w`, `u_{n,w}` are `norm_inv_sqrt_smul_kernelVec`, `norm_inv_sqrt_smul_kernelVecTrunc`; 6.2 uses them too. The square sum of data supported at one point is `tsum_enorm_sq_ite_eq`.
- Step 6 (at most `n+1` points) is `encard_le_of_lowerRiesz`; step 7 is `fockSq_normKernel_sub_le`.
- (20) in the Fock space is `tendsto_fockSq_normKernel_sub`; it is proved in `ℓ²` first and 6.2 uses the `ℓ²` form.

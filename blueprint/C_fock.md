# C. `FockNorm`, `FockHilbert` (Section 2)
Model: `MR4289270/MZPolynomials/BergmanNorm.lean` (`hasSum_sq_norm_circleAverage`, `setLIntegral_ball_of_hasSum`), to adapt with the weight.
1. **`setLIntegral_fockDisc_of_hasSum`.** `fockDisc x=∅` for `x<0`; for `x≥0` it is `closedBall 0 √(x/π)` (`fockDisc_eq_closedBall`). The model lemma is for open discs: the circle has measure zero. Polar coordinates and Parseval on circles: `∫_{|z|=r}|f|²=∑|a_k|²r^{2k}` (mean value). So the integral is `∑|a_k|²∫_0^ρ 2πr^{2k+1}e^{-πr²}dr`, `πρ²=x`, and `u=πr²` gives `γ(k+1,x)/π^k`, as in (6).
2. **`fockSq_of_hasSum`.** `x → ∞` (monotone convergence: `γ(k+1,x) ↑ k!`), or 1 without the restriction.
3. **`fockSq_eval`, `memFock_eval`**: finite sums. **(6)**: 1 with `f=z^k`, as a real integral (nonnegative integrand).
4. **`lowerGamma_mul_fockSq_le`** (energy). For `k≤n`: `γ(k+1,x)/k! ≥ γ(n+1,x)/n!` (`incGamma_div_factorial_monotone`, `lowerGamma_add_incGamma`), and `γ(k+1,x)/π^k=(γ(k+1,x)/k!)(k!/π^k)`.
5. **Lemma 2.2.** Total = disc + complement, all finite; 4; `1-γ(n+1,x)/n!=Γ(n+1,x)/n!`.
6. **`fockSq_add_le`**: `enorm_add_sq_le`. **`MemFock.sub`**: from it, with `-g`. **Density**: `f=∑a_kz^k` (`Complex.hasSum_taylorSeries_of_entire`), `p_N` the partial sums; `‖f-p_N‖²=∑_{k>N}|a_k|²k!/π^k → 0`.
7. **`kernelVec`**: the two `Memℓp` lemmas: `∑|e_k(w)|²=e^{π|w|²}<∞`. `hasSum_ofL2`: `lp.hasSum_inner`. `ofL2 c=∑c_k(π^k/k!)^{1/2}z^k`, so by 2 `‖ofL2 c‖²=∑|c_k|²`; a power series that converges in all of `ℂ` is entire. `ofL2_add`, `ofL2_smul`: linearity of `inner` in the second variable; injective: 2 for `c-d` (or `fockSq_ofL2`). `fockSq_sum_normKernel`, `…_trunc`: `ofL2` of the vector on the right is the function on the left; `fockSq_ofL2` (proofs in `scratch/rv2/F.lean`, 4 lines each). Conversely `c_k=a_k(k!/π^k)^{1/2}`. `⟨k_z,k_w⟩=∑e_k(z)conj(e_k(w))=e^{πz w̄}`.
8. **`integral_ofL2_mul_conj`.** `c ↦ (ofL2 c)(z)e^{-π|z|²/2}` is a linear isometry `ℓ² → L²(ℂ)`, so it preserves inner products (`LinearIsometry.inner_map_map`). `integral_monomialFock_mul_conj` (`c`, `d` basis vectors), `integral_mul_conj_fockKernel` (`d=kernelVec w`) and `integral_mul_conj_fockKernelN` (`d=kernelVecTrunc n w`; for `p` take `c_k=p.coeff k·(k!/π^k)^{1/2}`, which is `0` for `k>n`, and `p=ofL2 c` by `hasSum_ofL2`) are cases.
9. `ℂⁿ⁺¹`: finite sums. `exists_polynomial_fockKernelN`: `polyOfVec (kernelVecN n w)`.
10. **Point evaluations**: Cauchy–Schwarz for `eval=⟨k_{n,w},c⟩`, `ofL2 c w=⟨k_w,c⟩`.
11. **Lipschitz.** `f=ofL2 c`, `u_z=e^{-π|z|²/2}k_z`, unit vectors. `|⟨u_z,u_w⟩|=e^{π Re(z w̄)-π|z|²/2-π|w|²/2}=e^{-π|z-w|²/2}`. Choose `|θ|=1` with `⟨u_z,θu_w⟩=|⟨u_z,u_w⟩|`. `||⟨u_z,c⟩|-|⟨u_w,c⟩|| ≤ ‖u_z-θu_w‖‖c‖` and `‖u_z-θu_w‖²=2-2e^{-π|z-w|²/2} ≤ π|z-w|²`.

## Implementation notes (`FockNorm`, items 1–6)
* Item 2 is proved directly, without `x → ∞`: polar coordinates on `ℂ` and the Gamma integral `integral_rpow_mul_exp_neg_mul_rpow` give `∫_0^∞ 2π r^{2k+1} e^{-πr²} dr = k!/πᵏ`. Items 1 and 2 share the lemma `setLIntegral_circles`.
* `fockDisc_eq_closedBall` is placed before item 1 in the file.
* `differentiable_of_hasSum_mul_pow` (a power series converging in the whole plane is entire, which
  also gives the continuity used in item 1) and `hasSum_taylorCoeff_mul_pow` (Taylor series of an
  entire function) are public in `FockNorm` and serve items 6 and 7.

## Implementation notes (`FockHilbert`, items 7–11)
* `fockSq_ofL2` is proved directly from item 2, before `memFock_iff_exists_ofL2` and `ofL2_injective`.
* `norm_sq_kernelVec` and `norm_sq_kernelVecN` (`‖k_w‖² = |k(w,w)|`) are public.

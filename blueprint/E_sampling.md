# E. `SamplingToMZ` (Theorem 4.1), `Distribution` (Lemma 5.1)
## Theorem 4.1
`Λ` is relatively separated (module D): `K` pieces, separation `δ`; `ρ=δ/2`, `c=c_ρK`. Proposition 3.1 (i) with `ε=ηA/(c+1)` gives `τ'₀`, `n'₀`. `τ₀=τ'₀+3√πρ`. Let `τ≥τ₀`, `τ'=τ-3√πρ ≥ τ'₀`, `πρ_n²=n+√nτ`, and `n₀ ≥ n'₀` with `√n₀ ≥ τ`, `ρ_{n₀} ≥ ρ`.
**Lower bound.** For `p∈𝒫_n`: `B≥A` (`f=1`), so `B>0`. `A‖p‖² ≤ ∑_Λ|p|²/K = S_in+S_out`, `S_out` the sum over `π|λ|²>n+√nτ`. (13) with `R=ρ_n`: `S_out ≤ c∫_{|z|>ρ_n-ρ}|p|²E`. `π(ρ_n-ρ)² ≥ n+√nτ-2√πρ√(n+√nτ) ≥ n+√nτ-2√(πn)ρ(1+τ/(2√n)) ≥ n+√nτ'`. Lemma 2.2: `S_out ≤ cQ_n(n+√nτ')‖p‖² ≤ ηA‖p‖²`. So `S_in ≥ (1-η)A‖p‖²` (finite quantities), and `K_n ≤ K` gives the claim (`sampleSum_le_mul_of_kernel_le` with `c=1`).
**Upper bound.** (ii): for `n≥n₀`, `K_n ≥ (erfc(τ/√2)/4)K` on `π|z|² ≤ n+√nτ`. `∑_{Λ_n}|p|²/K_n ≤ (4/erfc(τ/√2))B‖p‖²`. Finite: module D.
**`theorem4_1`**: `η=1/2`. **`succ_le_encard_of_lowerMZ`**: if `#Λ ≤ n`, `p=∏_{λ∈Λ}(X-λ) ≠ 0` has degree `≤ n` and `∑=0`, but `‖p‖²>0`.
## Lemma 5.1
**(14).** `x=π|z|² ≥ n(1-ε)`, `y=x/(1-ε) ≥ n`. For `k≤n`: `y^k/k! ≤ y^n/n!` (`n!/k! ≤ n^{n-k} ≤ y^{n-k}`). `x^k=(1-ε)^ky^k ≤ y^k`, so `K_n(z) ≤ ∑y^k/k! ≤ (n+1)y^n/n!=(n+1)(1-ε)^{-n}x^n/n!`.
**(i).** Test with `p=e_n` (`‖e_n‖=1`): `|e_n(λ)|²/K_n(λ) ≥ (1-ε)^n/(n+1)`; `mul_encard_le_sampleSum`.
**(ii).** We may take `ε ≤ 1` (the discs decrease with `ε`). Test with `p=k_n(·,z)`, `‖p‖²=K_n(z)` (`exists_polynomial_fockKernelN`); `|k_n(λ,z)|=|k_n(z,λ)|`. For `ρ<0` the disc is empty. Lemma 2.1: `|k_n(λ,z)|²/(K_n(z)K_n(λ))=e^{-π|λ-z|²}|Q_n(πz λ̄)|²/(Q_n(π|z|²)Q_n(π|λ|²))`. `Q_n ≤ 1` on `[0,∞)`. For `n` large (depending on `ε`, `ρ`): `Q_n(π|z|²) ≥ 1-e^{-nε²/2} ≥ 3/4` (3.1 (iii); with (v), as in the paper, `1/4` is not reached), and Lemma 3.1 with `ε/2` (`π|z|² ≤ n(1-ε)<n(1-ε/2)`, `n≥1`) gives `|Q_n(πz λ̄)| ≥ 1/2`. So each term is `≥ e^{-πρ²}/4`, and `#·e^{-πρ²}/4 ≤ B`. Only `|λ-z| ≤ ρ` and the position of `z` are used.
**Union.** (ii) with `ρ=δ`, `L=⌈4Be^{πδ²}⌉`; module D, 6, for `Λ∩B_{σ_n}`.
**Transition.** `x₀=n-√nτ`, `x=π|λ|² ≥ x₀`. `r(x)=|e_n(λ)|²/K_n(λ)=(x^n/n!)/∑_{k≤n}x^k/k!` is increasing (`x₀^nx^k ≤ x^nx₀^k`). `r(x₀) ≥ x₀^ne^{-x₀}/n!=(n^ne^{-n}/n!)exp(n(ln(1-u)+u))`, `u=τ/√n`. For `n` large `u≤1/2`, `ln(1-u)+u ≥ -u²/2-u³` and `τ³/√n ≤ ln2`; Stirling: `n! ≤ e√n(n/e)^n`. So `r ≥ e^{-τ²/2}/(2e√n)`, `C=2e`.

## Implementation notes
- Theorem 4.1: the estimate of `S_out` is the private lemma `sampleSum_sdiff_fockDisc_le`, the upper bound `upperMZ_inter_fockDisc`.
- Lemma 5.1 (ii): no reduction to `ε ≤ 1` or `ρ ≥ 0` is made.
- Transition region: the logarithm estimate is `ln(1-u)+u ≥ -u²/2-2u³`, and `n` is taken with `2τ³ ≤ ln2·√n`. The constant is still `C=2e`.

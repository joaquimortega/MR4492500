# K. `UniformEquivalence` ("Equivalently" in Definition 6.1)
The paper says without proof that the two definitions are equivalent. The one of the introduction does not contain the upper inequality in (18). It follows, uniformly in `n`:
**1. `sum_one_sub_sq_mul_norm_sq_le`.** `H²` norm `‖q‖²=∑|q_k|²=(1/2π)∫|q(e^{iθ})|²dθ`. For `a : s → ℂ` let `y=∑_{w∈s}a_wκ_w`, `κ_w(z)=(1-|w|²)^{1/2}/(1-w̄z)`. Claim: `‖y‖² ≤ M∑|a_w|²` (norms are circle averages; no Hilbert space is needed). Then take `a_w=(1-|w|²)^{1/2}p(w)`, `S=∑|a_w|²`: by Cauchy's formula `S` is the circle average of `p·conj y`, so `S² ≤ ‖y‖²‖p‖² ≤ MS‖p‖²`. Parseval for `p`, `q`: `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
`B(z)=∏_{w∈s}(z-w)/(1-w̄z)`, `|B|=1` on the circle. `h=∑_wā_w(1-|w|²)^{1/2}B(z)/(z-w)`, holomorphic near the closed disc. On the circle `conj κ_w=(1-|w|²)^{1/2}z/(z-w)`, so `|h|=|y|`, `‖h‖=‖y‖`. `h(μ)=ā_μ(1-|μ|²)^{1/2}B'(μ)` and `|B'(μ)|=(1-|μ|²)^{-1}∏_{w≠μ}|(μ-w)/(1-w̄μ)| ≤ (1-|μ|²)^{-1}`. By hypothesis there is `q` with `q=h` on `s` and `‖q‖² ≤ M∑(1-|μ|²)|h(μ)|² ≤ M∑|a_μ|²`. `q-h=Bg`, `g` holomorphic near the closed disc, and `⟨q-h,h⟩=∑_wa_w(1-|w|²)^{1/2}(1/2π)∫g(z)z/(1-w̄z)dθ=0` (mean value: the function vanishes at `0`). So `‖h‖ ≤ ‖q‖`.
**2. `exists_upperRiesz_of_lowerRiesz`.** By G 4, prove `UpperMZ B n Λ`. `n=0`: at most one point (G 6) and `|p|² ≤ ‖p‖²K_n`. `n≥1`: `Λ=Λ₁∪Λ₂`, `Λ₁={π|λ|² ≤ n+√n}`.
`Λ₁`: `K_n ≥ cK` (Corollary 3.1, `τ=1`). For `λ≠μ` in `Λ₁`, `p∈𝒫_n` with `p(λ)=K_n(λ)^{1/2}`, `p(μ)=0`, `‖p‖² ≤ A^{-1}` (G 4). Lipschitz (C 11): `√c ≤ √π|λ-μ|A^{-1/2}`. Separation `δ=(cA/π)^{1/2}`; (13): `∑_{Λ₁}|p|²/K_n ≤ c^{-1}c_{δ/2}‖p‖²`.
`Λ₂` (finite subsets): `ζ=√(n/π)/λ`, `|ζ|² ≤ (1+1/√n)^{-1}`. For `p=∑a_kz^k` let `q=∑_{j≤n}a_{n-j}(π/n)^{j/2}X^j`: `p(λ)=λ^nq(ζ)`. `w_j=n!/(n^j(n-j)!) ≤ 1`. `‖p‖²=(n!/π^n)∑_j|q_j|²/w_j`, because `|a_{n-j}|²(n-j)!/π^{n-j}=|q_j|²n^j(n-j)!/π^n`; so `‖p‖² ≥ (n!/π^n)‖q‖²_{H²}`. With `x=π|λ|²=n/|ζ|²`: `K_n(λ)=(x^n/n!)W(ζ)`, `W(ζ)=∑_{j≤n}w_j|ζ|^{2j}`. So `|p(λ)|²/K_n(λ)=(n!/π^n)|q(ζ)|²/W(ζ)`.
`W(ζ)(1-|ζ|²) ≥ 1/4`: `t=|ζ|²`; `w_j=∏_{i<j}(1-i/n) ≥ 1-j(j-1)/(2n) ≥ 1/2` for `j ≤ m=⌊√n⌋` (`m≤n`); `W ≥ ½∑_{j≤m}t^j=½(1-t^{m+1})/(1-t)`; `t^{-(m+1)} ≥ (1+1/√n)^{m+1} ≥ 1+(m+1)/√n ≥ 2`.
Interpolation at the points `ζ` in `H²`: for values `a_ζ` take `p∈𝒫_n` with `p(λ)=λ^na_ζ`, `‖p‖² ≤ A^{-1}∑|p(λ)|²/K_n(λ)=A^{-1}(n!/π^n)∑|a_ζ|²/W(ζ)`. So `‖q‖² ≤ 4A^{-1}∑(1-|ζ|²)|a_ζ|²`, and `q(ζ)=a_ζ`. Step 1 with `M=4/A`: `∑(1-|ζ|²)|q(ζ)|² ≤ (4/A)‖q‖²` for all polynomials `q`. Finally `∑_{Λ₂}|p|²/K_n ≤ (n!/π^n)4∑(1-|ζ|²)|q(ζ)|² ≤ (16/A)(n!/π^n)‖q‖² ≤ (16/A)‖p‖²`.
**3.** (⇐) `IsUniformRiesz.isUniformInterpolating`. (⇒) G 4 and 2.

## Implementation notes
- The bound `W(t)(1-t) ≥ 1/4` enters through the private lemma `outer_point`, which states directly `|p(λ)|²/K_n(λ) ≤ 4(n!/π^n)(1-|ζ|²)|q(ζ)|²`.
- Separation in `Λ₁` uses `MemFock.norm_mul_exp_le_of_apply_eq_zero` of `Interpolation`.
- The identity behind `|μ-w| ≤ |1-w̄μ|` is `TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub`.
- In 2, the constant is increased by `1` so that it also covers `n=0`.

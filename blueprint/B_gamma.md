# B. `IncompleteGamma` (Lemma 2.1, Section 3, appendix)
`Q_n(x)=Γ(n+1,x)/n!`. The paper gives (i), (ii) from the expansion (9), (10) of the literature, and again with elementary estimates in the appendix. We follow the appendix; dominated convergence instead of two-sided bounds gives the exact limit, and with it the constant of (ii).

**Lemma 2.1.** `F(t)=-e^{-t}∑_{k≤n} n! t^k/k!` has `F'(t)=t^n e^{-t}` and `F → 0` at `∞`: `integral_Ioi_of_hasDerivAt_of_tendsto` gives `incGamma_eq`. The same on the half-line `ζ+t`, `t ≥ 0`, gives `incGammaC_eq`. The rest of 2.1 follows from the formulas (`π z conj z = π|z|²`).
**Elementary properties.** `lowerGamma + incGamma = ∫_0^∞ = n!`(formula at `0`) for every real `x`. Positivity, `≤ n!`, limit at `∞`, and monotonicity in `k` from `Q_n(x)=e^{-x}∑_{k≤n}x^k/k!`; antitone: smaller domain. Derivative of `incGammaC`: differentiate the formula, the sum telescopes. `factorial_le_stirling`: `Stirling.stirlingSeq` is decreasing from `n=1`, `stirlingSeq 1 = e/√2`.
**`tendsto_incGamma_div_factorial`.** `n>max(τ²,1)`. `t=n+√n v`: `Γ(n+1,n+√nτ)=√n n^n e^{-n}∫_τ^∞ g_n(v)dv`, `g_n(v)=(1+v/√n)^n e^{-√n v}`; here `1+v/√n>0`. By Stirling (`Stirling.tendsto_stirlingSeq_sqrt_pi`) `√n n^n e^{-n}/n! → 1/√(2π)`. Pointwise `n(ln(1+u)-u) → -v²/2`, `u=v/√n`.
Dominated convergence: if `u ≥ 1`, `ln(1+u)-u ≤ -(1-ln2)u`, so `g_n ≤ e^{-(1-ln2)√n v} ≤ e^{-(1-ln 2)v}`; if `0≤u≤1`, `u-ln(1+u) ≥ u²/2-u³/3 ≥ u²/6`, so `g_n ≤ e^{-v²/6}`; if `-1<u≤0`, `ln(1+u)-u ≤ -u²/2`, `g_n ≤ e^{-v²/2}`. Majorant `e^{-v²/6}+e^{-(1-ln2)|v|}`. So the limit is `(2π)^{-1/2}∫_τ^∞e^{-v²/2}dv = π^{-1/2}∫_{τ/√2}^∞e^{-s²}ds = erfc(τ/√2)/2`.
**(i)** `erfc(y) → 0`: for `y≥1`, `∫_y^∞e^{-t²} ≤ ∫_y^∞e^{-t}=e^{-y}`. Take `τ₀` with `erfc(τ₀/√2)/2<ε`, `n₀` from the limit; for `τ ≥ τ₀` use that `Γ(n+1,·)` is decreasing. **(ii)** The limit is larger than `erfc(τ/√2)/4>0`.
**(iii)** `x=n-√nτ ∈ [0,n)`, `n≥1`. `1-Q_n(x)=(1/n!)∫_0^x t^ne^{-t}dt`. `t=n(1-u)`: `=(n^{n+1}e^{-n}/n!)∫_{τ/√n}^1((1-u)e^u)^n du`. On `[0,1]`: `(1-u)e^u ≤ e^{-u²/2}` (the series of `u+ln(1-u)`; the paper uses it only on `[0,1/2]`, and the splitting is not needed). `n! ≥ √(2πn)(n/e)^n` (`Stirling.le_factorial_stirling`). So `≤ (√n/√(2π))∫_{τ/√n}^1e^{-nu²/2}du ≤ (2π)^{-1/2}∫_τ^∞e^{-v²/2}dv ≤ e^{-τ²/2}/2`, because `∫_0^∞e^{-(τ+s)²/2}ds ≤ e^{-τ²/2}√(π/2)`.
**False for `τ>√n`:** `n=1`, `τ=2`: `Γ(2,-1)=e(1-1)=0`, and `1>e^{-2}`.
**`one_sub_incGamma_le`:** `τ=(n-x)/√n` in (iii); `x=n` (and `n=0`): the right side is `1`. **(iv)** For `0≤x≤R`, `n≥2R`, `(n-x)²/(2n) ≥ n/8`.
**(v)** `n=0`: `Q=1`. `n≥1`: `∫_0^nt^ne^{-t}dt=∫_0^n(n-s)^ne^{-(n-s)}ds ≤ ∫_0^n(n+s)^ne^{-(n+s)}ds=∫_n^{2n}t^ne^{-t}dt<Γ(n+1,n)`, because `(1-u)e^u ≤ (1+u)e^{-u}`, `0≤u≤1` (`e^{2u}(1-u) ≤ 1+u`: compare derivatives or series). The sum of both sides is `n!`.
**`pow_mul_incGamma_le`:** `t^n ≥ x^{n-N}t^N` for `t≥x`.
**Kernels.** From `lemma2_1_diag` (`norm_fockKernelN_self`): `K_n(z)=K(z)Q_n(π|z|²)`; `Q_n ≤ 1`; for `π|z|² ≤ n`, `Q_n(π|z|²) ≥ Q_n(n)>1/2`. **Corollary 3.1:** `x_n=max(n+√nτ,0)`. For `n≥n₀` (ii) gives `Q_n(x) ≥ erfc(τ/√2)/4` on `0≤x≤x_n`; for the finitely many `n<n₀`, `Q_n(x) ≥ Q_n(x_n)>0`; `c` is the minimum.

**Lemma 3.1.** If `ε≥1` or `τ<0` there is nothing to prove. `r=|z|`, `a=πr²`, `ζ=πz w̄`, `|ζ-a|=πr|w-z| ≤ πrτ`. On the segment `[a,ζ]`, `|Q_n'(t)|=|t|^ne^{-Re t}/n! ≤ (a+πrτ)^ne^{-a+πrτ}/n!`. Mean value inequality: the difference is at most
`Φ(r)=πrτ(πr²+πrτ)^ne^{-πr²+πrτ}/n!`.
Let `πR²=n(1-ε)`, `r<R`, and `n` so large that `S=πR²+πRτ ≤ n`. `Φ(r) ≤ Φ(R)`: `πrτ` and `e^{πrτ}` increase, and for `s=πr²+πrτ>0`, `n ln(S/s) ≥ n(1-s/S) ≥ S-s ≥ π(R²-r²)`. (The paper observes that `Φ` increases, but then it keeps `x=πr²/n`, and `ln(1+√πτ/√(nx))` is not small for small `x`. With `R` in place of `r` the estimate of the paper is right.)
`x=1-ε`, `n! ≥ √(2πn)(n/e)^n`: `Φ(R) ≤ τ (x+√(πx)τ/√n)^n e^{n-nx+√(πxn)τ} ≤ τ exp(n(1-x+ln x)+√(πn/x)τ+√(πxn)τ)`, and `1-x+ln x=ε+ln(1-ε) ≤ -ε²/2`. For `n` large `√(πn/x)τ+√(πxn)τ ≤ nε²/8` and `τ ≤ e^{nε²/8}`. Total `≤ e^{-nε²/4}`.

## Implementation notes
All of `MZFock/IncompleteGamma.lean` is proved; the argument is that of the document. Details:
- `incGammaC_eq` is proved first; `incGamma_eq` follows from it through `incGammaC_ofReal`.
- Dominated convergence: the majorant `e^{-v²/6} + e^{-(1-ln 2)|v|}` is used as written. For
  `0 ≤ u ≤ 1`, `ln(1+u) ≤ u - u²/6` comes from `1 + w + w²/2 ≤ e^w`, `w = u - u²/6`.
- Lemma 3.1: the mean value inequality is applied on the closed disc of centre `a` and radius
  `πrτ` (it contains the segment `[a, ζ]`).
- Lemma 3.1: `Φ(r) ≤ Φ(R)` is stated without radii (`mul_pow_mul_exp_le_of_le`):
  `d (a+d)ⁿ e^{-a+d}` increases in `a, d ≥ 0` as long as `a + d ≤ n`. It is applied with `a = πr²`,
  `d = πrτ`, `A = n x`, `D = √(πxn) τ`, so that `R` does not appear.
- New public lemmas: `lowerGamma_nonneg`, `lowerGamma_div_factorial`, `norm_fockKernel_self`.
- `erfc → 0` is `MeasureTheory.tendsto_integral_Ioi_zero`; the bound by `e^{-y}` is not needed.
  Translations of integrals on half-lines are `TauCeti.integral_comp_add_right_Ioi`.

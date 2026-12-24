# H. `NoRieszBasis` (Proposition 6.1)
The paper quotes [23, Lemma 6.2] for "no set is sampling and interpolating". We prove it with a Schur type argument.
Suppose `Λ` is both; sampling bounds `A`, `B`; separation `δ` and interpolation constant `M` (module G).
1. **Uniqueness**: `f∈ℱ²`, `f=0` on `Λ` ⇒ `f=0`. `Λ≠∅` (`f=1`).
2. **Dual functions.** For `λ∈Λ`: `g_λ∈ℱ²`, `g_λ(λ)=1`, `g_λ(μ)=0` for `μ∈Λ∖{λ}`, `‖g_λ‖² ≤ Me^{-π|λ|²}` (data `a_λ=e^{-π|λ|²/2}`, `0` elsewhere).
3. **Generating function.** Fix `λ₀∈Λ`, `G(z)=(z-λ₀)g_{λ₀}(z)`, entire, `G=0` on `Λ`, `G≠0`. For `λ∈Λ`, `h_λ(z)=G(z)/(z-λ)` (`dslope G λ`) is entire, and it is in `ℱ²`: for `|z-λ|≥1`, `|h_λ| ≤ (1+|λ-λ₀|)|g_{λ₀}|`, and it is bounded on `|z-λ|≤1`. It vanishes on `Λ∖{λ}` and `h_λ(λ)=G'(λ)`. By 1, `h_λ=G'(λ)g_λ`; so `G'(λ)≠0`.
4. For `μ∈Λ`, `μ≠λ`: `h_λ'(μ)=G'(μ)/(μ-λ)`. So `G'(μ)/(μ-λ)=G'(λ)g_λ'(μ)`. D 3 with `ρ=δ/2` (disjoint discs): `∑_{μ≠λ}|g_λ'(μ)|²e^{-π|μ|²} ≤ C‖g_λ‖² ≤ CMe^{-π|λ|²}`. With `b_μ=|G'(μ)|²e^{-π|μ|²}>0`: `∑_{μ∈Λ,μ≠λ}b_μ/|μ-λ|² ≤ C₁b_λ` for all `λ∈Λ`, `C₁=CM`.
5. **Schur.** For finite `F⊆Λ`: `∑_{λ≠μ∈F}|λ-μ|^{-2} ≤ ½∑|λ-μ|^{-2}(b_μ/b_λ+b_λ/b_μ)=∑_λb_λ^{-1}∑_μb_μ|λ-μ|^{-2} ≤ C₁#F`.
6. **Relatively dense**: there is `R₀≥1` such that every `B̄(z,R₀)` meets `Λ`. The sampling inequality for `k(·,z)`: `A ≤ ∑_Λe^{-π|λ-z|²}`. If all `|λ-z|>R₀`, by (12) for `k(·,z)` in the disjoint discs `B(λ,δ/2)` the sum is at most `c_{δ/2}∫_{|ζ-z|>R₀-δ/2}e^{-π|ζ-z|²}dm=c_{δ/2}e^{-π(R₀-δ/2)²}`, small for `R₀` large.
7. **Divergence.** `s_λ(T)=∑_{μ∈Λ,0<|μ-λ|≤T}|μ-λ|^{-2}`. Let `D_k={2^kR₀<|ζ-λ|≤2^{k+1}R₀}`, `k=1,…,m`, `T=2^{m+2}R₀`. Each `ζ∈D_k` is in some `B̄(μ,R₀)`; then `0<|μ-λ|≤T` and `|μ-λ| ≤ |ζ-λ|+R₀ ≤ (3/2)|ζ-λ|`. So `∑_k|D_k|/(2^{k+1}R₀)² ≤ ∫_{⋃D_k}|ζ-λ|^{-2} ≤ (9/4)πR₀²s_λ(T)`; `|D_k|=3π4^kR₀²`: `s_λ(T) ≥ m/(3R₀²)`.
8. **Contradiction.** `F=Λ∩B̄(0,2R)`, `R ≥ T`. By 5 and 7, `#(Λ∩B̄(0,R))·m/(3R₀²) ≤ C₁#(Λ∩B̄(0,2R))`. Covering: `π(R-R₀)² ≤ #(Λ∩B̄(0,R))πR₀²`, and D 8: `#(Λ∩B̄(0,2R)) ≤ (4R/δ+1)²`. With `R=max(T,2R₀,…)` the quotient of the numbers is bounded by a constant that does not depend on `m`: contradiction for `m` large.

**`lowerRiesz_of_lowerMZ`**: A 5 in `ℂⁿ⁺¹` for the finite set; for a subset of `Λ`, coefficients `0`.
**`eventually_lt_encard`.** By `succ_le_encard_of_lowerMZ`, `#Λ_n ≥ n+1` for `n≥n₀`. If the claim is false, `#Λ_n=n+1` for infinitely many `n`: `φ₁` strictly increasing (`Filter.extraction_of_frequently_atTop`); `exists_subseq_weaklyConverges` for `Λ∘φ₁` gives `φ₂`, `L`; `φ=φ₁∘φ₂`. (The paper does not say why a weak limit exists.) Theorem 5.1: `L` is sampling. `Λ'_n=Λ_n` if `#Λ_n=n+1`, `∅` if not, is a uniform interpolating family (previous statement; G 4) and `Λ'∘φ=Λ∘φ`. Theorem 6.2: `L` is interpolating. Contradiction. **6.1** follows.

# Notebook
Paper: K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*, Math. Z. 302 (2022) 1409–1428. Numbers refer to the journal version. Theorems 1.1 and 1.2 are correct as printed, with the conventions below; Theorem 1.3 is correct up to a missing square (E-15) and the condition `n ≥ n₀` (C-01).

## Errata
| Id | Place | Printed | Correct | Lean |
|---|---|---|---|---|
| E-01 | Prop. 3.1 (ii) | lower constant with `erf` | `¼ erfc(τ/√2)`; also in the estimates of the appendix | `IncompleteGamma` |
| E-02 | Prop. 3.1 (iii) | all `τ > 0`; the appendix treats only `n ≥ n₀(τ)` | `τ ≤ √n`, all `n ≥ 1`; false for `n = 1`, `τ = 2` | `IncompleteGamma` |
| E-03 | appendix, proof of Prop. 3.1 (iv) | `e^{-τ²}` | `e^{-τ²/2}` | `IncompleteGamma` |
| E-04 | Lemma 3.1, proof | `ln(1 + √π τ/√(n x))` treated as small for all `x` | not small for small `x`; the majorant increases with `\|z\|`, so take `x = 1 - ε`; `C` or `n₀` depends on `τ` | `IncompleteGamma` |
| E-05 | (13) | constant `c_ρ`, discs of radius `ρ` | the discs overlap, and (13) is false for small `ρ` (`f = 1`, hexagonal lattice, `ρ = 0.3`, `R = 0`: 11.8 against `c_ρ = 4.69`); radius `ρ/2`, constant `c_{ρ/2}` | `sampleSum_le_of_isSeparatedBy` |
| E-06 | Section 4, fact (i) | no condition on `Λ` | `Λ` relatively separated; false for `Λ = ℂ` | `fact_i_printed_false` |
| E-07 | Lemma 5.1; proof of (ii) | all `ε > 0`; Prop. 3.1 (v); `1/n!` | `ε < 1` in (i); (iii) is needed for `¼`; `\|Γ\|²/n!²`; `n` large; in the proof the formula for `k_n(z,w)` is the one of `k_n(w,z)` (only moduli are used) | `lemma5_1_ii` |
| E-08 | (15) | convergence for all discs, fixed multiplicities | false for points in the boundary, and when multiplicities change with `n`; one-sided inequalities are enough | `eq15_boundary_false`, `eq15_multiplicity_false`, `WeaklyConverges.limsup_le` |
| E-09 | Theorem 5.1, proof | constants `A/2`, `A/(2K)`; `‖p‖`; Lemma 5.1 (ii) for the outer points | `A/4`, `A/(4K)`; `‖p‖²`; Lemma 5.1 (i) | `theorem5_1` |
| E-10 | after Definition 6.1 | `‖p‖² ≤ A ‖a‖²` | `A^{-1}` | `lowerRiesz_iff_interpolation` |
| E-11 | Theorem 6.1, proof | `n - √n τ_n²` | `n - √n τ_n` | `theorem6_1_bounds` |
| E-12 | Prop. 6.1, proof | a weak limit is taken | its existence needs a compactness argument | `exists_subseq_weaklyConverges` |
| E-13 | Section 7 | `B φ_z = k_z` | `B φ_z = 2^{-1/4} e^{-iπxy} e^{-π\|z\|²/2} k_z` | `bargmann_gaussianShift` |
| E-14 | Sections 1 and 7 | `φ_z` with exponents of opposite sign | the two differ by `z ↦ z̄`; `h₀ = 2^{1/4} φ`, so the frame bounds of `π(λ)h₀` and `φ_λ` differ by `√2` | `theorem1_3` |
| E-15 | sampling inequality after (2); Theorems 1.3, 7.1 (lower bounds); proofs of Theorem 4.1 (twice), Lemma 5.1 (i), Theorem 6.2 | norms without squares | squares | `SamplingBounds`, `FrameBoundsAt` |
| E-16 | Theorem 4.1, proof; appendix | "Corollary 3.1" | Proposition 3.1 | – |
| E-17 | Theorem 5.1, proof, (i) | `#(Λ ∩ B̄(w,ρ)) ≤ C` for closed discs | open discs: a bound for the closed discs of `Λₙ` does not pass to the limit | `WeaklyConverges.encard_inter_ball_le` |
| E-18 | Theorem 7.1 | no condition on `τ` | `τ` large enough, as in Theorems 1.3 and 4.1 | `theorem7_1` |
| E-19 | Theorem 6.2, proof | `Re ⟨κ_μ, κ_{n,λ}⟩` without the phase `e^{iπ Im(λμ̄)}` | the phase tends to `1`; (20) holds | `tendsto_fockSq_normKernel_sub` |
| E-20 | Prop. 3.1 (i), (ii), proof | (10) with `a = n + 1` for the argument `n + √n τ` | the argument in (10) is `n + 1 + √(n+1) τ`; monotonicity in `x` and a smaller `τ` in (i) | – (S-01) |
| E-21 | appendix, lower bound | `≳ τ^{-1} e^{-τ²/2}` for all `τ > 0` | false as `τ → 0`; `(1+τ)^{-1} e^{-τ²/2}` | – |

## Clarifications
- C-01. Marcinkiewicz–Zygmund families, uniform interpolating families and Theorems 1.3, 7.1 are conditions for `n ≥ n₀`. The two theorems are false for small `n`: if `0 ∉ Λ` and `n = 0` the family can be empty.
- C-02. The definition of uniform interpolating families in the introduction does not contain the upper inequality of Definition 6.1. They are equivalent (`isUniformInterpolating_iff_isUniformRiesz`); the paper gives no proof.
- C-03. After Theorem 4.1 the paper says that the lower bound is `A`. The proof gives `A/2`, and `(1 - η) A` for `τ` large.

## Simplifications
- S-01. The limit of `Γ(n+1, n+√n τ)/n!` is computed by dominated convergence; the expansions (9), (10) are not used.
- S-02. Prop. 3.1 (iii): `(1-u)e^u ≤ e^{-u²/2}` holds on `[0,1]`, so the splitting at `1/2` is not needed. (v): comparison of `(1-u)e^u` and `(1+u)e^{-u}`.
- S-03. Theorem 6.1 needs only `#Λ_n ≤ C n`, which follows from the separation; `D⁺(Λ) < 1` is not used.
- S-04. No set is both sampling and interpolating: elementary proof (`blueprint/H_noriesz.md`); the paper quotes a reference.
- S-05. Theorem 6.1 is true for every `τ > 0`, because `n e^{-τ_n²/2} = e^{-τ√(2 log n) - τ²/2} → 0`; the Lean statement follows the paper (`τ` large).

## Not formalized
The expansions (9), (10), and the necessity of the density conditions; the paper quotes them. It uses (10) for Prop. 3.1 (i), (ii) and `D⁺(Λ) < 1` for Theorem 6.1; the proofs here use neither (S-01, S-03).

The words "exponentially fast" in Prop. 3.1 (iv) are `one_sub_incGamma_le`: `1 - Γ(n+1,x)/n! ≤ e^{-(n-x)²/(2n)}` for `0 ≤ x ≤ n`.

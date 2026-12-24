# Notebook
Paper: K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*, Math. Z. 302 (2022) 1409–1428. Numbers refer to the journal version. The main theorems (1.1, 1.2, 1.3) are correct as printed, with the conventions below.

## Errata
| Id | Place | Printed | Correct | Lean |
|---|---|---|---|---|
| E-01 | Prop. 3.1 (ii) | lower constant with `erf` | `¼ erfc(τ/√2)`; also in the estimates of the appendix | `IncompleteGamma` |
| E-02 | Prop. 3.1 (iii) | all `τ > 0` | `τ ≤ √n`; false for `n = 1`, `τ = 2` | `IncompleteGamma` |
| E-03 | Prop. 3.1 (iv) | `e^{-τ²}` | `e^{-τ²/2}` | `IncompleteGamma` |
| E-04 | Lemma 3.1, proof | `ln(1 + √π τ/√(n x))` treated as small for all `x` | not small for small `x`; the majorant increases with `\|z\|`, so take `x = 1 - ε`; `n₀` depends on `τ` | `IncompleteGamma` |
| E-05 | (13) | constant `c_ρ`, discs of radius `ρ` | the discs overlap; radius `ρ/2`, constant `c_{ρ/2}` | `sampleSum_le_of_isSeparatedBy` |
| E-06 | Section 4, fact (i) | no condition on `Λ` | `Λ` relatively separated; false for `Λ = ℂ` | `fact_i_printed_false` |
| E-07 | Lemma 5.1 (ii), proof | Prop. 3.1 (v); `1/n!` | (iii) is needed for `¼`; `\|Γ\|²/n!²`; `n` large | `lemma5_1_ii` |
| E-08 | (15) | convergence for all discs, fixed multiplicities | false for points in the boundary, and when multiplicities change with `n`; one-sided inequalities are enough | `eq15_boundary_false`, `eq15_multiplicity_false`, `WeaklyConverges.limsup_le` |
| E-09 | Theorem 5.1, proof | constant `A/2`; `‖p‖`; Lemma 5.1 (ii) for the outer points | `A/4`; `‖p‖²`; Lemma 5.1 (i) | `theorem5_1` |
| E-10 | after Definition 6.1 | `‖p‖² ≤ A ‖a‖²` | `A^{-1}` | `lowerRiesz_iff_interpolation` |
| E-11 | Theorem 6.1, proof | `n - √n τ_n²` | `n - √n τ_n` | `theorem6_1_bounds` |
| E-12 | Prop. 6.1, proof | a weak limit is taken | its existence needs a compactness argument | `exists_subseq_weaklyConverges` |
| E-13 | Section 7 | `B φ_z = e^{-π\|z\|²/2} k_z` | factor `2^{-1/4} e^{-iπxy}` | `bargmann_gaussianShift` |
| E-14 | Sections 1 and 7 | `φ_z` with exponents of opposite sign | the two differ by `z ↦ z̄` | `theorem1_3` |
| E-15 | (2) and Section 7 | norms without squares | squares | `SamplingBounds` |
| E-17 | Theorem 5.1, proof, (i) | `#(Λ ∩ B̄(w,ρ)) ≤ C` for closed discs | open discs: a bound for the closed discs of `Λₙ` does not pass to the limit | `WeaklyConverges.encard_inter_ball_le` |
| E-16 | Theorem 4.1, appendix | "Corollary 3.1 (i)" | Proposition 3.1 (i) | – |

## Clarifications
- C-01. Marcinkiewicz–Zygmund families, uniform interpolating families and Theorem 7.1 are conditions for `n ≥ n₀`.
- C-02. The definition of uniform interpolating families in the introduction does not contain the upper inequality of Definition 6.1. They are equivalent (`isUniformInterpolating_iff_isUniformRiesz`); the paper gives no proof.
- C-03. The lower bound in Theorem 4.1 can be `(1 - η) A` for `τ` large.

## Simplifications
- S-01. The limit of `Γ(n+1, n+√n τ)/n!` is computed by dominated convergence; the expansions (9), (10) are not used.
- S-02. Prop. 3.1 (iii): `(1-u)e^u ≤ e^{-u²/2}` holds on `[0,1]`, so the splitting at `1/2` is not needed. (v): comparison of `(1-u)e^u` and `(1+u)e^{-u}`.
- S-03. Theorem 6.1 needs only `#Λ_n ≤ C n`, which follows from the separation; `D⁺(Λ) < 1` is not used.
- S-04. No set is both sampling and interpolating: elementary proof (`blueprint/H_noriesz.md`); the paper quotes a reference.

## Not formalized
The expansions (9), (10), and the necessity of the density conditions; the paper quotes them and no result depends on them.

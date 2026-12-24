# Formalization of Gröchenig, Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Fock space* (Math. Z. 2022)

A Lean 4 / Mathlib formalization of

> K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Fock space*, Math. Z. 302 (2022), 1409–1428. MR4492500.

Page numbers are those of the journal. The formalization was directed by one of the authors.

A Marcinkiewicz–Zygmund family is a sequence of finite sets `Λₙ` such that the square of the norm of every polynomial `p` of degree at most `n` is comparable with the sampling sum `∑_{λ ∈ Λₙ} |p(λ)|² / kₙ(λ, λ)`, with constants that do not depend on `n`. Here the norm is the one of the Fock space and `kₙ` is the reproducing kernel of the polynomials. These families correspond to the sampling sets of the Fock space, and the uniform interpolating families correspond to its sets of interpolation. A consequence for Gabor frames: finitely many time-frequency shifts of the Gaussian are enough for the functions spanned by the first Hermite functions.

## What is proved

All the results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `MZFock`.

| Paper | Lean | File |
|---|---|---|
| **Theorem 1.1** (Theorems 4.1 and 5.1): finite sections of sampling sets are Marcinkiewicz–Zygmund families, and weak limits of these families are sampling sets | `theorem4_1`, `theorem4_1_bounds`, `theorem5_1`, `theorem1_1_ii` | `SamplingToMZ.lean`, `MZToSampling.lean` |
| **Theorem 1.2** (Theorems 6.1 and 6.2): the same for interpolation | `theorem1_2_i`, `theorem6_1`, `theorem6_1_bounds`, `theorem6_2`, `theorem1_2_ii` | `Interpolation.lean`, `InterpolationLimits.lean` |
| **Theorems 1.3 and 7.1**: Gabor frames for the spaces spanned by Hermite functions | `theorem1_3`, `theorem7_1`, `isFrame_gaussianShift_iff` | `GaborFrames.lean` |
| (6), Lemmas 2.1 and 2.2, reproducing kernels | `integral_fockDisc_norm_pow`, `lemma2_1`, `lemma2_2`, `integral_mul_conj_fockKernel`, `integral_mul_conj_fockKernelN` | `IncompleteGamma.lean`, `FockNorm.lean`, `FockHilbert.lean` |
| Proposition 3.1, Corollary 3.1, Lemma 3.1 | `proposition3_1_i`, …, `proposition3_1_v`, `one_sub_incGamma_le` (the exponential rate in (iv)), `corollary3_1`, `lemma3_1`, `tendsto_incGamma_div_factorial`, `erfc_pos` | `IncompleteGamma.lean` |
| (12), (13), corrected | `enorm_sq_mul_exp_le`, `sampleSum_le_of_iUnion` | `Tail.lean` |
| Section 4, fact (i), sufficiency (Lyubarskii; Seip, Wallstén), corrected; **Corollaries 4.1 and 6.1** | `isSamplingFock_of_one_lt_lowerBeurling`, `isInterpolatingFock_of_upperBeurling_lt_one`, `corollary4_1`, `corollary6_1` | `Density.lean` |
| Lemma 5.1, the transition region | `lemma5_1_i`, `lemma5_1_ii`, `lemma5_1_union`, `encard_transition_le` | `Distribution.lean` |
| Weak limits; (15), corrected | `weaklyConverges_iff`, `exists_subseq_weaklyConverges`, `WeaklyConverges.le_liminf`, `WeaklyConverges.limsup_le`, `WeaklyConverges.tendsto_sampleSum` | `WeakLimits.lean` |
| (17), Definition 6.1 and its equivalent forms | `isInterpolatingFock_iff_riesz`, `lowerRiesz_iff_interpolation`, `lowerRiesz_iff_posSemidef`, `isUniformInterpolating_iff_isUniformRiesz` | `Interpolation.lean`, `UniformEquivalence.lean` |
| **Proposition 6.1**, and no set is sampling and interpolating for the Fock space (Seip) | `proposition6_1`, `IsMZFamily.eventually_lt_encard`, `not_isSamplingFock_and_isInterpolatingFock` | `NoRieszBasis.lean` |
| Section 7: the Bargmann transform | `memFock_bargmann`, `exists_bargmann_eq`, `bargmann_gaussianShift`, `bargmann_hermiteFun` | `Bargmann.lean` |

Some statements of the paper are not true as they are printed, and this is proved too: `proposition3_1_iii_printed_false`, `fact_i_printed_false`, `eq15_boundary_false`, `eq15_multiplicity_false`.

Not formalized: the asymptotic expansions (9) and (10) of the incomplete gamma function, and the necessity of the density conditions. The paper quotes them and uses them in the proofs of Proposition 3.1 and Theorem 6.1; the proofs here do not need them.

## Statements

- The definitions are in [`MZFock/Defs.lean`](MZFock/Defs.lean) and use only Mathlib; two more, `tailConst` (the constant of (12)) and `gramMatrix`, are in `Tail.lean` and `Interpolation.lean`.
- Squares of norms and sampling sums have values in `[0, ∞]`, so a finite upper bound contains the convergence of the sum.
- `𝒫ₙ` is the set of the polynomials `p` with `p.natDegree ≤ n`.
- `IsMZFamily`, `IsUniformInterpolating` and `IsUniformRiesz` ask for the inequalities for `n ≥ n₀`, as in the paper; Theorems 1.3 and 7.1 are for `n ≥ n₀` too.

[`NOTEBOOK.md`](NOTEBOOK.md) lists the errors of the paper. Theorems 1.1 and 1.2 are correct as printed. The statements that needed a correction are Theorems 1.3 and 7.1 (the lower bound needs the square of the norm; `n ≥ n₀`, and in 7.1 also `τ` large), Proposition 3.1 (ii) and (iii), fact (i) of Section 4, the inequality (13), the limit (15), and some constants.

**Differences in the proofs.** The proofs follow the paper. The changes, with their reasons, are in `NOTEBOOK.md`.

## Repository

| Path | Content |
|---|---|
| `MZFock/` | the formalization |
| `FockHypersurfaces/` | a part of the formalization of MR2217685, unchanged, used only for the density conditions (`Lattice.lean`, `DensityTransfer.lean`, `Density.lean`; [`VENDORED.md`](VENDORED.md)) |
| `MZFockChallenge.lean`, `MZFockSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 64 main theorems. `MZFockChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems are `propext`, `Classical.choice` and `Quot.sound`.
- `MZFock/` has @FILES@ files and about @LINES@ lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of one of the authors; Mathlib and Tau Ceti come through it). Because of this library the project can be built only with access to it; `MZFockChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build MZFock
```

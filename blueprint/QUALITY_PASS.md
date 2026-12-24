# Quality pass

All the modules of `MZFock/` went through the Tau Ceti quality filters. `Defs.lean` is unchanged, and no reviewed statement changed (`scripts/check_statements.py scaffold-reviewed .`). `scripts/lbuild MZFock` gives no warning and `#lint in MZFock` passes. The vendored `FockHypersurfaces/` was not touched.

## Q1. Library lemmas in place of our own
* `IncompleteGamma`: `TauCeti.integral_comp_add_right_Ioi`, `tendsto_integral_Ioi_zero`.
* `HilbertTools`, `FockHilbert`: `eNorm_inner_le_eNorm`. `Interpolation`: `norm_smul_inv_norm`, `Finset.property_of_mem_map_subtype`.
* `Tail`: `AnalysisToolkit.encard_mul_le_measure`. `Bargmann`: `TauCeti.eLpNorm_two_sq_eq_lintegral`. `Density`: `ENNReal.lt_iff_exists_real_btwn`.
* `UniformEquivalence`: `TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub`, `Nat.descFactorial_pos`.

For the other general lemmas the search was by name and with `exact?` on 52 statements: it found one, found nothing for 30 and did not finish for 21, which does not show that these are absent. The other lemmas were not searched with `exact?`. `exists_partition_of_encard_le` is close to `AnalysisToolkit.isFiniteUnionSeparatedFor_of_encard_le`, which does not keep the number of pieces and the separation.

## Q2. Lemmas proved twice
One public copy with a docstring:
* `IncompleteGamma`: `norm_fockKernel_self`, `lowerGamma_nonneg`, `lowerGamma_div_factorial`.
* `FockNorm`: `fockSq_eval_one`, `MemFock.const_mul`, `differentiable_of_hasSum_mul_pow`, `hasSum_taylorCoeff_mul_pow`.
* `FockHilbert`: `norm_sq_kernelVec`, `norm_sq_kernelVecN`.
* `Tail`: `tailConst_nonneg`, `fockSq_fockKernel`, `encard_le_natCeil_of_le_ofReal`.
* `Interpolation`: `norm_inv_sqrt_smul_kernelVec`, `norm_inv_sqrt_smul_kernelVecTrunc`, `tsum_enorm_sq_ite_eq`, `MemFock.norm_mul_exp_le_of_apply_eq_zero`.
* `DensityTransfer`: `volume_complex_ball_eq_ofReal`. `Bargmann`: `enorm_bargmann_sq_mul`.

Left: the private `volume_ball_eq` in `Lattice.lean` repeats the volume of a disc; the file is a copy (`VENDORED.md`).

## Q3. Hypotheses and imports
Unused hypotheses are dropped in two private lemmas. The linters report no unused argument. Imports were checked by reading, not with a tool; unused ones are removed in `Density`, `FockHilbert`, `UniformEquivalence` and `WeakLimits`.

## Q4. Long declarations
The proofs of Lemma 3.1, Theorem 4.1, Proposition 6.1 and `eq15_multiplicity_false` are split into private lemmas that state a step. The longest declaration has 74 lines.

## Q5. Names and docstrings
Module docstrings say what is proved and how, with the numbers of `NOTEBOOK.md`. Every public declaration has a docstring.

## Q6. Blueprint
Every document has "Implementation notes" with the differences.

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `exists_interpolation_constant`, `le_norm_sum_sq_of_interpolation`, `exists_interpolation_of_le_norm_sum_sq`, `norm_sum_sq_le_iff_sum_inner_sq_le` | `HilbertTools` | Riesz sequences, interpolation and Bessel inequality in a Hilbert space |
| `incGamma` and its lemmas, `factorial_le_stirling`, `tendsto_incGamma_div_factorial` | `IncompleteGamma` | `Γ(n+1,x)` as a finite sum, and the limit of `Γ(n+1, n+√n τ)/n!` |
| `hasSum_taylorCoeff_mul_pow`, `differentiable_of_hasSum_mul_pow` | `FockNorm` | power series that converge in the whole plane |
| `exists_partition_of_encard_le` | `Tail` | partition in separated sets, with the number of pieces and the separation |
| `encard_le_natCeil_of_le_ofReal` | `Tail` | from a bound in `[0, ∞]` to a bound in `ℕ` |
| `WeaklyConverges` and its lemmas, `exists_subseq_weaklyConverges` | `WeakLimits` | weak limits of sets in the plane, compactness |
| `not_isSamplingFock_and_isInterpolatingFock` | `NoRieszBasis` | no set is sampling and interpolating for the Fock space |
| `le_sum_inv_sq`, `sum_sum_inv_sq_le` (private) | `NoRieszBasis` | logarithmic divergence of `∑ \|μ - l\|⁻²` over a relatively dense set; Schur's argument |
| `isSamplingFock_of_one_lt_lowerBeurling`, `isInterpolatingFock_of_upperBeurling_lt_one` | `Density` | the sufficient density conditions in the Fock space |
| `exists_entire_zeros`, `lintegral_area_one`, the lattice counts | `DensityTransfer`, `Lattice` | copied from MR2217685; used now in several papers |
| `memFock_bargmann`, `exists_bargmann_eq`, `bargmann_hermiteFun` | `Bargmann` | the Bargmann transform is a unitary map and sends the Hermite functions to the monomials |
| `exists_eq_prod_mul`, `circleAverage_norm_add_sq` (private) | `UniformEquivalence` | division of a holomorphic function by a polynomial; the average of `‖u + v‖²` |

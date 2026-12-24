# D. `Tail` ((12), (13), separation)
1. `enorm_sq_div_fockKernel`: `K(w)=e^{π|w|²}`.
2. **(12).** `g(ζ)=f(w+ζ)e^{-πw̄ζ}` is entire, `g(0)=f(w)`. Mean value property on `B(0,ρ)` and Cauchy–Schwarz: `|g(0)|² ≤ (πρ²)^{-1}∫_{B(0,ρ)}|g|²`. With `z=w+ζ`: `|g(ζ)|²e^{-π|w|²}=|f(z)|²e^{-π|z|²}e^{π|ζ|²}`, and `e^{π|ζ|²} ≤ e^{πρ²}`.
3. **Derivative.** `f(w)=0`, so `g'(0)=f'(w)`. Cauchy on `|ζ|=ρ/2`: `|g'(0)| ≤ (2/ρ)max|g|`; mean value on `B(ζ,ρ/2) ⊆ B(0,ρ)`: `|g(ζ)|² ≤ (4/(πρ²))∫_{B(0,ρ)}|g|²`. So `C=16e^{πρ²}/(πρ⁴)`.
4. **`tsum_lintegral_ball_eq`.** The discs `B(λ,δ/2)` are disjoint and `Λ` is countable (`lintegral_biUnion`). **(13).** (12) with radius `δ/2`; the discs lie in `{|z|>R-δ/2}`. Union: `sampleSum_mono`, `sampleSum_iUnion_le`. All points: `R` arbitrary negative, or the same proof without `R`.
5. **`encard_inter_closedBall_le`.** `f=k(·,z)`: `‖f‖²=e^{π|z|²}`, `|f(λ)|²/K(λ)=e^{π|z|²}e^{-π|λ-z|²} ≥ e^{π|z|²}e^{-πr²}` for `|λ-z| ≤ r`. `mul_encard_le_sampleSum`.
6. **Partition.** Induction on `N` as in the library (`isFiniteUnionSeparatedFor_of_encard_le`): a maximal `δ`-separated subset `Λ'` (`AnalysisToolkit.exists_subset_separated_cover`) covers `Λ` with discs of radius `δ`, so `Λ∖Λ'` has at most `N-1` points in each disc.
7. **iff.** (⇒) 5 with `r=1`, `N=⌈Be^π⌉`, 6 with `δ=1`. (⇐) 4 (constant plus `1` to have `B>0`).
8. **Counting.** The discs `B(λ,δ/2)`, `λ∈Λ∩B̄(z,r)`, are disjoint and lie in `B(z,r+δ/2)`: `N(δ/2)² ≤ (r+δ/2)²`. For `r<0` the disc is empty. Finite: 8 for each piece.

## Implementation notes
- 3: the constant is `256e^{πρ²}/(πρ⁴)` (the derivative estimate of AnalysisToolkit), not `16e^{πρ²}/(πρ⁴)`.
- 5: `‖k(·,z)‖²=e^{π|z|²}` is the public lemma `fockSq_fockKernel`.
- 6: the conversion of a count bounded in `ℝ≥0∞` into a natural number (also used in `Distribution` and `MZToSampling`) is `encard_le_natCeil_of_le_ofReal`.
- 8: uses `AnalysisToolkit.encard_mul_le_measure`.

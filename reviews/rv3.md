# Referee rv3: `NoRieszBasis`, `Density`, `Bargmann`, `GaborFrames`, `UniformEquivalence`

No blocker. No statement in these five modules is false, and no constant in the documents is wrong. The two majors are in the errata table of `NOTEBOOK.md`.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `NoRieszBasis` (H) | accept | accept; every step and constant checked; small completions 3–6 |
| `Density` (I) | accept | accept; the vendored theorems give the statements; wrong file pointers, 7 |
| `Bargmann` (J) | accept | accept; add library names, 8 |
| `GaborFrames` (J) | accept | accept |
| `UniformEquivalence` (K) | accept | accept; every step and constant checked; one unspecified space, 9 |
| `NOTEBOOK.md` (E-06, 10, 12, 13, 14, 15) | – | E-13 and E-15 misquote the paper (1, 2); the others are right |

## Majors
**1. `NOTEBOOK.md` E-13: wrong quotation.** p. 1425 prints `Bφ_z(w) = k_z(w) = e^{π z̄ w}`, with no factor at all (checked in the image of the page). The table says that the paper prints `B φ_z = e^{-π|z|²/2} k_z`, and gives only `2^{-1/4} e^{-iπxy}` as the missing factor. `bargmann_gaussianShift` is right (error `1e-11` numerically).
Fix. Printed: `B φ_z = k_z`. Correct: `B φ_z = 2^{-1/4} e^{-iπxy} e^{-π|z|²/2} k_z`.

**2. `NOTEBOOK.md` E-15: wrong place.** Formula (2) is printed with squares, so there is no mistake in (2). The square is missing in: the lower bound of the sampling inequality for `ℱ²` after (2), p. 1410; the lower bounds in Theorem 1.3 (p. 1412) and Theorem 7.1 (p. 1425); and twice in the proof of Theorem 4.1, p. 1417 (`(A/2)‖p‖`, `C⁻¹B‖p‖`).
Fix. Place: "sampling inequality after (2), Theorems 1.3 and 7.1 (lower bounds), proof of Theorem 4.1". Lean: `SamplingBounds`, `FrameBoundsAt`.

## Minors
**3. `NoRieszBasis.lean`, import.** `succ_le_encard_of_lowerMZ` (used for `eventually_lt_encard`) is in `SamplingToMZ`, which is not imported, directly or through other modules (checked: unknown identifier). `blueprint/README.md` lists the dependency.
Fix: `public import MZFock.SamplingToMZ`.

**4. H 2, constant `M`.** The "interpolation constant `M` (module G)" is not a statement of module G. It is not needed.
Fix: "by the sampling inequality for `g_λ`, `A‖g_λ‖² ≤ ∑_Λ|g_λ|²/K = e^{-π|λ|²}`, so `M = A⁻¹`". Interpolation is then used only for the existence of `g_λ` and for `δ` (`IsInterpolatingFock.exists_isSeparatedBy`).

**5. H 6 and H 8, choice of the radii.** H 6 needs `R₀ > δ/2`: write "`R₀ ≥ max(1, δ)`". In H 8 "`R = max(T, 2R₀, …)`" is not complete: write "`R = max(T, δ)`; `T ≥ 8R₀`, so `(R-R₀)² ≥ R²/4` and `(4R/δ+1)² ≤ 25R²/δ²`, hence `m ≤ 300 C₁R₀⁴/δ²`".

**6. H 4 and H 6, sums over disjoint discs.** `sampleSum_le_of_isSeparatedBy` is stated only for `{|z| > R-δ/2}`, centre `0`. H 6 needs the centre `z`, and H 4 needs the same sum for the derivative, so the argument would be written three times.
Fix (module D, optional helper): for `F : ℂ → ℝ≥0∞` measurable, `IsSeparatedBy δ Λ`, `0 < δ`: `∑' w : Λ, ∫⁻ z in ball w (δ/2), F z = ∫⁻ z in ⋃ w ∈ Λ, ball w (δ/2), F z`. Use it in (13), H 4 and H 6.

**7. I, "Transfer": file names.** What exists, and where:
- `exists_entire_zeros` is only in `MR2217685/FockHypersurfaces/Lines.lean` (line 79). `Sequences.lean` only uses it. It is not vendored and not in Tau Ceti under this name. It uses `TauCeti.exists_holomorphic_with_zero_orders`, module `TauCeti.Analysis.Complex.PrescribedZeros`, which is compiled in the store.
- Hausdorff measure of dimension `0`: the lemma is `FH.lintegral_area_one`, also in `Lines.lean`. It is not in `Area.lean` and not in `Sequences/Slices.lean`. It uses Mathlib's `Measure.hausdorffMeasure_zero_singleton`.
- Lattice counts: `le_ncard_lattice` (needs `a ≤ r`) and `ncard_lattice_le` (needs `0 ≤ r`), in `Sequences/Lattice.lean`, only in MR2217685. The file imports `FockHypersurfaces.Lines`; here replace it by `FockHypersurfaces.Planar`.

`exists_entire_zeros`, `lintegral_area_one` and the proof of `IsWeight (π/2) (π/2)` compile here with `import MZFock.Density` and `import TauCeti.Analysis.Complex.PrescribedZeros` (`scratch/rv3/G.lean`; it can be reused). I did not compile the lattice file here.
Fix: replace the pointers by these. Name also `FH.fockNorm_rpow`, `FH.traceNorm_rpow`, `FH.levi_const_mul`, `FH.levi_norm_sub_sq`.

**8. J 2 and J 5, library names.**
- Plancherel on `L¹ ∩ L²`: `MeasureTheory.Integrable.eLpNorm_fourier_two_eq` and `…integral_norm_fourier_sq_eq` (`TauCeti.Analysis.Fourier.LpSpace`, compiled). Mathlib's `Lp.norm_fourier_eq` alone does not identify the integral. The variable is `ξ = -y`.
- Holomorphy: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- Hermite: `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian` with `s = 2√π t` gives "polynomial times Gaussian", and the integrability that `integral_mul_deriv_eq_deriv_mul_of_integrable` asks for in each integration by parts. The document does not mention this integrability.
- The modules `TauCeti.Analysis.HeisenbergModel.Fock.*` have a Bargmann transform, but none of them is compiled in the store: they cannot be used.

**9. K 1, the space for the duality.** "By duality (A 4)" needs a Hilbert space that contains `κ_w` and `p`; none is named.
Fix: use circle averages and no Hilbert space. "`a_w = (1-|w|²)^{1/2}p(w)`, `S = ∑|a_w|²`. By Cauchy's formula `S` is the circle average of `p·conj y`; Cauchy–Schwarz: `S² ≤ ‖y‖²‖p‖² ≤ M S‖p‖²`." Parseval for `p` and `q`: `Polynomial.sum_sq_norm_coeff_eq_circleAverage` (Mathlib; the sum there is over `p.support`). For `h` and `y` only circle averages are needed.

**10. `lowerRiesz_of_lowerMZ`, hypotheses.** `hA` is not necessary: for `A ≤ 0` the conclusion is trivial (checked in Lean). The equality `hn` can be `Λ.encard ≤ (n + 1 : ℕ)`.
Fix (optional): remove `hA`; the proof starts with the cases `A ≤ 0`, `0 < A`.

**11. Errata that are missing in `NOTEBOOK.md`.**
- Theorem 7.1 does not say "for `τ` large enough", which Theorems 1.3 and 4.1 do; its proof is Theorem 4.1. `theorem7_1` has `τ ≥ τ₀`. (I do not claim that it is false for small `τ`.)
- Theorems 1.3 and 7.1 have no `n ≥ n₀`, and they are false for small `n`: if `0 ∉ Λ` and `n = 0`, the family is empty and `V_0 ≠ 0`. C-01 names only Theorem 7.1; add Theorem 1.3.
- Theorem 1.3 has the family `{π(λ)h_0}` and the sum with `φ_λ`; Theorem 7.1 has `𝒢(h_0,Λ) = {φ_λ}`. But `h_0 = 2^{1/4}φ`, so the bounds change by `√2`. Add to E-14.

## What was checked
**Vendored theorems.** All files are identical to MR2217685, and `Planar.lean` to MR3459956. `FH.exists_extension`, `FH.exists_sampling_constant` and `FH.leviMass_log_line` use only the three standard axioms.
With `n = 1`, `p = 2`, `φ = (π/2)‖x‖²`: `pφ = π‖x‖²`; `levi φ = (π/2)‖v‖²`, so `m = M = π/2`; `leviMass φ z r v = (π/2)‖v‖²πr²`; `leviMass (log|σ|) z r v = (π/2)‖v‖²#(Γ ∩ ball z r)`. So the density conditions are exactly `#(Γ ∩ ball z r) ≥ (1+c)πr²` for every `z` and `≤ (1-c)πr²`, with open discs, as in `isSamplingFock_of_le_encard` and `isInterpolatingFock_of_encard_le`. The other hypotheses are `IsDefining`, `IsUniformlyFlat (δ/2)` and `IsHolomorphicOn`; `Planar.lean` has the three lemmas. `c ≥ 1` in the interpolation theorem is not a problem (`ofReal` of a number `≤ 0` is `0`).

**H.** Steps 1–8, the constants `9/4`, `3π4^k R₀²`, `m/(3R₀²)`, the Schur step, and the passage to subsequences with `Λ'_n`.

**I.** Beurling densities (closed discs, change to open discs), the counterexample `Λ = ℂ`, Corollaries 4.1 and 6.1 for all `n` and `ε ≥ 1`. Lattice counts also numerically for `d = 0.6, 1.25, 2`.

**J.** All exponents and constants by hand. Numerically: items 1 and 3, `B h_k = e_k` and orthonormality for `k ≤ 7` (errors below `1e-10`).

**K.** Blaschke step, orthogonality, `w_j`, the identity for `|p|²/K_n`, `W(ζ)(1-|ζ|²) ≥ 1/4` (minimum found `0.66`, `n < 400`), final constant `16/A`. Numerically no counterexample to step 1 (300 random sets). The constant of statement 2 depends only on `A`, for all `n` and `Λ`.

**Errata.** E-06, E-10, E-12 and E-14 agree with the PDF.

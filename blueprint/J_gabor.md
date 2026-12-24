# J. `Bargmann`, `GaborFrames` (Section 7)
1. **`integral_mul_conj_gaussianShift`.** `conj φ_z(t)=e^{2πiyt-π(t-x)²}=e^{-πx²}e^{2πzt-πt²}`, so `⟨f,φ_z⟩=e^{-πx²}e^{πz²/2}2^{-1/4}Bf(z)`, and `-πx²+πz²/2=-π|z|²/2+iπxy`. (No hypothesis on `f`: constants go out of the integral.)
2. **Isometry.** `f∈L²`. `t ↦ e^{2πzt-πt²}` is in `L²`, so the integral exists; it is entire in `z` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). By 1, `|Bf(z)|²e^{-π|z|²}=√2|∫f(t)e^{-π(t-x)²}e^{2πiyt}dt|²`. For fixed `x`, `t ↦ f(t)e^{-π(t-x)²}` is in `L¹∩L²`; Plancherel in `y` (`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`, `TauCeti.Analysis.Fourier.LpSpace`; frequency `-y`): `∫=√2∫|f(t)|²e^{-2π(t-x)²}dt`; Tonelli and `∫√2e^{-2πs²}ds=1`.
3. **`bargmann_gaussianShift`**: Gaussian integral (`integral_cexp_quadratic` or `fourierIntegral_gaussian`): exponent `-2πt²+2πt(z̄+w)-πx²`; `∫=2^{-1/2}e^{π(z̄+w)²/2-πx²}`; times `2^{1/4}e^{-πw²/2}`; `πz̄²/2-πx²=-π|z|²/2-iπxy`.
4. **Onto.** `J : L²(ℝ) → ℓ²`, `ofL2(Jf)=Bf`, is a linear isometry (2, linearity, injectivity of `ofL2`); its range is complete, so closed. If `d⊥range J`, by 3 `⟨kernelVec z,d⟩=0`, `ofL2 d=0`, `d=0`. So `J` is onto.
5. **Hermite.** `h_k=c_ke^{πt²}D^ke^{-2πt²}` is a polynomial times `e^{-πt²}`, so it is in `L²`. (The modules `TauCeti.Analysis.HeisenbergModel.Fock` are not compiled; do not use them.) `∫e^{πt²}D^k(e^{-2πt²})e^{2πzt-πt²}dt=∫D^k(e^{-2πt²})e^{2πzt}dt=(-2πz)^k∫e^{-2πt²+2πzt}dt=(-2πz)^k2^{-1/2}e^{πz²/2}` (`k` integrations by parts, `integral_mul_deriv_eq_deriv_mul_of_integrable`; induction). `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian` with `s=2√π t` gives "polynomial times Gaussian" and the integrability that each step needs. So `Bh_k=c_k2^{-1/4}(-2π)^kz^k=e_k`.
6. **Orthonormal.** `J` preserves inner products and `e_k` corresponds to the `k`-th basis vector (C 8).
7. **Frame iff.** By 1, `|⟨f,φ_λ⟩|²=2^{-1/2}|Bf(λ)|²/K(λ)`; `‖f‖=‖Bf‖`; `B` is onto. The constants change by `√2`.
8. **`Vₙ`.** Span induction: `B` maps it to polynomials of degree `≤n`.
9. **Theorem 7.1.** `f∈V_n`, `p=Bf∈𝒫_n`. Upper inequality: sampling. Lower: Theorem 4.1 gives `A'‖p‖² ≤ ∑_{Λ_n}|p|²/K_n`, and Corollary 3.1 `K_n ≥ cK` on `π|z|² ≤ n+√nτ`; so `∑_{Λ_n}|p|²/K ≥ cA'‖p‖²`. The bounds hold for `n≥n₀`; for small `n` the set can be empty.
10. **Conjugation.** `f^*(z)=conj f(z̄)` is an isometry of `ℱ²`, `|f^*(λ)|=|f(λ̄)|`. **Theorem 1.3**: `(h_0)_z(t)=2^{1/4}φ_{z̄}(t)`; use 7.1 for `{λ̄}`; the discs are invariant.

## Implementation notes
* 2 and 7: the identity `|Bf(z)|²e^{-π|z|²}=√2|⟨f,φ_z⟩|²` is the public lemma `enorm_bargmann_sq_mul`, used both for the isometry and for the frame equivalence.
* 5: the polynomials are defined by recursion (`gaussPoly`); `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian` is not used.

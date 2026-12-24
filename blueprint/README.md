# Blueprint: Marcinkiewicz–Zygmund inequalities for polynomials in Fock space
Source: `literature/10.1007_s00209-022-03087-4.pdf` (journal version; authoritative; text in `work/paper.txt`). The TeX of arXiv v1 has small differences (`NOTEBOOK.md`).
Lean: library `MZFock`, namespace `MZFock`; dependency AnalysisToolkit v0.3.0 (Mathlib, Tau Ceti); vendored `FockHypersurfaces/` (`VENDORED.md`). Squares of norms and sampling sums have values in `ℝ≥0∞`; `p.natDegree ≤ n` is `p ∈ 𝒫ₙ`.

| Module | Paper | Document | Depends on |
|---|---|---|---|
| `Defs` | all definitions | – | – |
| `SampleSum`, `HilbertTools` | sampling sums; Riesz, Bessel, interpolation in Hilbert spaces | A | Defs (`SampleSum`) |
| `IncompleteGamma` | Lemma 2.1, Section 3, appendix | B | Defs |
| `FockNorm`, `FockHilbert` | Section 2: (3), (6), Lemma 2.2, reproducing kernels | C | SampleSum, IncompleteGamma, HilbertTools (`FockHilbert`) |
| `Tail` | (12), (13), separated sets | D | FockHilbert |
| `SamplingToMZ` | Theorem 4.1 = 1.1 (i) | E | Tail |
| `Distribution` | Lemma 5.1, the transition region | E | Tail |
| `WeakLimits` | weak limits, (15) | F | Tail |
| `MZToSampling` | Theorem 5.1 = 1.1 (ii) | F | Distribution, WeakLimits |
| `Interpolation` | (17), (18), Theorem 6.1 = 1.2 (i) | G | Tail |
| `InterpolationLimits` | Theorem 6.2 = 1.2 (ii) | G | Interpolation, WeakLimits |
| `NoRieszBasis` | Proposition 6.1 | H | MZToSampling, InterpolationLimits, SamplingToMZ |
| `Lattice`, `DensityTransfer` | lattice counts; from discrete sets to hypersurfaces of `ℂ¹` | I | Tail, FockHypersurfaces |
| `Density` | fact (i) of Section 4, Corollaries 4.1, 6.1 | I | SamplingToMZ, Interpolation, Lattice, DensityTransfer, FockHypersurfaces |
| `Bargmann`, `GaborFrames` | Section 7, Theorems 7.1, 1.3 | J | FockHilbert, SamplingToMZ |
| `UniformEquivalence` | "Equivalently" in Definition 6.1 | K | Interpolation, Distribution |

Notation of the documents: `K(z)=k(z,z)=e^{π|z|²}`, `K_n(z)=k_n(z,z)`, `Q_n(ζ)=Γ(n+1,ζ)/n!`, `‖f‖²` the Fock norm, `E(z)=e^{-π|z|²}`, `B(a,r)` discs, `c_ρ=e^{πρ²}/(πρ²)`.
Rules for proofs: `GUIDE_impl.md`. Referees: `GUIDE_review.md`. Quality pass: `GUIDE_quality.md`, `QUALITY_PASS.md`.

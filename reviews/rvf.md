# Final referee rvf: statements against the printed paper

Order of work: PDF (all 20 pages, as images) and `MZFockChallenge.lean` first; then `NOTEBOOK.md`, `README.md`, `formalization.yaml`, `fixed/`; `reviews/` and `blueprint/` last. Scripts: `scratch/rvf/` (`num.py`, `num2.py`, `cmpst.py`, `wd.py`).

**Verdict.** The Lean statements say what the paper says. No wrong constant, no vacuous statement, no unsatisfiable hypothesis, no junk value that matters. All 21 errata are right. **0 blockers, 4 should fix, 11 minor**; all but finding 10 (optional, a statement list) are in the texts, none asks for a change of a proved statement.

## Findings

### Should fix
1. **`NOTEBOOK.md`, first paragraph: "The main theorems (1.1, 1.2, 1.3) are correct as printed".** Not true for 1.3, by the notebook itself. p. 1412 prints `A‖f‖₂ ≤ ∑|⟨f,φ_λ⟩|² ≤ B‖f‖₂²`: the first inequality is not homogeneous and fails for `cf`, `c → 0` (E-15); and it has no `n ≥ n₀`, without which it is false (C-01). `README.md` ("The main theorems are correct. The statements that needed a correction are …") leaves out the square in Theorems 1.3 and 7.1 and the condition on `τ` in 7.1 (E-18).
   Fix: "Theorems 1.1 and 1.2 are correct as printed; Theorem 1.3 is correct up to a missing square (E-15) and the condition `n ≥ n₀` (C-01)". In the README add "the square of the norm in Theorems 1.3 and 7.1, and `τ` large in 7.1".
2. **`formalization.yaml`, `description` and `status.scope`: "The results that the paper quotes and uses are proved too", "Proved: all the results of the paper, and the quoted results that it uses".** Too strong. The paper quotes *and uses* two things that are not proved: (10), in the proof of Prop. 3.1 (i), (ii) (p. 1415), and the necessity of `D⁺(Λ) < 1`, in the proof of Theorem 6.1 (p. 1422). The Lean proofs avoid them (S-01, S-03). The same file says two paragraphs later that they are not proved. `NOTEBOOK.md`, "Not formalized" ("no result depends on them") has the same ambiguity; the README ("no result here depends on them") is right.
   Fix: "The quoted results that the formal proofs need are proved too"; in the notebook "the paper uses (10) for Prop. 3.1 and `D⁺(Λ) < 1` for Theorem 6.1; the proofs here do not (S-01, S-03)".
3. **`formalization.yaml`, `status.scope`: "About 1600 lines in MZFock/ (18 files)".** `wc` gives 8580 lines in 19 files. It is not a visible placeholder: the number was computed from the scaffold. Fix: run `scratch/make_yaml.py` again after the quality pass.
4. **`fixed/mz_fock_fixed.pdf`, p. 6, before Lemma 2.2.** "Consequently, the energy of a polynomial `p ∈ 𝒫ₙ` is concentrated `B_ρ` with `ρ = √(n/π)`, the so-called bulk region." This sentence is not in the journal (p. 1413); it comes from arXiv v1 (`base.tex`, line 388), and `align.py` does not remove it. It is not in `CHANGES.md` and not marked red, so it looks like text of the printed paper (it also lacks "in"). The word comparison (`wd.py`) finds no other difference of this type.
   Fix: remove it in `align.py`.

### Minor
5. **`fixed/mz_fock_fixed.pdf`, p. 9, before (13).** "with separation ρ > 0, then (the distance between two points of the same subset is at least ρ), then, by (12) …": "then" twice. Fix: delete the first "then" in the entry E-05 of `corrections.py`.
6. **`fixed/`, p. 15, after Definition 6.1.** With `A⁻¹` the interpolation property is equivalent to the *left* inequality of (18) only. That it implies the right one is C-02, "the paper gives no proof". The corrected paper still says only "Equivalently". Fix: add "(for the left inequality; the right one, with another constant, follows too, see `NOTEBOOK.md`, C-02)".
7. **`fixed/`, p. 18, Theorem 7.1: `𝒢(h₀,Λ) = {φ_λ : λ ∈ Λ}`.** E-14 says that `h₀ = 2^{1/4}φ`, and (ii) of Section 7 defines `φ_z` without the factor, but the formula is unchanged. Fix: `𝒢(φ,Λ)`, or "up to the factor `2^{1/4}`".
8. **p. 1419 (not in the notebook).** "Recall that `k_n(z,w) = e^{π z̄ w}Γ(n+1, π z̄ w)/n!`": this is `k_n(w,z)`, the conjugate of (3). Checked numerically. No effect, only moduli are used. Fix: add it to E-07 and correct it in `fixed/` (p. 11).
9. **Prop. 3.1 (iv), "and exponentially fast".** `proposition3_1_iv` has only the uniform convergence. The rate is proved (`one_sub_incGamma_le`: `1 - Γ(n+1,x)/n! ≤ e^{-(n-x)²/(2n)}` for `0 ≤ x ≤ n`), but the theorem is not among the 62, and neither the README nor the notebook names it. Fix: add it to the README table (better: to the comparator list too).
10. **`erfc > 0` (optional).** `proposition3_1_ii` and `theorem4_1_bounds` have the constants `erfc(τ/√2)/4` and `4/erfc(τ/√2)`; the paper says `C(τ) > 0`. Positivity is clear mathematically and proved (`erfc_pos`), but it is not in the challenge file. Fix: add `erfc_pos` to the list, or `0 < erfc (τ/√2) / 4 ∧ …`.
11. **E-04, "`n₀` depends on `τ`".** This is about the constant 1. The printed Lemma 3.1 has a constant `C`; if `C` may depend on `ε` and `τ`, the printed "`n` large enough depending on `ε`" is not wrong (for each of the finitely many smaller `n` the left side is bounded on a compact set). With `C = 1`, `ε = 1/2`, `τ = 2` the quotient of the two sides is 22 for `n = 20`, 1.39 for `n = 100`, `8·10⁻⁸` for `n = 400`. Fix: "`C` or `n₀` depends on `τ`". The gap in the proof (small `x`) is real, and the correction is right.
12. **E-05.** The numbers 11.8 and 4.69 are right, for `R = 0` (the origin excluded). The notebook does not give `R`. Fix: add "`R = 0`". (`R = 0.5` also works: 7.31 against 4.14.)
13. **`README.md`, "The definitions are in `MZFock/Defs.lean`".** `tailConst` is in `Tail.lean` and `gramMatrix` in `Interpolation.lean`; both occur in the main statements. Fix: say so.
14. **`NOTEBOOK.md`, order of the table.** E-17 is before E-16. In E-19 the printed formula has two different points, `⟨κ_{λ_j}, κ_{n,λ_j^{(n)}}⟩` (with `μ = λ_j`, `λ = λ_j^{(n)}`); write `⟨κ_μ, κ_{n,λ}⟩`. As written, `⟨κ_λ, κ_{n,λ}⟩` has no phase.
15. **`README.md`, "Checks": the log `comparator/last_run.log`.** It was empty at 15:08 on 24 Dec (a run was in progress). The sentences on the comparator in the README and the yaml are true only after this run ends without errors. `blueprint/QUALITY_PASS.md` does not exist yet (quality pass, as announced).

**Remark (optional, not a finding).** Theorem 6.1 is true for *every* `τ > 0`: `n e^{-τ_n²/2} = e^{-τ√(2 log n) - τ²/2} → 0`. "`τ` large enough" is needed only to have it from this factor without using `n → ∞`. It could be a line in "Simplifications". The Lean statement follows the paper.

## Checked without findings

**Definitions.**
- (1), (3), (4), (5), `e_k`, `k`, `κ`: constants and orientation. `K(λ,λ)` is never 0 (`kₙ(0,0) = 1`), so there is no division by zero in the sampling sums.
- `fockDisc x` is `B_ρ` with `πρ² = x`, and empty for `x < 0` (used for small `n` in Theorem 6.1).
- `incGammaC` is the analytic extension (integral over a horizontal half-line); Lemma 2.1 verified numerically at a complex point.
- Sampling bounds, `IsMZFamily`, both definitions of uniform interpolation, (17), (18): finite sets and `n ≥ n₀` as in the paper; sums in `[0,∞]`, so divergence is not hidden; the zero polynomial has `natDegree 0`, harmless.
- The hypotheses can be satisfied: `exists_isSeparatedBy_beurling_eq` with the density theorems gives sampling and interpolating sets; Corollaries 4.1 and 6.1 give families.
- Densities: normalized with the area, critical value 1, right for the weight `e^{-π|z|²}`; closed discs do not change them.
- Weak limits: `Metric.hausdorffDist` is between bounded nonempty sets because `r > 0` and the circle is included, so its value 0 for infinite distance does not occur. Non-closed limits are allowed (more general).
- Bargmann transform, `φ_z`, `g_z`, `h_k` with the explicit `c_k`: numerically `B h_k = e_k` and `‖h_k‖ = 1` for `k ≤ 3`. All integrals in `FrameBoundsAt` are of products of `L²` functions.

**Statements** (each numbered result and each displayed formula used in the paper).
- 1.1 = 4.1 + 5.1, 1.2 = 6.1 + 6.2, 1.3, 7.1: as strong as printed. 5.1 and 6.2 include subsequences. 6.2 assumes only the definition of the introduction; the equivalence with Definition 6.1 is proved.
- 2.1, 2.2, (6), (7), 3.1 (i), (ii), (v), Corollary 3.1 (all `n`, one constant for each `τ`), 3.1 (iii) with a better constant, (12), 5.1 (i), (ii) and the last part, the transition region, Prop. 6.1 (proved in the stronger form "at least `n+2` points for large `n`"), Corollaries 4.1 and 6.1 (for all `n`): as strong as printed or stronger.
- Gram matrix condition, `(17)`: equivalences as printed, with `A⁻¹`.
- (13), (15), fact (i), 3.1 (iii): corrected; the four `…_false` theorems contradict the printed statements in their natural reading.
- Not stated in the challenge file but in the project: `lim kₙ = k` (`tendsto_fockKernelN`), orthonormality of the monomials (`integral_monomialFock_mul_conj`), (20) (`tendsto_fockSq_normKernel_sub`). Fact (i) has only the sufficiency; the README and the notebook say so.
- (8), (14), (16), (19), (21)–(23) are steps of proofs, not statements.

**Notebook.** All of E-01…E-21, C-01…C-03, S-01…S-04 against the PDF: places and quotations are right, except for the details in 11, 12, 14. By numerics: E-01 (`τ = 1`: limit 0.1587, printed constant 0.1707), E-02 (`n = 1`, `τ = 2`: `1 > e^{-2}`; the corrected inequality for `τ ≤ √n`, seven values of `n`, largest quotient 0.72), E-05, E-13, E-17 (`Λₙ = {0, 1+1/n}`, closed unit disc), E-19, (v) for `n < 300`, `C₀` in (9). By hand: the others.

**README and yaml.** The 62 names of the comparator list, the yaml and the challenge file agree. Statements in the challenge file are textually the same as in `MZFock/`, the definitions of `Defs.lean` too. Files named in the README table and in the yaml are right. `FockHypersurfaces` is imported only by the three files named. Versions of Lean, Mathlib and Tau Ceti agree with the manifest. No `sorry`, `axiom` or `native_decide` in the sources (text search).

**Corrected paper.** All entries of `CHANGES.md` are correct mathematically, among them: the reduction to `πr² = n(1-ε)` in Lemma 3.1; (15) as two inequalities; `A/(4K)`; the compactness argument in Prop. 6.1; the appendix without the splitting at `1/2`; `Λₙ = ∅` for small `n` in Corollary 4.1. Every erratum of the notebook has its correction there (E-14 only in part, finding 7).

## Not checked
- The Lean proofs, the build, the axioms, the linter: I did not run Lean. That the statements are proved is taken from the project.
- The proof documents in `blueprint/` (only `README.md`, and parts of G and H, read), and the vendored library.
- The external references of the paper (Seip, Lyubarskii, Nemes–Olde Daalhuis, NIST). (10) was not tested; `C₀` in (9) was.
- That Theorem 7.1 is false for small `τ` (the notebook does not claim it).
- The red version of the corrected paper, and pp. 21–22 (references) of the clean one beyond a quick look.
- That the vendored files are identical to their sources.

## Answers (coordinator)
Applied: 1–9, 11–14 (`NOTEBOOK.md`, `README.md`, `formalization.yaml`, corrected paper). 10: `erfc_pos` and `one_sub_incGamma_le` are now in the comparator list (64 theorems). 15: the comparator runs after the quality pass, and the texts are published only after it ends without errors. The remark on Theorem 6.1 is S-05 in `NOTEBOOK.md`.

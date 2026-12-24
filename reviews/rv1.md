# Review rv1: `Defs`, `SampleSum`, `HilbertTools`, `IncompleteGamma`, `FockNorm`, `FockHilbert`, `Tail`
Read: the modules, documents A–D, Sections 1–4 and the appendix in the PDF (page images), the uses of these modules in E–K. Scripts: `scratch/rv1/` (`num.py`, `iii.py`, `fock.py`, `exp9.py`, `F.lean`, `M.lean`, `cs.py`).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `Defs` | accept, faithful | – |
| `SampleSum` | accept; proved, standard axioms only (checked on 7 of its 9 theorems) | – |
| `HilbertTools` (A) | accept (finding 6 optional) | complete |
| `IncompleteGamma` (B) | accept | complete |
| `FockNorm` (C) | accept | complete |
| `FockHilbert` (C) | accept | one small gap (finding 3), one Lean obstacle (finding 2) |
| `Tail` (D) | accept (finding 6 optional) | complete |

No blocker. No false statement and no wrong constant found. One major, in the tool that guards the freeze, not in a statement.

## Findings
1. **major (process), `scripts/check_statements.py`.** The comparison cuts every declaration at the first `:=` (or `where`), so the *body of a definition* and the *fields of a structure* are not compared. Tested in `scratch/rv1/cs.py`: with `tailConst := 0`, or `MemFock.fockSq_lt_top : True`, the tool sees no change. `GUIDE_impl.md` relies on it and forbids editing only `Defs.lean`; `kernelVec`, `ofL2`, `kernelVecN`, `polyOfVec`, `kernelVecTrunc`, `tailConst`, `gramMatrix` are elsewhere. Fix: for `def`/`abbrev`/`structure`/`instance` compare the whole text, with `sorry` in the reference as a wildcard (or finding 2, which removes these `sorry`s); and require `git diff --exit-code scaffold-reviewed -- MZFock/Defs.lean`.
2. **minor, `kernelVec`, `kernelVecTrunc`.** `sorry` is a proof field inside the body of an exposed definition. If an implementer puts the proof in a private lemma and writes its name there, Lean fails (`Unknown identifier … would need to be public`; tested in `M.lean`); `by exact lemma` works. Fix before the freeze: state two public lemmas before the definitions and use them in the bodies, so that the bodies are final:
   `theorem memℓp_kernelVec (w : ℂ) : Memℓp (fun k : ℕ ↦ conj (monomialFock k w)) 2` and `theorem memℓp_kernelVecTrunc (n : ℕ) (w : ℂ) : Memℓp (fun k : ℕ ↦ if k ≤ n then conj (monomialFock k w) else 0) 2`.
3. **minor, C 8, `integral_mul_conj_fockKernelN`.** With `d = kernelVecTrunc n w` the integral is `∑_{k≤n} c_k e_k(w)`. This is `p(w)` only if `c_k = 0` for `k > n`, and `memFock_iff_exists_ofL2` does not give that. Add to C 8: "take `c_k = p.coeff k · (k!/π^k)^{1/2}`, which is `0` for `k > n`; `p = ofL2 c` by `hasSum_ofL2`".
4. **minor, `ofL2`.** G ("`ofL2` is linear and isometric"), J 4 (linearity, injectivity) and C 11 use facts that are not stated. They are short (`inner_add_right`, `inner_smul_right`, `fockSq_ofL2`), but different agents will prove them separately. Suggested in `FockHilbert`: `ofL2_add`, `ofL2_smul`, `ofL2_injective`, and `normKernel fockKernel w = ofL2 ((√‖fockKernel w w‖ : ℂ)⁻¹ • kernelVec w)` with the analogue for `kernelVecTrunc`. The mixed product in G 7, `⟪kernelVec z, kernelVecTrunc n w⟫ = kₙ(z,w)`, needs nothing new: it is `ofL2_kernelVecTrunc n w z` by definition (checked).
5. **minor, C 1.** Say that `fockDisc x = closedBall 0 √(x/π)` for `x ≥ 0`, and that the model lemma `setLIntegral_ball_of_hasSum` is for open discs (the circle has measure zero). `fockDisc x = ∅` for `x < 0`.
6. **minor (optional), removable hypotheses.** They are true but not necessary (first two checked in `F.lean`): `hr : 0 ≤ r` in `IsSeparatedBy.encard_inter_closedBall_le` (the disc is empty for `r < 0`); `hM : 0 < M` in `le_norm_sum_sq_of_interpolation` and `hA : 0 < A` in `le_norm_sum_sq_of_card_eq_finrank` (for constants `≤ 0` the left side is `≤ 0`). The written proofs use them, so they do not trigger the "unused hypothesis" rule. Keep or remove, but decide before the freeze.
7. **minor, `README.md` table.** `FockNorm` imports `SampleSum` and `IncompleteGamma`, not `HilbertTools`; `HilbertTools` does not import `Defs`. `Defs` does not contain `tailConst` (`Tail`) and `gramMatrix` (`Interpolation`).

## Errata
| Id | Check against the PDF |
|---|---|
| E-01 | correct (p. 1414; appendix p. 1426, twice). At `τ = 2`, `n = 10⁴`: `Q = 0.0238`, printed bound `0.2386` |
| E-02 | correct. The appendix also proves (iii) only for `n ≥ n₀(τ)`: the integral over `[1/2,1]` is only said to decay. Add this to E-02 or S-02 |
| E-03 | correct, but the place is the *proof* of (iv) in the appendix (p. 1427); the statement (iv) contains no exponential |
| E-04 | correct (p. 1416) |
| E-05 | correct. The printed (13) is false, not only its proof: `f = 1`, hexagonal lattice with separation `0.2`: sum `28.9`, `c_ρ = 9.02`, `c_{ρ/2} = 32.8`. For `ρ ≥ 0.77`, `c_{ρ/2} ≤ c_ρ` and it is true |
| E-06 | correct |
| E-15 | **wrong place.** (2) is printed with squares. The square is missing in the sampling inequality for `ℱ²` after (2) (p. 1410), in Theorem 1.3 (p. 1412), twice in the proof of Theorem 4.1 (p. 1417: `A/2 ‖p‖`, `C⁻¹B ‖p‖`), and in Theorem 7.1 (p. 1425). Replace "(2) and Section 7" by this list |
| E-16 | correct for Theorem 4.1 (p. 1417). In the appendix "imply Corollary 3.1" is not wrong, only imprecise |

Missing in the notebook (all minor, no effect on the Lean statements):
- Proof of Prop. 3.1 (i), (ii), p. 1415: (10) with `a = n+1` is about `Γ(n+1, n+1+√(n+1) τ)`, not `Γ(n+1, n+√n τ)`. For (ii) monotonicity is enough; for (i) one needs a slightly smaller `τ`.
- Appendix, p. 1426: the lower bound `≳ (1/τ) e^{-τ²/2}` is false as `τ → 0` (the left side is bounded). Correct for `τ ≥ 1`, or with `1/(1+τ)`.

(9) with `C₀ = (τ²-1)/3` was checked numerically and is right.

## What was checked
- **Defs.** Every definition against its place in the paper: (1)–(5), `e_k`, `κ`, sampling, MZ families (`n ≥ n₀`, finite sets), both definitions of uniform interpolation, (17), (18), densities, weak limits (the Hausdorff distance is between bounded nonempty sets, because `r > 0` and the circle is included), Bargmann transform, `φ_z`, `g_z`, `h_k`. `c_k` computed by hand: `Bh_k = c_k 2^{-1/4} (-2π)^k z^k = e_k`. Infinite or uncountable `Λ`, empty `Λ` and `n = 0` give no junk values; kernels on the diagonal are never `0`.
- **B.** All steps by hand. Numerics: limit of `Q_n(n+√nτ)` for `τ` from `-3` to `3`; (iii) for ten `n ≤ 80`: maximal quotient of the two sides `0.873`; `one_sub_incGamma_le`: `0.465`; (v) for every seventh `n < 2000`; Stirling with equality at `n = 1`; Lemma 3.1 with constant `1` holds from moderate `n` (for `ε = 0.5`, `τ = 2` it fails at `n = 100` and holds at `n = 400`, so `n₀` depends on `τ`). The counterexample to (iii) was derived in Lean from `incGamma_eq`. Hypotheses `0 ≤ x`, `x ≤ n`, `n ≥ 1` are needed.
- **C.** Orientation of the inner products (`inner` is conjugate linear in the first variable) is right in all statements. Random polynomials: energy inequality, Lemma 2.2, Lipschitz constant `√π` (maximal quotient `0.93`).
- **D.** (12) and the constant `16e^{πρ²}/(πρ⁴)` by hand and numerically. `encard_inter_closedBall_le` is true also for `B ≤ 0` and `r < 0`; the partition also for `N = 0`; (13) also for `K = 0` and negative `R`. `exists_subset_separated_cover` gives strict `< δ`, which is what the induction needs.
- **Library names** in A–D exist (Mathlib, AnalysisToolkit, MR4289270).

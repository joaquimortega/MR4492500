# Referee rv2: `SamplingToMZ`, `Distribution`, `WeakLimits`, `MZToSampling`, `Interpolation`, `InterpolationLimits`
Checked: every statement by hand with the edge cases (`n=0`, `B≤0`, `ε≥1`, `ρ<0`, `r≤0`, empty and infinite sets, `F=∞`, `K=0`); every written proof line by line; pp. 1416–1424 of the PDF as images. Numerics: `scratch/rv2/num.py`. Lean: `scratch/rv2/F.lean` (elaborates; `sorry` only where said below).

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `SamplingToMZ` | correct, faithful | complete |
| `Distribution` | correct, faithful | complete (one confused line, 6) |
| `WeakLimits` | correct, faithful | correct, but five proofs are only "copy from the sibling" (4) |
| `MZToSampling` | correct, faithful | complete; one estimate has no statement (3) |
| `Interpolation` | correct, faithful | complete; public statements missing (1, 2) |
| `InterpolationLimits` | correct, faithful | complete; uses 2 |

**No blocker.** No false statement and no wrong constant found. The two majors are missing interface statements; add them before the freeze. All existing statements can be frozen as they are.

## Findings
**1. MAJOR. `Interpolation`: the interpolation constant has no statement.** `H_noriesz.md` starts with "separation `δ` and interpolation constant `M` (module G)" and uses `M` in steps 2 and 4, but module G only states `∃ δ` and the Riesz inequalities. The constant exists only for abstract Hilbert spaces (`exists_interpolation_constant`), and G 2 needs the same transfer. Add to `Interpolation` (statement elaborated in `F.lean`):
```lean
/-- Interpolation in the Fock space with a bound for the norm. -/
theorem IsInterpolatingFock.exists_constant {Λ : Set ℂ} (h : IsInterpolatingFock Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℂ → ℂ, ∑' w : Λ, ‖a w‖ₑ ^ 2 < ∞ → ∃ f : ℂ → ℂ, MemFock f ∧
      (∀ w ∈ Λ, f w * Real.exp (-(Real.pi * ‖w‖ ^ 2 / 2)) = a w) ∧
        fockSq f ≤ ENNReal.ofReal M * ∑' w : Λ, ‖a w‖ₑ ^ 2
```
Proof: A 1 with `v_w=u_w` and the dictionary. G 2 should quote it.

**2. MAJOR. The "Dictionary" of G is not stated in Lean.** `‖∑a_wκ_w‖²=‖∑a_wu_w‖²` is used in `Interpolation` (items 1, 3–8) and again in `InterpolationLimits` ((20) and 6.2). As private lemmas, different agents will write it twice. Add to `FockHilbert` (both proved in `F.lean`, 4 lines each, from `fockSq_ofL2`, `inner_kernelVec`, `ofL2_kernelVecTrunc`):
```lean
theorem fockSq_sum_normKernel (s : Finset ℂ) (a : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel fockKernel w z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • ((√‖fockKernel w w‖)⁻¹ : ℂ) • kernelVec w‖ ^ 2)
theorem fockSq_sum_normKernel_trunc (n : ℕ) (s : Finset ℂ) (a v : ℂ → ℂ) :
    fockSq (fun z ↦ ∑ w ∈ s, a w * normKernel (fockKernelN n) (v w) z) =
      ENNReal.ofReal (‖∑ w ∈ s, a w • ((√‖fockKernelN n (v w) (v w)‖)⁻¹ : ℂ) •
        kernelVecTrunc n (v w)‖ ^ 2)
```
The points `v w` are for Theorem 6.2 (`v b = u_b(j)`); in `F.lean` the second one is named `fockSq_sum_normKernel_sub`.

**3. minor. Small facts used in several modules, not stated.** Suggested additions:
- `IncompleteGamma`: `norm_fockKernelN_self : ‖fockKernelN n z z‖ = Real.exp (π * ‖z‖ ^ 2) * (incGamma n (π * ‖z‖ ^ 2) / n.factorial)` (E, F, G; proved in `F.lean`).
- `FockNorm`: `fockDisc_eq_closedBall : 0 ≤ x → fockDisc x = closedBall 0 √(x / π)` (finiteness, D 8, (13) against Lemma 2.2; E, F, G, I; proved in `F.lean`).
- `IncompleteGamma`: `pow_mul_incGamma_le : N ≤ n → 0 ≤ x → x ^ (n - N) * incGamma N x ≤ incGamma n x`, the estimate of `C_n` in F, Step 2 (`sorry` in `F.lean`).
- `FockNorm`: `MemFock.sub`, for `f - p` in F, Step 3 (`sorry` in `F.lean`).
- `WeakLimits`: `z ↦ ‖f z‖ₑ ^ 2 / ‖fockKernel z z‖ₑ` is continuous for `f` continuous. Used in `tendsto_sampleSum` and in 5.1, Step 2; the sibling has it public.

**4. minor. `F_weak.md`, `WeakLimits`.** `weaklyConverges_iff`, `encard_inter_ball_le`, `le_liminf`, `limsup_le`, `tendsto_sampleSum` have no text. I read the sibling proofs: they transfer. Write the changes and cite `MR4289270/blueprint/G_bergman_main.md`, "Weak limits", 1, 3–7:
- `weaklyConverges_iff` (⇒): `B=B̄(0,r')`, `r'=max(r,0)+1`, `ε'=min(ε,1)`. (⇐): `B̄(c,s) ⊆ B̄(0,|c|+s)` replaces the compactness argument.
- `limsup_le`: `S ⊆ B̄(0,r)` (bounded), `T=L∩B̄(0,r+1)`, `ε=min(δ,1)`.
- `tendsto_sampleSum`: `B(b,δ/2)` has at most one point of each `Λ_n`; by `encard_inter_ball_le` the same for `L`, so `L` is locally finite (copy `finite_inter_closedBall_of_encard_le`). This also covers `r=0`.
- `exists_subseq_weaklyConverges` is not in the sibling; its text in F is complete.

**5. minor, optional. Hypotheses that can be removed.** All are harmless.
- `upperRiesz_iff_upperMZ`, `hB`: for `B<0` both sides are the ones for `B=0` (proved in `F.lean`).
- `lowerRiesz_iff_interpolation`, `hΛ`: (⇒) finiteness is `encard_le_of_lowerRiesz`; (⇐) uses only data with support in a finite `s`.
- `lowerRiesz_iff_posSemidef`, `hA`: `G ≥ 0`, so for `A<0` both sides are true.
- `theorem4_1_bounds`, `hB`: follows from `hA` and `hΛ` with `f=1`.

`0 ≤ ε` in (14) is needed (`n=1`, `ε=-1` fails).

**6. minor. `E_sampling.md`, (14).** Delete "`(1-ε)^n x^k/k! ≤ (1-ε)^k x^k/k!`… precisely". The argument is: `x^k=(1-ε)^ky^k ≤ y^k`, so `K_n(z) ≤ ∑y^k/k! ≤ (n+1)y^n/n!`.

**7. minor. `E_sampling.md`, 5.1 (ii).** The test function gives `k_n(λ,z)`, Lemma 3.1 has `πzλ̄`: say `|k_n(λ,z)|=|k_n(z,λ)|` (`inner_kernelVecN`, `inner_conj_symm`). For `ρ<0` the disc is empty.

## Checks of the constants
- 4.1: `π(ρ_n-ρ)² ≥ n+√n(τ-3√πρ)` for `√n ≥ τ`: no failure for `ρ ∈ {0.01,0.3,1,3}`, `n<20000`. `ρ=δ/2` agrees with `tailConst (δ/2)` and `{R-δ/2<|z|}`.
- (14): no failure on the grid. 5.1 (ii): the quotient of the `Q_n` is `≥0.99` in the samples; `1/4` is safe.
- Transition, `C=2e`: `r(x₀)·2e√n·e^{τ²/2}` tends to a value `>1`; it is `0.67` for `τ=3`, `n=100`, so `n₀` must depend on `τ`, as stated.
- 5.1: `(1-ε)²=9/16`, factor `16/(9e)<1`; `C_n → 0` numerically for `N₀=0,3,8`. `A₁=8C/A`; final lower constant `A/(16C)`.
- 6.1: `2n(1-Q_n) ≤ ne^{-τ_n²/2} ≤ e^{-τ²/2}` holds for `n ≤ 10⁴`; `(√B+√A/2)²=B+A/4+√(AB)`.

## Errata E-05 to E-12 against the PDF
All are correct, with these additions:
- **E-05**: (13) itself is false, not only its proof. `f=1`, `K=1`, `R=0`, hexagonal lattice without `0`: for `ρ=0.3` the left side is `11.8` and `c_ρ=4.69`. With `c_{ρ/2}=15.2` it holds. (If "separation `ρ`" meant disjoint discs of radius `ρ`, (13) would be right.)
- **E-09**: the last constant `A/(2K)` becomes `A/(4K)`.

## Errata missing in the notebook
- **Theorem 6.2, proof (p. 1424)**: in the formula for `Re⟨κ_{λ_j},κ_{n,λ_j^{(n)}}⟩` the factor `e^{iπ Im(λμ̄)}` is missing (`|e^{πλμ̄}|` is written for `e^{πλμ̄}`), and `Γ(n+1,πλμ̄)` is complex, so `Re` and the absolute value in the next estimate are missing. For `λ=1+0.3i`, `μ=0.6-0.5i`, `n=80`: true value `-0.153`, printed `0.285`. The factor tends to `1`, so (20) holds; G has the right argument.
- **Theorem 6.2, proof (p. 1424)**: `‖∑a_λκ_λ‖_{ℱ²} ≥ A‖a‖²`: the square of the norm is missing.
- **Theorem 5.1, proof (i) (p. 1420)**: `#(Λ_n∩B̄(w,ρ)) ≤ C` does not give `#(Λ∩B̄(w,ρ)) ≤ C`: `Λ_n={0,1+1/n}`, `Λ={0,1}`, `B̄(0,1)`. True for open discs (`encard_inter_ball_le`), which is enough. F says it; the notebook does not.
- **Lemma 5.1 (i)**: needs `ε<1` (Lean: `hε1`).
- **E-15**: add p. 1417, `(A/2)‖p‖` and `C^{-1}B‖p‖` without squares.
- **p. 1417, remark after Theorem 4.1**: the proof gives `A/2`, not "the lower bound `A`". C-03 should say that it corrects this remark.
- **p. 1419** (trivial): `k_n(z,w)=e^{πz̄w}…` is the conjugate; `μ(λ)` and `m(λ)` in (15) are the same.

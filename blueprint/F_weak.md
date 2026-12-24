# F. `WeakLimits`, `MZToSampling` (Section 5)
Model for `WeakLimits`: `MR4289270/MZPolynomials/WeakLimits.lean`; the proofs are the same with `ℂ` in place of the unit disc (copy with a provenance line); text in `MR4289270/blueprint/G_bergman_main.md`, "Weak limits", 1, 3–7. The changes for `ℂ`:
- `weaklyConverges_iff` (⇒): `B=B̄(0,r')`, `r'=max(r,0)+1`, `ε'=min(ε,1)`. (⇐): `B̄(c,s) ⊆ B̄(0,|c|+s)` in place of the compactness argument.
- `limsup_le`: `S ⊆ B̄(0,r)` (bounded), `T=L∩B̄(0,r+1)`, `ε=min(δ,1)`.
- `tendsto_sampleSum`: `B(b,δ/2)` has at most one point of each `Λ_n`; by `encard_inter_ball_le` the same for `L`, so `L` is locally finite (copy `finite_inter_closedBall_of_encard_le`).
**`exists_subseq_weaklyConverges`.** `(U_i)_{i∈ℕ}` a countable basis of `ℂ`. `x_n ∈ {0,1}^ℕ`, `x_n(i)=1` iff `Λ_n∩U_i≠∅`. The space is compact and metrizable: a subsequence `x_{φ(j)}` converges, so for every `i` either `Λ_{φ(j)}∩U_i≠∅` for all large `j` or `=∅` for all large `j`. `L={x : ∀ i, x∈U_i → ∀ᶠ j, Λ_{φ(j)}∩U_i≠∅}`. Check `weaklyConverges_iff`. Points of `L∩B̄(0,r)`: cover by finitely many `U_i` of diameter `<ε`; those that meet `L` meet `Λ_{φ(j)}` for large `j`. Points of `Λ_{φ(j)}`: if for infinitely many `j` there is `a_j∈Λ_{φ(j)}∩B̄(0,r)` at distance `≥ε` from `L`, a cluster point `x` of `a_j` is in `L` (each `U_i∋x` is met for infinitely many `j`, so for all large `j`): contradiction.
**Counterexamples.** Boundary: `Λ_n={1+1/(n+1)}`, `L={1}`, `B=B̄(0,1)`: the sums are `0`, the limit is `m(1)e^{-π}>0`. Multiplicity: `Λ_n={0}` for `n` even, `{0,1/(n+1)}` for `n` odd, `L={0}`, `B=B̄(0,2)`: sums `1` and `1+e^{-π/(n+1)²} → 2`.

## Theorem 5.1
Constants `A`, `B`, `n₀`; `n=φ(j)`; `ε=1/4`, so `(1-ε)²=9/16>1/e`.
**Step 1.** 5.1 union with `δ=1`: `N` pieces for `Λ_n∩B_{σ_n}`, `πσ_n²=3n/4`; (ii) with `ρ=1`: `#(Λ_n∩B̄(z,1)) ≤ C` for `z∈B_{σ_n}` (`C ≥ 1` natural). Every `z∈ℂ` is in `B_{σ_n}` for large `j`; so `#(L∩B(z,1)) ≤ C` for all `z` (`encard_inter_ball_le`; the bound for closed discs does not pass to the limit). Module D, 6: `L` is relatively separated, and this gives the upper inequality, constant `B_L`.
**Step 2.** `p` a polynomial, `N₀` its degree. `R ≥ 1` with `2c_{1/2}N∫_{|z|>R-1/2}|p|²E ≤ (A/2)‖p‖²`: Lemma 2.2 and `Q_{N₀}(x) → 0`, `x → ∞`. For `j` large (`n ≥ max(n₀,N₀)`, `πR²<3n/4`), `A‖p‖² ≤ A_n+B_n+C_n`, the sums of `|p|²/K_n` over `|λ|≤R`; `|λ|>R`, `π|λ|²≤3n/4`; `π|λ|²>3n/4`.
For `π|λ|² ≤ n`, `K_n ≥ K/2` (3.1 (v)). `A_n ≤ 2∑_{Λ_n∩B̄(0,R)}|p|²/K`, and `limsup_le` with `S=B̄(0,R)`, `K=C`: `limsup A_n ≤ 2C∑_{L∩B̄(0,R)}|p|²/K`.
`B_n ≤ 2∑|p|²/K ≤ 2c_{1/2}N∫_{|z|>R-1/2}|p|²E ≤ (A/2)‖p‖²`, (13).
`C_n`: `|p(λ)|² ≤ ‖p‖²K_{N₀}(λ)`. For `x=π|λ|² ≥ 3n/4`, `Γ(n+1,x) ≥ x^{n-N₀}Γ(N₀+1,x)` (`pow_mul_incGamma_le`), so `K_{N₀}/K_n ≤ x^{N₀-n}n!/N₀! ≤ (3n/4)^{N₀-n}n!/N₀!`. With Lemma 5.1 (i), `C_n ≤ ‖p‖²B(n+1)(4/3)^n(3n/4)^{N₀-n}n!/N₀!`; by `n! ≤ e√n(n/e)^n` this is at most a constant times `(n+1)√n n^{N₀}(16/(9e))^n → 0`.
So `(A/2)‖p‖² ≤ 2C∑_L|p|²/K`. (The paper loses a factor: from (16) one gets `A/4`, not `A/2`.)
**Step 3, density.** `A₁=8C/A`: `2‖p‖² ≤ A₁∑_L|p|²/K`. For `f∈ℱ²`, `η>0`, `‖f-p‖²<η`: `‖f‖² ≤ 2‖p‖²+2η ≤ A₁∑_L|p|²/K+2η ≤ 2A₁∑_L|f|²/K+2A₁B_Lη+2η`; `η → 0`. **1.1 (ii)**: `φ=id`.

## Implementation notes
- The terms `C_n` are bounded with `√n ≤ n` in Stirling's estimate, which gives `n^{N₀+2}(16/(9e))^n`.
- The multiplicity counterexample uses the private lemma `not_tendsto_sampleSum_alternating`.
- `WeakLimits` imports only `Defs`.

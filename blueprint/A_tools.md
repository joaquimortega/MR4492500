# A. `SampleSum`, `HilbertTools`
`SampleSum` is copied from MR4289270 (`MZPolynomials/SampleSum.lean`), already proved.

`H` Hilbert space (linear in the second variable), `v : ι → H`.
1. **`exists_interpolation_constant`** (open mapping). `E = lp (fun _ : ι ↦ ℂ) 2`. `G = {(x,a) ∈ H×E : ∀ i, ⟪v i,x⟫ = a i}` is a closed subspace of a complete space. The projection `G → E` is continuous and, by hypothesis, onto. `ContinuousLinearMap.exists_preimage_norm_le`: `C>0` such that every `a` has a preimage `(x,a)` with `‖(x,a)‖ ≤ C‖a‖`; `M=C²`, `‖x‖ ≤ ‖(x,a)‖`, `‖a‖² = ∑|a_i|²`.
2. **`le_norm_sum_sq_of_interpolation`.** `S=∑_s|a_i|²`, `y=∑_s a_i v_i`. `⟪y,x⟫=∑ conj(a_i)⟪v_i,x⟫=S`. So `S² ≤ ‖y‖²‖x‖² ≤ ‖y‖² M S`; if `S>0` then `M>0`; divide by `MS`. If `S=0` the claim is trivial.
3. **`exists_interpolation_of_le_norm_sum_sq`.** `T : (ι →₀ ℂ) → H`, `c ↦ ∑c_i v_i`, is injective by the hypothesis. `ℓ(c)=∑ conj(a_i)c_i`, `|ℓ(c)| ≤ ‖a‖ (∑|c_i|²)^{1/2} ≤ ‖a‖A^{-1/2}‖Tc‖`. So `ℓ∘T^{-1}` is a bounded functional on `range T`, norm `≤ A^{-1/2}‖a‖`. Extend it to `H` with the same norm (`exists_extension_norm_eq`) and represent it (`InnerProductSpace.toDual`): `x` with `⟪x,v_i⟫=conj(a_i)`, `‖x‖² ≤ A^{-1}∑|a_i|²`.
4. **`norm_sum_sq_le_iff_sum_inner_sq_le`.** (⇒) `a_i=⟪v_i,x⟫`, `S=∑|a_i|²=⟪∑a_iv_i,x⟫ ≤ (BS)^{1/2}‖x‖`. (⇐) `y=∑a_iv_i`; `‖y‖²=∑conj(a_i)⟪v_i,y⟫ ≤ (∑|a_i|²)^{1/2}B^{1/2}‖y‖`.
5. **`le_norm_sum_sq_of_card_eq_finrank`.** `x ↦ (⟪v_i,x⟫)_{i∈s}`, `H → ℂ^s`, is linear and injective (`A>0`), and the dimensions are equal, so it is onto. For `a` take `x` with `⟪v_i,x⟫=a_i`; `‖x‖² ≤ A^{-1}∑|a_i|²`. Use 2 with `M=A^{-1}`. If `A≤0` the left side is `≤0`.
6. **`norm_sum_smul_sq_le`.** Triangle inequality and Cauchy–Schwarz. (This is `‖E‖_op ≤ tr E` for the Gram matrix `E`.)

## Implementation notes
The proofs follow the document. `SampleSum` has its provenance line in the module docstring.
`FockHilbert` uses nothing of `HilbertTools`; it still imports it publicly, and the files on
interpolation receive it through this import.

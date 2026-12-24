# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `MZFockSolution` exactly as in `MZFockChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and
`Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../MZFockChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from the project) and the 64 statements with `sorry`. Generated. |
| `../MZFockSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build MZFockChallenge MZFockSolution
scripts/check_constants.sh
scripts/run_comparator.sh
```

The third command is a quick comparison of the constants of the two files. The last one runs all the theorems together (about 4.5 minutes; memory cap 12 GB). `scripts/KernelProfile.lean` finds the proofs that are expensive for the kernel.
`lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has symbolic links to directories outside the project.

**What is not in the list.** The lemmas of the proofs: tools of Hilbert spaces, elementary properties of the incomplete gamma function, the model of the Fock space in `ℓ²`, density of the polynomials, partitions in separated sets. They are checked by Lean with the rest of the project. The vendored library `FockHypersurfaces/` enters through the proofs only.

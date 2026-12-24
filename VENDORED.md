# Vendored code
`FockHypersurfaces/` is copied without changes from the formalization of J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling hypersurfaces for the Bargmann–Fock space in higher dimensions* (MR2217685, https://github.com/joaquimortega/MR2217685), commit `5ccc6b4203f1296e0ede91c14129fe2a9efa63b1` (Apache 2.0, same author). Only the files needed for `FockHypersurfaces.Interpolation` and `FockHypersurfaces.Sampling` are here.

`FockHypersurfaces/Planar.lean` is copied without changes from MR3459956 (https://github.com/joaquimortega/MR3459956), commit `be84108a39d3433400d7f0b55a5b9a747b48a8d0`, file `FeketeManifolds/Fock/Planar.lean`; it contains declarations of `FockHypersurfaces/Lines.lean` and `FockHypersurfaces/Sequences/Slices.lean` of MR2217685.

They are used only in `MZFock/Lattice.lean`, `MZFock/DensityTransfer.lean` and `MZFock/Density.lean`. `MZFock/Lattice.lean` (except the namespace, the import and the `open` commands) and two lemmas of `MZFock/DensityTransfer.lean` are also copied from MR2217685; the files say from where.

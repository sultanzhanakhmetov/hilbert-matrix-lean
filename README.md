# Generalized Hilbert matrices in Lean 4

Formal proofs accompanying two papers by Sultan Zhanakhmetov.

| Paper | Lean entry point | Correspondence |
|---|---|---|
| [Oscillatory asymptotics for generalized Hilbert determinants beyond the spectral threshold](https://hexagonmath.org/2612.09139) | [Verified16](proofs/Verified16.lean) | [Hilbert determinants](docs/HilbertDeterminants.md) |
| [Spectral quantization and the critical transition for generalized Hilbert matrices](https://hexagonmath.org/2612.09662) | [Verified18](proofs/Verified18.lean) | [Spectral quantization](docs/SpectralQuantization.md) |

The source snapshot corresponds to the proposed second revisions. The tables give declaration locations for the mathematical arguments. Their CSV companions use the line numbers of the accompanying LaTeX sources.

## Results and scope

The first paper treats the determinant of I − (β/π)H with H indexed from zero and entries 1/(j+k+α). See [the determinant theorem](proofs/HilbertTheorem11.lean) and its [statement](proofs/HilbertStatement.lean). The parity application assumes the finite probability identities. The continuous gap calculation starts from an external integral formula.

The second paper gives a uniform implicit quantization rule for ordered eigenvalues. See [uniform quantization](proofs/UniformAudit.lean), [the regularized strip](proofs/FullStrip.lean) and [phase intervals](proofs/PaperEndpoints.lean). The moving-index limit is in Verified18. External probabilistic interpretations, numerical experiments and literature comparisons are outside the formal claims.

## Reproduction

Install elan, Git and Python 3.11 or later. In a clean checkout run the two projects separately.

```sh
(cd proofs && python3 -u verify_all.py -j 3)
(cd algebra && python3 -u verify_all.py -j 1)
```

The main Lean 4.24.0 project contains 931 modules. Verified18 imports Verified16 and shares its 687 modules. The [algebraic nonvanishing theorem](algebra/HilbertAlgebraicNonzeroNew.lean) uses Lean 4.37.0-rc1 for the transcendence of π. Each project pins mathlib independently. The script fetches dependencies, builds from source in topological order and checks the axiom reports. Only propext, Classical.choice and Quot.sound are accepted. Use a fresh checkout for another run.

The [workflow](.github/workflows/lean.yml) checks both projects on pushes and pull requests. Logs are attached to each run. The formalization was developed with AI assistance as disclosed in the papers.

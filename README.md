# Harper's scaled band-length density and Thouless's bandwidth limit: Lean formalisation

This repository is a Lean 4 formalisation, built on Mathlib, of the preprint
[*Harper's scaled band-length density and Thouless's bandwidth limit*](preprint.pdf)
(29 November 2026). Every numbered result of the preprint, with the assertions
of its examples and remarks, is stated in Lean and proved by the preprint's own
argument. The two questions of its Section 10 are open and are not formalised.

The whole library builds with no `sorry`, and no declaration in it depends on an
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## What is in this repository

| File or folder | Contents |
|---|---|
| [`preprint.pdf`](preprint.pdf) | The preprint. |
| [`HarperSquare/`](HarperSquare) | The Lean library. Its [README](HarperSquare/README.md) says what each file and folder contains. |
| [`HarperSquare.lean`](HarperSquare.lean) | Imports the whole library. |
| [`MAP.md`](MAP.md) | For each numbered item of the preprint, the Lean declarations that state and prove it. |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build settings: the Lean version and the pinned Mathlib. |
| [`LICENSE`](LICENSE) | Apache License 2.0. |

## Main results

In [`HarperSquare/BandLaw.lean`](HarperSquare/BandLaw.lean):

- `HarperSquare.density_theorem`: Theorems 1.1 and 1.3, the convergence of the
  scaled band-length density to Krasovsky's elliptic profile and the
  finite-period comparisons with their parity sign, together with the central
  coefficients of Corollary 3.5;
- `HarperSquare.bandwidth_theorem`: Corollary 1.2, Thouless's bandwidth limit
  q·|σ(H)| → 32G/π uniformly in the numerator, with the strict parity sign of
  Theorem 1.3; `HarperSquare.bandwidth_uniform_reduced` states the limit with the
  reduced numerator and denominator written out.

The file prints the axioms of the two theorems (`#print axioms`).

[`MAP.md`](MAP.md) lists, for each numbered item of the preprint and each of its
clauses, the Lean declarations that state it and where they are.

## Building

The toolchain is Lean `v4.35.0-rc3` ([`lean-toolchain`](lean-toolchain)), and
Mathlib is pinned at commit `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`
([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)).
With [elan](https://github.com/leanprover/elan) installed, from the repository
root:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
```

`lake build` compiles every module of the library: `HarperSquare.lean` imports
them all. Each Lean process that imports Mathlib needs several gigabytes of
memory.

On Windows, clone to a short path or run `git config --global core.longpaths true`
first: some Mathlib paths exceed the 260-character limit, and the Mathlib checkout
then fails with a bare `git exited with code 128`.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE). The proofs follow the arguments of
the preprint, which credits the published results they use.

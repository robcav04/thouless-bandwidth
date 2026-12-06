# Lean formalisation

A Lean 4 formalisation, built on Mathlib, of every numbered result of the preprint
[*Harper's scaled band-length density and Thouless's bandwidth limit*](../manuscript.pdf),
proved by the preprint's own arguments. The two open questions of its Section 10
are not formalised. The whole library builds with no `sorry`, and no declaration in
it depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

| File or folder | Contents |
|---|---|
| [`HarperSquare/`](HarperSquare) | The library. Its [README](HarperSquare/README.md) says what each file and folder contains. |
| [`HarperSquare.lean`](HarperSquare.lean) | Imports the whole library. |
| [`MAP.md`](MAP.md) | For each numbered item of the preprint, the Lean declarations that state and prove it. |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build settings: the Lean version and the pinned Mathlib. |

The main results are `HarperSquare.density_theorem` and
`HarperSquare.bandwidth_theorem` in [`HarperSquare/BandLaw.lean`](HarperSquare/BandLaw.lean),
which also prints their axioms.

## Building

The toolchain is Lean `v4.35.0-rc3`, and Mathlib is pinned at commit
`5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
```

`lake build` compiles every module of the library. Each Lean process that imports
Mathlib needs several gigabytes of memory. On Windows, clone to a short path or run
`git config --global core.longpaths true` first: some Mathlib paths exceed the
260-character limit, and the Mathlib checkout then fails with a bare
`git exited with code 128`.

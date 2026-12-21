# Perfect four-player XOR games with exponentially small classical bias

Contributed by Fouad Belhia

[Paper](article/FourPlayers.pdf) · [LaTeX](article/FourPlayers.tex) · [Proof map](PROOF-MAP.md) · [AI disclosure](AI.md) · [Attribution](NOTICE)

Four players suffice for a sequence of finite XOR games with perfect finite-dimensional quantum strategies and classical bias tending to zero. The bias decays exponentially in the bit length of each question. Every pair of questions is uniform and independent and determines the full tuple. With three players, entangled bias one forces classical bias at least 1/2.

Barez previously constructed six-player games. The new construction uses four different cyclic orders. The three-player estimate combines earlier results of Bene Watts and Helton and of Bannink et al. See Sections 1, 6 and 8 for the comparison and scope.

This work was produced primarily with OpenAI Codex (GPT-6.3 Astra). Codex found the construction and developed the proofs, manuscript and formalization. Fouad Belhia directed the investigation and requested the checks. See [AI.md](AI.md) for the division of work.

## Reproduce the proof

Start in the repository root on Linux with Git, [elan](https://lean-lang.org/install/), the official Lean 4.35.0 toolchain and Python 3.11 or later. Lake reads `lean-toolchain` and `lake-manifest.json`. Keep the pinned revisions. First use needs network access to the dependencies and Mathlib cache.

```sh
lean --version
lake exe cache get $(cat tools/mathlib-targets.txt)
lake build
lake env lean Checks.lean
python3 -B tools/test_certificate.py
```

The cache command fetches the Mathlib imports and their dependencies. A full `lake exe cache get` works too. The default target is `Four`. PFR and AddCombi are source subsets with explicit submodule globs in `lakefile.toml`. Lake may warn about legacy imports during the transition to Lean modules.

Start with [the threshold](Four/XORThreshold.lean) and [the game model](Four/XORGame.lean). For every positive `k`, `Four.XOR.threshold` proves `Solvable k ↔ 4 ≤ k`. The definition quantifies over sequences of finite games. `Four.theorem_one` gives the construction and `Four.corollary_two` gives the communication bounds.

[Checks.lean](Checks.lean) prints axiom dependencies for 177 declarations and exposes definitions for inspection. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The Python test independently recomputes the small certificates from [audit/dual](audit/dual), including the contradiction modulo 1024 and its identity-matrix control. It needs only the Python standard library.

## Optional independent checks

After fetching dependencies, run the following for a clean direct Lean build with transitive proof replay. Use a fresh log directory each time.

```sh
python3 -B tools/build.py --jobs 3 --replay --log runs/independent
```

This rebuilds the project, PFR and AddCombi in a temporary directory. It verifies source hashes for both vendored libraries, checks the external Git revisions, audits the axiom lists and records the dependency graph. Replay requires `leanexport`, `leanchecker`, `con-ron` and `nanoda_bin` from the Linux toolchain on the toolchain path or PATH. The checkers read the same export. See `runs/independent/success.json` and `runs/independent/replay.log`. Omit `--replay` to skip export and replay. Use fewer jobs if memory is limited. Keep generated logs local as they can contain machine paths.

To replay the ordinary Lake build directly instead, run

```sh
lake env python3 -B tools/replay.py public --mod Four \
  --thm $(awk '$1=="#print" && $2=="axioms" {print $3}' Checks.lean) \
  --jobs 3 --log runs/lake
```

All 177 selected theorem declarations and their transitive proof dependencies have been successfully verified using the Lean kernel, Con-Ron in verified mode, and Nanoda.

## Rebuild the paper

Run `python3 tools/paper.py` with pdfLaTeX and TeX Live including Latin Modern, AMS, mathtools, enumitem, booktabs, geometry, microtype, xcolor, fancyhdr and hyperref. The script runs three passes in a temporary directory with shell escape disabled. The bibliography is included. PDF bytes may vary with the TeX distribution. To verify an untouched release before rebuilding, run `sha256sum --quiet -c SHA256SUMS`.

## Licenses

Original code and scripts are distributed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for third-party credits and revisions. The article, its TeX source and PDF are offered under [CC BY 4.0](article/LICENSE.txt) to the extent of the rights held. Attribute the title and contributor, preserve the AI disclosure when quoting the attribution, link the license and indicate changes. Third-party terms remain in force.

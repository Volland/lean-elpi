---
title: Credits and versions
---
# Credits and versions

## ELPI and its authors

LeanElpi is a Lean 4 port of the ELPI dialect of λProlog, inspired by [ELPI](https://github.com/LPCIC/elpi), the Embeddable λProlog Interpreter written in OCaml by **Claudio Sacerdoti Coen** (University of Bologna) and **Enrico Tassi** (Inria). The ELPI authors thank Cvetan Dunchev, Ferruccio Guidi, Marco Maggesi and Davide Fissore for their contributions, and ELPI includes data structures by Jean-Christophe Filliâtre. ELPI is the language behind [Rocq-Elpi](https://github.com/LPCIC/coq-elpi), formerly Coq-Elpi, and its design shaped everything here.

To cite ELPI, use its system description: C. Dunchev, F. Guidi, C. Sacerdoti Coen and E. Tassi, *ELPI: fast, Embeddable, λProlog Interpreter*, LPAR-20, 2015 ([HAL](https://hal.inria.fr/hal-01176856/)).

## What LeanElpi owes to ELPI

LeanElpi was first described as a clean-room implementation. That was not accurate, and we no longer use the term. LeanElpi is a native Lean program, but it learned from ELPI at every level:

- **The language.** Its syntax, type checker, modes, spilling, namespaces, constraints and CHR follow ELPI 1.18, and the answers of the real ELPI 1.18.2 decide what every program means.
- **The runtime.** Compiled clauses, candidate lists prepared at load time and hypotheses indexed like clauses follow ELPI's runtime, as [what we took from ELPI's runtime](/blog/what-we-took-from-elpi/) explains.
- **The tests.** The upstream suite runs ELPI's own test programs and performance programs, copied under `tests/upstream/sources/` with ELPI's LGPL-2.1 license.
- **The new features.** Spilling in clause heads, `:autospill`, the float functions and `reset_new_int` come from ELPI 3.9 and 4.0. See [catching up with ELPI 4](/blog/catching-up-with-elpi-4/).

λProlog itself is due to Dale Miller and Gopalan Nadathur, and [Teyjus](https://github.com/teyjus/teyjus) is the other implementation we compare with.

## Licenses

LeanElpi is released under Apache-2.0. Upstream ELPI is LGPL-2.1. The copies of upstream test programs keep upstream's license (`tests/upstream/LICENSE-ELPI`).

## Versions

Every number and compatibility claim on this site refers to these versions, unless a post names others.

| What | Version |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.35.0`, Lake 5.0.0 |
| LeanElpi | 0.4.4, and `main` after it for the posts of December 2026 |
| Dialect and oracle | ELPI 1.18.2 from opam, built with OCaml 4.14.2 (`scripts/install-oracle.sh`) |
| Upstream ELPI reviewed | v4.1.1 (December 2026) |
| Teyjus (October 2026 benchmark) | 2.1.1 |
| Benchmark machine | Apple M2 Max, 64 GB, macOS; Python 3.12 |

Each benchmark result in `tests/bench/results/` records the LeanElpi version, commit, Lean toolchain, OCaml and ELPI versions it was measured with.

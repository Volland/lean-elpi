---
title: Catching up with ELPI 4
date: 2026-12-12
author: Volodymyr Pavlyshyn
summary: Upstream ELPI reached v4.1.1. We read what changed since 3.9, took the additions that keep every ELPI 1.18 program, closed two 1.18 gaps, credited ELPI's authors properly, pinned every version, and measured again. LeanElpi passes 53 of 114 upstream tests and is 2.3 times slower than ELPI by geometric mean.
---
# Catching up with ELPI 4

LeanElpi speaks the ELPI 1.18 dialect, and the real ELPI 1.18.2 decides what every program means. Upstream has moved on: v4.0.0 and v4.1.1 came out in October and November 2026. This post reviews what is new there, what LeanElpi took and what it left, and what the test suites and the benchmark say afterwards.

## What is new upstream

Most of ELPI 4 is tooling:

- **A language server**, `elpi-lsp`, with hover, jump to definition and highlighting. It also runs in the browser, compiled to WebAssembly and JavaScript.
- **Error-tolerant parsing**: the parser and compiler report many errors at once (`-max-errors N`), and the comment before a declaration becomes its documentation.
- **Packages**: a project file `elpi.toml`, `accumulate "+pkg/path"`, OCaml plugins loaded through findlib, and `elpi -check-package`.
- **`std.fmt`**, a pretty-printing library of boxes and breaks.

The language changed less. In 4.1, namespace blocks see each other's declarations, a constructor with an existential type variable is rejected, and comparing non-numbers with `<` is a type error. In 3.9, rules gained `:autospill`, spilling in clause heads, the head shorthand `f A B -> C D`, and float functions. The big change remains 3.0's functional predicates (`func`) and the determinacy checker.

## What we took

One rule decided it: take a feature only if every program that ELPI 1.18 accepts without a warning keeps its meaning. 1.18 rejects these programs outright, or treats the new names as undeclared constants, so nothing changes for them:

| Feature | From | Example |
|---|---|---|
| Spilling in a clause head | 3.9.0 | `two {succ 1}.` means `two N :- succ 1 N.` |
| `:autospill` | 3.9.0 | `:autospill g X Y :- Y = succ (succ X).` |
| Float functions in `is` | 3.9.0 | `exp`, `tan`, `arcsin`, `arccos`, `arctan2`, `pow`, `string_to_real` |
| `reset_new_int` | 4.0.0 | `reset_new_int 10, new_int X` gives `X = 11` |
| `-parse-clause` | 3.9.0 | `echo 'p X :- q X.' \| lean-elpi -parse-clause` |

`:autospill` spills a call to a declared predicate only when it misses exactly its last argument and stands where a non-function value is expected. A partial application passed to `std.map` stays a partial application. The float functions are evaluated by name and not declared in the prelude, because ELPI's own `queens` benchmark defines a predicate `exp` of its own.

We left out the 4.1 namespace and comparison changes, because both change the answers of programs 1.18 runs. `func` and determinacy wait for a change of dialect, which also means a new oracle.

## Two 1.18 gaps

Probing the new features against the oracle turned up two places where LeanElpi did not match ELPI 1.18 itself:

- **Types need no `kind`.** ELPI 1.18 accepts `type a t.` with no `kind t type.` anywhere, and LeanElpi said `unknown type 't'`. It now accepts it, and checks a declared kind's arity even when the `kind` comes later. The upstream test `pnf` passes because of it.
- **`new_int` was missing.** It is a counter for the whole query that backtracking does not reset, also through `findall` and `not`. The counter lives in the store but survives `undo`, and `findall` carries it out of its inner search.

## Compatibility

| Suite | Before | Now |
|---|---|---|
| Conformance corpus, compared with ELPI 1.18.2 | 38 of 40, 2 known divergences | 40 of 42, the same 2 |
| ELPI's own test registry | 52 of 114, 45 skipped | 53 of 114, 0 unexplained failures |
| Lean tests (`lake test`) | pass | pass, with one test per new scenario |

## Performance

Median wall time of three runs in seconds on an Apple M2 Max, against ELPI 1.18.2 built with OCaml 4.14.2. The fifth column is LeanElpi 0.3.3 in October, for comparison, and the last is peak memory, ELPI then LeanElpi, in MB. Teyjus was not installed for this run; its October numbers are in [the earlier post](/blog/every-performance-program-runs/).

| Program | ELPI 1.18.2 | LeanElpi | LeanElpi / ELPI | LeanElpi in October | Peak MB |
|---|---|---|---|---|---|
| cbv | 1.69 | 0.42 | 0.2× | 0.42 | 19 / 103 |
| ackermann | 0.08 | 0.04 | 0.5× | 0.04 | 16 / 52 |
| startup | 0.07 | 0.04 | 0.5× | 0.04 | 16 / 52 |
| deep_index | 0.07 | 0.04 | 0.5× | 0.04 | 15 / 52 |
| map_ho | 0.07 | 0.04 | 0.6× | 0.04 | 15 / 53 |
| map_rbtree | 1.42 | 1.33 | 0.9× | 1.32 | 18 / 125 |
| rev | 0.17 | 0.17 | 1.0× | 0.17 | 42 / 74 |
| rev14 | 0.16 | 0.18 | 1.1× | 0.17 | 46 / 74 |
| church5 | 0.09 | 0.10 | 1.1× | 0.09 | 17 / 60 |
| set | 1.20 | 1.35 | 1.1× | 1.34 | 17 / 127 |
| fib23 | 0.13 | 0.19 | 1.4× | 0.18 | 15 / 68 |
| nrev400 | 0.16 | 0.31 | 2.0× | 0.31 | 15 / 110 |
| zebra | 0.62 | 1.54 | 2.5× | 1.56 | 18 / 54 |
| map_list | 5.67 | 15.45 | 2.7× | 14.83 | 18 / 1398 |
| cbn | 0.25 | 0.68 | 2.7× | 0.68 | 21 / 203 |
| dt_off | 6.87 | 20.09 | 2.9× | 20.45 | 15 / 110 |
| queens | 0.88 | 2.64 | 3.0× | 2.67 | 133 / 192 |
| map_list_opt | 5.15 | 15.85 | 3.1× | 14.79 | 17 / 1398 |
| fast_mu | 0.88 | 3.34 | 3.8× | 3.41 | 18 / 54 |
| mu | 1.23 | 5.10 | 4.1× | 5.19 | 17 / 104 |
| crypt | 2.17 | 9.39 | 4.3× | 9.52 | 39 / 76 |
| dt | 0.93 | 4.07 | 4.4× | 4.02 | 15 / 110 |
| lambda3 | 0.28 | 1.31 | 4.6× | 1.27 | 17 / 188 |
| index2 | 1.09 | 5.89 | 5.4× | 6.04 | 16 / 141 |
| set_ho | 0.33 | 1.95 | 5.9× | 1.94 | 50 / 414 |

Over the 20 programs where ELPI takes more than 0.1 s, LeanElpi is 2.3 times slower by geometric mean (2.4 in October) and 5.9 times at worst. Two months of host API work and this change cost nothing measurable. The gap is where [the last profile](/blog/what-we-took-from-elpi/) left it: allocation and reference counting on first-order programs, and the 1.4 GB of `map_list`, where nothing reclaims variables in a long run.

## Credits, and versions

This work also corrects how LeanElpi describes itself. It was called a clean-room implementation. It is not: it is a Lean port inspired by the OCaml ELPI of Claudio Sacerdoti Coen and Enrico Tassi. It follows ELPI's language, borrowed the designs of its runtime, and runs its tests. The README, the book and the new [credits page](/credits/) now say so.

The credits page also pins every version behind the numbers above: Lean 4.35.0, LeanElpi 0.4.4 plus this change, ELPI 1.18.2 on OCaml 4.14.2, and upstream v4.1.1 as reviewed. `scripts/install-oracle.sh` now installs exactly that oracle. Each benchmark result in `tests/bench/results/` records the versions it was measured with.

## Reproduce

```bash
scripts/install-oracle.sh                 # ELPI 1.18.2 on OCaml 4.14.2
lake build && lake test
tests/conformance/run.sh                  # 40 of 42
tests/upstream/run.sh lean                # 53 of 114
python3 tests/bench/run.py --runs 3 --json out.json
```

# LeanElpi

**λProlog inside Lean 4.** Write tactics, commands and proof search as logic programs, share
types and functions with Lean in both directions, and get proofs the Lean kernel checks.

LeanElpi is a native Lean 4 port of the [ELPI](https://github.com/LPCIC/elpi) dialect of
λProlog, the language behind Coq-Elpi (now Rocq-Elpi). It is inspired by the OCaml ELPI of
Claudio Sacerdoti Coen and Enrico Tassi, and learned from its design, runtime and test suite
(see [Credits](#credits)). It embeds in Lean as a metaprogramming tool (commands, tactics,
`MetaM` builtins), works as a pure library for ordinary Lean programs, ships a
standalone `lean-elpi` binary, and adds an opt-in LF layer with kernel-checked proof
terms.

**Status:** version 0.4.4: the engine, constraints, Lean integration, the LF layer, the Lean/ELPI type bridge, the host API and the Python, Node.js and Rust bindings are implemented. Documentation site and book: https://lean-elpi.lean4knowledge.com/ (sources in `site/`, built into `docs/` with `python3 site/build.py`).

## Use it in your project

Add LeanElpi as a Lake dependency (Lean 4.35.0, no Mathlib needed):

```lean
-- lakefile.lean
require «lean-elpi» from git "https://github.com/Volland/lean-elpi" @ "v0.4.6"
```

or in `lakefile.toml`:

```toml
[[require]]
name = "lean-elpi"
git = "https://github.com/Volland/lean-elpi"
rev = "v0.4.6"
```

Then `import Elpi`:

```lean
import Elpi
open Elpi.Cmd

-- a Lean type, shared with ELPI
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (a : α) (r : Tree α)
  deriving Elpi

-- a Lean function, callable from ELPI
def twice (n : Nat) : Nat := 2 * n
elpi_extern twice

elpi_program demo
#elpi demo lp%{ twice 21 X }%     -- X = 42
```

## From Python, Node.js and Rust

One native library serves three bindings: load a program once, extend it, query it many times.

```bash
pip install leanelpi        # Python
npm install @lean-elpi/leanelpi   # Node.js
cargo add leanelpi          # Rust (needs the native library, see the guide)
```

```python
from leanelpi import Program
Program("pred n o:int.\nn 1.\nn 2.").solve("n X")   # two solutions: X = 1, X = 2
```

macOS and Linux, no Lean installation needed. Guide: [From Python, Node.js and Rust](https://lean-elpi.lean4knowledge.com/book/bindings/); release steps: [PUBLISHING.md](PUBLISHING.md).

## What it does

- **ELPI engine in Lean**: typed clauses, `pi`/`=>`, higher-order pattern unification, modes, constraints and CHR, a command-line tool, and a lazy library API.
- **Lean integration**: `{{ … }}` quotations, tactics and commands written in λProlog, `lean.*` builtins over `MetaM`, a typed rule DSL.
- **Type bridge** (new in 0.2): `deriving Elpi` for parametric and recursive types, `elpi_data` (ELPI types to Lean inductives), `elpi_extern` (typed Lean functions as ELPI predicates), `lean.env.indt` / `lean.add_inductive` (read and create inductive types from ELPI).
- **Bindings**: Python, Node.js and Rust packages over a C interface, with the Lean runtime inside one shared library.
- **LF layer**: dependently typed signatures, recorded proof terms, export to Lean inductives, kernel-checked certificates.

## Performance and compatibility

Measured on 12 December 2026 against ELPI 1.18.2 (OCaml 4.14.2) on ELPI's own performance programs (`tests/bench`, results in `tests/bench/results/2026-12-12-upstream-extensions.json`): all 24 run. LeanElpi is about 2.3 times slower by geometric mean over the 20 programs where ELPI takes more than 0.1 s, 5.9 times at worst (`set_ho`), and faster than ELPI on `cbv` (4 times), on start-up and on the smallest programs. That is the same as on 0.3.3 in October (2.4 and 6.2); 0.3.0 was 31 times slower. It passes 53 of the 114 upstream ELPI tests that apply and 40 of 42 corpus programs. Memory is 50 to 200 MB, except `map` on lists (1.4 GB: nothing reclaims variables in a long run). Details, the known failures and how to reproduce: the blog posts [compatibility and performance](https://lean-elpi.lean4knowledge.com/blog/compatibility-and-performance/) [why it was slow](https://lean-elpi.lean4knowledge.com/blog/why-leanelpi-was-slow/) and [every performance program runs](https://lean-elpi.lean4knowledge.com/blog/every-performance-program-runs/) and [what we took from ELPI's runtime](https://lean-elpi.lean4knowledge.com/blog/what-we-took-from-elpi/) and [catching up with ELPI 4](https://lean-elpi.lean4knowledge.com/blog/catching-up-with-elpi-4/).

See [CHANGELOG.md](CHANGELOG.md) for releases and [CONTRIBUTING.md](CONTRIBUTING.md) to help.

## Where to read

| You want | Read |
|---|---|
| λProlog from zero, for beginners | [*The Little Elpier*](https://little-elpier.org/) (book, free PDF and EPUB; buy it on [Leanpub](https://leanpub.com/littleelpier) or [Amazon](https://www.amazon.de/dp/B0HQ13QZ2H) to support it) and its [companion code](https://github.com/Volland/little-elpier) |
| The big picture | `tg.md/overview.md`, then `tg.md/papers/system.md` |
| Why things are the way they are | `tg.md/decisions.md`, `tg.md/alternatives.md` |
| Module layout and UML | `tg.md/architecture/` |
| Exact requirements | `openspec/changes/*/specs/` |
| The plan per milestone | `openspec/changes/<change>/{proposal,design,tasks}.md` |

The docs form a typed knowledge graph read with the `tg` CLI:

```bash
tg search "pattern unification"
tg section "decisions#Persistent store"
tg trace --gaps          # what is not implemented or verified yet
tg check && tg validate  # links, structure, typed edges
```

## Build

```bash
lake build                        # library + lean-elpi executable (Lean 4.35.0)
scripts/install-oracle.sh         # ELPI 1.18.2 on OCaml 4.14.2, in its own opam switch
tests/conformance/run.sh record   # store ELPI 1.18 oracle answers
tests/conformance/run.sh          # compare lean-elpi against the oracle
```

## Versions

Every published number and every compatibility claim refers to these versions.

| What | Version |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.35.0` (`lean-toolchain`), Lake 5.0.0 |
| LeanElpi | 0.4.4 (`lakefile.lean`; bindings checked by `scripts/check-versions.sh`) |
| Language dialect and oracle | ELPI 1.18.2 from opam, built with OCaml 4.14.2 (`scripts/install-oracle.sh`) |
| Upstream ELPI reviewed | v4.1.1, December 2026 (see the blog post on catching up with ELPI 4) |
| Teyjus (2026-10-15 benchmark only) | 2.1.1 |
| Benchmark machine | Apple M2 Max, 64 GB, macOS; Python 3.12 for `tests/bench/run.py` |

## Credits

LeanElpi exists because of [ELPI](https://github.com/LPCIC/elpi), the Embeddable λProlog
Interpreter by **Claudio Sacerdoti Coen** (University of Bologna) and **Enrico Tassi** (Inria),
with contributions from Cvetan Dunchev, Ferruccio Guidi, Marco Maggesi and Davide Fissore
(upstream `AUTHORS.md`). LeanElpi is not a clean-room implementation: it follows ELPI's
language, borrows the designs of its runtime (compiled clauses, prepared candidate lists,
hypothesis indexing), runs ELPI's own test programs in `tests/upstream/`, and uses ELPI 1.18 as
the oracle that decides what a program means. To cite ELPI, use its
[system description](https://hal.inria.fr/hal-01176856/) (LPAR 2015). λProlog itself is due to
Dale Miller and Gopalan Nadathur, and Teyjus is the other implementation we measure against.

## License

LeanElpi is released under Apache-2.0 (`LICENSE`). Upstream ELPI is LGPL-2.1; the upstream test
programs copied under `tests/upstream/sources/` keep that license (`tests/upstream/LICENSE-ELPI`).
